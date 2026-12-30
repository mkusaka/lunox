/* Actual client list surgery for every live prefix of up to six frames.
 * Allocation tokens remain addressable here to detect double releases. */
#include <stddef.h>
#include <assert.h>
#include "../c-host/call_frame.h"
typedef struct { CallFrame *frames; } lua_State;
static CallFrame pool[6], fresh[2];
static unsigned attempts, fail_at;
static int freed[6];
static int64_t reported;
static CallFrame *client_resize(lua_State *L, CallFrame *frame, size_t old, size_t bytes) {
    (void)L;
    if (!frame) {
        assert(!old && bytes==64 && attempts<2);
        unsigned index=attempts++;
        if (attempts==fail_at) return NULL;
        fresh[index].next=&pool[0];
        fresh[index].callback=-1;
        return &fresh[index];
    }
    assert(old==64 && !bytes && !frame->handler);
    ptrdiff_t i=frame-pool;
    assert(i>=0 && i<6 && !freed[i]);
    freed[i]=1;
    return NULL;
}
static void request(lua_State *L, const char *op, int64_t bytes, int64_t b,
                    const char *data, size_t len) {
    (void)L;
    assert(op[0]=='f' && !b && !data && !len && !reported);
    reported=bytes;
}
#include "../c-host/shrink_frames.inc"
static void check(unsigned n, unsigned active) {
    jmp_buf handler;
    lua_State state={n ? pool : NULL};
    attempts=0;
    reported=0;
    for (unsigned i=0;i<n;i++) {
        freed[i]=0;
        pool[i].handler=i<active ? &handler : NULL;
        pool[i].next=i+1<n ? &pool[i+1] : NULL;
    }
    shrink_frames(&state);
    unsigned retained=active+(n-active+1)/2;
    assert(reported==(retained==n ? 0 : retained*64));
    size_t total;
    int ok=reserve_frames(&state,&total);
    unsigned missing=retained<active+2 ? active+2-retained : 0;
    int rejected=fail_at!=0 && fail_at<=missing;
    unsigned added=rejected ? fail_at-1 : missing;
    assert(ok==!rejected && attempts==added+(unsigned)rejected);
    assert(total==retained+added);
    assert((total>=active+2)==ok);
    CallFrame *next=state.frames;
    for (unsigned i=0;i<n;i++) {
        int drop=i>=active && (i-active)%2==1;
        assert(freed[i]==drop);
        if (!drop) {
            assert(next==&pool[i]);
            assert(next->handler==(i<active ? &handler : NULL));
            next=next->next;
        }
    }
    for (unsigned i=0;i<added;i++) {
        assert(next==&fresh[i] && !next->handler && !next->callback);
        next=next->next;
    }
    assert(!next);
}
int main(void) {
#ifdef VERIFY_FRAMES
    _Static_assert(FRAME_COUNT <= 6 && ACTIVE_COUNT <= FRAME_COUNT, "invalid prefix");
    __CPROVER_havoc_object(&fail_at);
    __CPROVER_assume(fail_at<=2);
    check(FRAME_COUNT, ACTIVE_COUNT);
#else
    for (fail_at=0;fail_at<=2;fail_at++)
        for (unsigned n=0;n<=6;n++)
            for (unsigned active=0;active<=n;active++) check(n,active);
#endif
}
