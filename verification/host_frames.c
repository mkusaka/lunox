/* Actual client list surgery for every live prefix of up to six frames.
 * Allocation tokens remain addressable here to detect double releases. */
#include <stddef.h>
#include <assert.h>
#include "../c-host/call_frame.h"
typedef struct { CallFrame *frames; } lua_State;
static CallFrame pool[6];
static int freed[6];
static int64_t reported;
static void client_resize(lua_State *L, CallFrame *frame, size_t old, size_t bytes) {
    (void)L;
    assert(old==64 && !bytes && !frame->handler);
    ptrdiff_t i=frame-pool;
    assert(i>=0 && i<6 && !freed[i]);
    freed[i]=1;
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
    reported=0;
    for (unsigned i=0;i<n;i++) {
        freed[i]=0;
        pool[i].handler=i<active ? &handler : NULL;
        pool[i].next=i+1<n ? &pool[i+1] : NULL;
    }
    shrink_frames(&state);
    unsigned retained=active+(n-active+1)/2;
    assert(reported==(retained==n ? 0 : retained*64));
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
    assert(!next);
}
int main(void) {
#ifdef VERIFY_FRAMES
    unsigned n, active;
    __CPROVER_havoc_object(&n);
    __CPROVER_havoc_object(&active);
    __CPROVER_assume(n<=6 && active<=n);
    check(n,active);
#else
    for (unsigned n=0;n<=6;n++)
        for (unsigned active=0;active<=n;active++) check(n,active);
#endif
}
