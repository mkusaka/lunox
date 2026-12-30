/* Actual client list surgery for every live prefix of up to six frames.
 * Allocation tokens remain addressable here to detect double releases. */
#include <stddef.h>
#include <assert.h>
#include <stdint.h>
typedef struct lua_State lua_State;
typedef intptr_t lua_KContext;
typedef int (*lua_KFunction)(lua_State *,int,lua_KContext);
#include "../c-host/call_frame.h"
struct lua_State { CallFrame *frames; };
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
    assert(old==64 && !bytes && !frame_busy(frame));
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
enum { LUA_YIELD=1 };
#include "../c-host/shrink_frames.inc"
static void check(unsigned n, unsigned active, unsigned parked) {
    jmp_buf handler;
    lua_State state={n ? pool : NULL};
    attempts=0;
    reported=0;
    for (unsigned i=0;i<n;i++) {
        freed[i]=0;
        pool[i].handler=i<active ? &handler : NULL;
        pool[i].callback=i+1;
        if (i<active && (parked & (1u<<i))) {
            park_frame(&pool[i],&handler,i+1);
            pool[i].handler=NULL;
        }
        pool[i].next=i+1<n ? &pool[i+1] : NULL;
    }
    recover_frames(&state,0);
    recover_frames(&state,LUA_YIELD);
    assert(!reported && state.frames==(n ? pool : NULL));
    recover_frames(&state,2);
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
            if (i<active && (parked & (1u<<i))) {
                assert(!next->handler && next->callback==-(int64_t)(i+1));
                assert(unpark_frame(next,i+1)==next && !frame_busy(next));
            } else {
                assert(next->handler==(i<active ? &handler : NULL));
                assert(next->callback==(int64_t)(i+1));
            }
            next=next->next;
        }
    }
    for (unsigned i=0;i<added;i++) {
        assert(next==&fresh[i] && !next->handler && !next->callback);
        next=next->next;
    }
    assert(!next);
}
static int resume_callback(lua_State *L,int status,lua_KContext ctx) {
    (void)L; (void)ctx;
    return status;
}
/* A nested yield must not consume the parent's pending handle. */
static void check_nested(int64_t first, int64_t second) {
    jmp_buf a,b;
    CallFrame child={.handler=&b,.callback=2};
    CallFrame parent={.next=&child,.handler=&a,.callback=1};
    Continuation outer={NULL,first,7,second,resume_callback};
    Continuation inner={NULL,second,7,first,resume_callback};
    unsigned char local[40];
    assert(frame_reply(&parent,local)==parent.reply);
    assert(frame_reply(NULL,local)==local);
    assert(suspend_frame(&parent,&a,outer));
    assert(suspend_frame(&parent,&b,inner));
    assert(frame_reply(&parent,local)==local);
    assert(frame_reply(&child,local)==local);
    assert(!suspend_frame(&parent,&a,inner));
    child.handler=NULL;
    parent.handler=NULL;
    assert(frame_busy(&parent) && frame_busy(&child));
    assert(unpark_frame(&parent,second)==&child);
    assert(child.suspended.resume==resume_callback && child.suspended.ctx==first);
    assert(child.suspended.tid==7 && child.suspended.handle==second);
    assert(!child.suspended.next && frame_reply(&child,local)==child.reply);
    assert(!frame_busy(&child) && frame_busy(&parent));
    assert(!unpark_frame(&parent,second));
    assert(unpark_frame(&parent,first)==&parent);
    assert(parent.suspended.resume==resume_callback && parent.suspended.ctx==second);
    assert(parent.suspended.tid==7 && parent.suspended.handle==first);
    assert(!parent.suspended.next && frame_reply(&parent,local)==parent.reply);
    assert(!frame_busy(&parent) && !frame_busy(&child));
    parent.handler=&a;
    child.handler=&b;
    assert(park_frame(&parent,&a,first)==&parent);
    assert(!park_frame(&parent,&a,second));
    assert(park_frame(&parent,&b,second)==&child);
    child.handler=NULL;
    parent.handler=NULL;
    cancel_frames(&parent,first);
    assert(parked_frame(&parent,first)==&parent);
    assert(!frame_busy(&child));
    cancel_frames(&parent,0);
    assert(!frame_busy(&parent));
    parent.handler=&a;
    assert(retain_record(&parent));
    assert(frame_busy(&child) && child.callback==INT64_MIN);
    assert(!retain_record(&parent));
    parent.handler=NULL;
    cancel_frames(&parent,0);
    assert(retain_record(&parent));
    assert(frame_busy(&parent) && frame_busy(&child));
    assert(!parked_frame(&parent,first) && !parked_frame(&parent,second));
    assert(release_record(&parent));
    assert(!frame_busy(&child) && frame_busy(&parent));
    assert(retain_record(&parent));
    reset_records(&parent);
    assert(!frame_busy(&child));
    assert(!release_record(&parent));
    assert(retain_record(&parent));
    parent.next->handler=&b;
    assert(!release_record(&parent));
    parent.next->handler=NULL;
    assert(release_record(&parent));
    assert(!frame_busy(&parent));
}

int main(void) {
#ifdef VERIFY_FRAMES
    _Static_assert(FRAME_COUNT <= 6 && ACTIVE_COUNT <= FRAME_COUNT, "invalid prefix");
    __CPROVER_havoc_object(&fail_at);
    __CPROVER_assume(fail_at<=2);
    unsigned parked;
    __CPROVER_havoc_object(&parked);
    check(FRAME_COUNT, ACTIVE_COUNT, parked);
#if FRAME_COUNT==0
    int64_t first,second;
    __CPROVER_havoc_object(&first);
    __CPROVER_havoc_object(&second);
    __CPROVER_assume(0<first && first<second);
    check_nested(first,second);
#endif
#else
    for (fail_at=0;fail_at<=2;fail_at++)
        for (unsigned n=0;n<=6;n++)
            for (unsigned active=0;active<=n;active++)
                for (unsigned parked=0;parked<(1u<<active);parked++)
                    check(n,active,parked);
    check_nested(1,INT64_MAX);
#endif
}
