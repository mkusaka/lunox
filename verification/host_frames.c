/* Actual client list surgery for every live prefix of up to six frames.
 * Allocation tokens remain addressable here to detect double releases. */
#include <stddef.h>
#include <assert.h>
#include <stdint.h>
typedef struct lua_State lua_State;
typedef intptr_t lua_KContext;
typedef int (*lua_KFunction)(lua_State *,int,lua_KContext);
#include "../c-host/call_frame.h"
struct lua_State { CallFrame *frames; int32_t levels; };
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
static void check(unsigned n, unsigned active, unsigned levels, unsigned parked, unsigned held) {
    jmp_buf handler;
    lua_State state={n ? pool : NULL,(int32_t)levels};
    /* Lua and library activations keep idle records in use. */
    unsigned used=levels<active ? active : levels<n ? levels : n;
    attempts=0;
    reported=0;
    for (unsigned i=0;i<n;i++) {
        freed[i]=0;
        /* check_owner proves this exact state at the handoff. Keep
         * arbitrary parking masks symbolic through both list operations. */
        int saved=i<active && (parked & (1u<<i));
        pool[i].handler=i<active && !saved ? &handler : NULL;
        int64_t marker=(held & (1u<<i)) ? INT64_MIN : -(int64_t)(i+1);
        pool[i].callback=saved ? marker : (int64_t)(i+1);
        assert(frame_busy(&pool[i])==(i<active));
        pool[i].next=i+1<n ? &pool[i+1] : NULL;
    }
    recover_frames(&state,0);
    recover_frames(&state,LUA_YIELD);
    assert(!reported && state.frames==(n ? pool : NULL));
    recover_frames(&state,2);
    unsigned retained=used+(n-used+1)/2;
    assert(reported==(retained==n ? 0 : retained*64));
    size_t total;
    int ok=reserve_frames(&state,&total);
    unsigned missing=retained<used+2 ? used+2-retained : 0;
    int rejected=fail_at!=0 && fail_at<=missing;
    unsigned added=rejected ? fail_at-1 : missing;
    assert(ok==!rejected && attempts==added+(unsigned)rejected);
    assert(total==retained+added);
    assert((total>=used+2)==ok);
    CallFrame *next=state.frames;
    for (unsigned i=0;i<n;i++) {
        int drop=i>=used && (i-used)%2==1;
        assert(freed[i]==drop);
        if (!drop) {
            assert(next==&pool[i]);
            if (i<active && (parked & (1u<<i))) {
                /* Exactly the input of the second half of check_owner. */
                assert(!pool[i].handler);
                if (held & (1u<<i)) assert(pool[i].callback==INT64_MIN);
                else assert(pool[i].callback==-(int64_t)(i+1));
                assert(frame_busy(&pool[i]));
            } else {
                assert(pool[i].handler==(i<active ? &handler : NULL));
                assert(pool[i].callback==(int64_t)(i+1));
            }
            next=pool[i].next;
        }
    }
    for (unsigned i=0;i<added;i++) {
        assert(next==&fresh[i] && !next->handler && !next->callback);
        next=next->next;
    }
    assert(!next);
#ifndef VERIFY_FRAMES
    /* Also exercise the complete composition on every finite fixture. */
    for (unsigned i=0;i<active;++i) {
        if ((parked & ~held) & (1u<<i)) {
            assert(unpark_frame(&pool[i],i+1)==&pool[i] && !frame_busy(&pool[i]));
        }
    }
    reset_records(state.frames);
    for (unsigned i=0;i<active;++i) {
        assert(frame_busy(&pool[i])==!(parked & (1u<<i)));
    }
#endif
}

/* Factor first-record park and unpark out of the symbolic list sweep.
 * A matching head never inspects the successor, including when that
 * successor carries the same handle. */
static void check_owner(int64_t handle,int linked) {
    jmp_buf scope;
    CallFrame neighbor={.callback=-handle};
    CallFrame *tail=linked ? &neighbor : NULL;
    CallFrame owner={.handler=&scope,.callback=handle,.next=tail};
    CallFrame *record=park_frame(&owner,&scope,handle);
    assert(record==&owner);
    owner.handler=NULL;
    assert(owner.callback==-handle && frame_busy(&owner));
    assert(owner.next==tail && neighbor.callback==-handle);
    record=unpark_frame(&owner,handle);
    assert(record==&owner && !frame_busy(&owner));
    assert(owner.next==tail && !owner.callback && neighbor.callback==-handle);
    assert(retain_record(&owner));
    assert(frame_busy(&owner) && !owner.handler && owner.callback==INT64_MIN);
    assert(release_record(&owner)==!linked);
    reset_records(&owner);
    assert(!frame_busy(&owner) && neighbor.callback==-handle);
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

#if !defined(VERIFY_FRAMES) || FRAME_COUNT == 0
/* Project a protected callback and two nested effects into three
 * records. The middle effect still owes cleanup after its C stack
 * has unwound. Cancellation removes the younger continuation, but
 * must leave both that cleanup and the protected continuation intact. */
static void check_recovery(int64_t boundary, int64_t younger, int64_t ctx) {
    jmp_buf outer_scope, inner_scope;
    CallFrame inner={.handler=&inner_scope,.callback=3};
    CallFrame effect={.next=&inner};
    CallFrame outer={.next=&effect,.handler=&outer_scope,.callback=1};
    Continuation protected={NULL,boundary,7,ctx,resume_callback};
    Continuation interrupted={NULL,younger,7,0,resume_callback};
    unsigned char local[40];

    assert(retain_record(&outer));
    assert(effect.callback==INT64_MIN);
    assert(suspend_frame(&outer,&outer_scope,protected));
    assert(suspend_frame(&outer,&inner_scope,interrupted));
    outer.handler=NULL;
    inner.handler=NULL;

    assert(!release_record(&outer));
    assert(effect.callback==INT64_MIN);
    assert(parked_frame(&outer,younger)==&inner);
    cancel_frames(&outer,boundary);
    assert(!parked_frame(&outer,younger));
    assert(effect.callback==INT64_MIN && !frame_busy(&inner));

    assert(release_record(&outer));
    assert(!frame_busy(&effect) && !frame_busy(&inner));
    assert(!release_record(&outer));
    assert(frame_reply(&outer,local)==local);
    assert(unpark_frame(&outer,boundary)==&outer);
    assert(!unpark_frame(&outer,boundary));
    assert(!frame_busy(&outer) && outer.next==&effect && effect.next==&inner);
    assert(outer.suspended.handle==boundary && outer.suspended.ctx==ctx);
    assert(outer.suspended.tid==7 && outer.suspended.resume==resume_callback);
    assert(!outer.suspended.next);
}

#endif

int main(void) {
#ifdef VERIFY_FRAMES
    _Static_assert(FRAME_COUNT <= 6 && ACTIVE_COUNT <= FRAME_COUNT, "invalid prefix");
    __CPROVER_havoc_object(&fail_at);
    __CPROVER_assume(fail_at<=2);
    unsigned levels,parked,held;
    __CPROVER_havoc_object(&levels);
    __CPROVER_assume(levels<=FRAME_COUNT+1);
    __CPROVER_havoc_object(&parked);
    __CPROVER_havoc_object(&held);
    check(FRAME_COUNT, ACTIVE_COUNT, levels, parked, held);
#if FRAME_COUNT==0
    int linked;
    int64_t handle;
    __CPROVER_havoc_object(&linked);
    __CPROVER_havoc_object(&handle);
    __CPROVER_assume(handle>0);
    check_owner(handle,linked);
    int64_t first,second;
    __CPROVER_havoc_object(&first);
    __CPROVER_havoc_object(&second);
    __CPROVER_assume(0<first && first<second);
    check_nested(first,second);
    int64_t ctx;
    __CPROVER_havoc_object(&ctx);
    check_recovery(first,second,ctx);
#endif
#else
    for (fail_at=0;fail_at<=2;fail_at++)
        for (unsigned n=0;n<=6;n++)
            for (unsigned active=0;active<=n;active++)
                for (unsigned levels=0;levels<=n+1;levels++)
                    for (unsigned parked=0;parked<(1u<<active);parked++)
                        for (unsigned held=parked;;held=(held-1)&parked) {
                            check(n,active,levels,parked,held);
                            if (!held) break;
                        }
    check_owner(1,0);
    check_owner(INT64_MAX,1);
    check_nested(1,INT64_MAX);
    check_recovery(1,INT64_MAX,INT64_MIN);
#endif
}
