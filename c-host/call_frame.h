#ifndef LUNOX_CALL_FRAME_H
#define LUNOX_CALL_FRAME_H
#include <stddef.h>
#include <stdint.h>
#include <setjmp.h>

typedef struct Continuation {
    struct Continuation *next;
    int64_t handle, tid;
    lua_KContext ctx;
    lua_KFunction resume;
} Continuation;

typedef struct CallFrame {
    struct CallFrame *next;
    jmp_buf *handler;
    int64_t callback;
    union {
        unsigned char reply[40];
        Continuation suspended;
    };
} CallFrame;
_Static_assert(sizeof(CallFrame)==64,"LP64 call record");

/* The callback index is consumed at entry. Keep the record live across
 * a yield by storing the negated positive continuation handle there.
 * No pointer to the departed C stack survives suspension. */
static inline int frame_busy(const CallFrame *frame) {
    return frame->handler || frame->callback<0;
}

static inline CallFrame *park_frame(CallFrame *frame,jmp_buf *scope,int64_t handle) {
    if (!scope || handle<=0) return NULL;
    while (frame && frame->handler!=scope) frame=frame->next;
    if (!frame || frame->callback<0) return NULL;
    frame->callback=-handle;
    return frame;
}

/* The parked record owns its continuation until resume or cancellation.
 * Its finish header is sent from invoke's stack instead. */
static inline int suspend_frame(CallFrame *first,jmp_buf *scope,Continuation saved) {
    CallFrame *frame=park_frame(first,scope,saved.handle);
    if (!frame) return 0;
    frame->suspended=saved;
    return 1;
}

static inline unsigned char *frame_reply(CallFrame *frame,unsigned char local[40]) {
    return frame && frame->callback>=0 ? frame->reply : local;
}

static inline CallFrame *parked_frame(CallFrame *frame,int64_t handle) {
    if (handle<=0) return NULL;
    while (frame && frame->callback!=-handle) frame=frame->next;
    return frame;
}

/* INT64_MIN cannot be the negative of a positive wire handle.
 * An unprotected failure or a yield without a continuation keeps the
 * record attached after the callback's C handler has unwound. */
static inline int retain_record(CallFrame *frame) {
    while (frame && frame_busy(frame)) frame=frame->next;
    if (!frame) return 0;
    frame->callback=INT64_MIN;
    return 1;
}

/* Implicit closers can themselves yield. Complete innermost first. */
static inline int release_record(CallFrame *frame) {
    CallFrame *last=NULL;
    while (frame && frame_busy(frame)) {
        last=frame;
        frame=frame->next;
    }
    if (!last || last->callback!=INT64_MIN) return 0;
    last->callback=0;
    return 1;
}

static inline void reset_records(CallFrame *frame) {
    for (;frame;frame=frame->next) {
        if (frame->callback==INT64_MIN) frame->callback=0;
    }
}

static inline void cancel_frames(CallFrame *frame,int64_t after) {
    if (after<0) return;
    for (;frame;frame=frame->next) {
        if (frame->callback!=INT64_MIN && frame->callback < -after) frame->callback=0;
    }
}

static inline CallFrame *unpark_frame(CallFrame *first,int64_t handle) {
    CallFrame *frame=parked_frame(first,handle);
    if (frame) frame->callback=0;
    return frame;
}

#endif
