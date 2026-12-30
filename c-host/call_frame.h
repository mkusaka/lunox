#ifndef LUNOX_CALL_FRAME_H
#define LUNOX_CALL_FRAME_H
#include <stdint.h>
#include <setjmp.h>
typedef struct CallFrame {
    struct CallFrame *next;
    jmp_buf *handler;
    int64_t callback;
    unsigned char reply[40];
} CallFrame;
_Static_assert(sizeof(CallFrame)==64,"LP64 call record");

#endif
