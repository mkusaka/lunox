/* Validate the worker header before allocating or consuming any payload. */
#ifndef LUNOX_REPLY_FRAME_H
#define LUNOX_REPLY_FRAME_H
#include <stdint.h>
#include <stddef.h>
#include "replies.inc"

#define LUNOX_FILE_BLOCK 1024

/* Zero in the reply means success. Reserve the first code outside
 * Linux's errno range for a callback failure that left errno unset. */
static inline int stream_error(int code) {
    if (!code) return 4096;
    return code>0 && code<4096 ? code : 5;
}

/* The host uses Lua's one-byte upvalue count. A native function
 * without upvalues is light and needs no closure block. */
static inline size_t closure_extent(uint64_t slots,uint64_t native) {
    if (slots>255 || native>1 || (native && !slots)) return 0;
    return 32+(size_t)slots*(native ? 16 : 8);
}

/* The first double separator is replaced by the default. A zero
 * suffix is valid. SIZE_MAX cannot represent a tail after two bytes. */
static inline size_t path_suffix(size_t len,size_t marker) {
    if (marker>len || len-marker<2) return SIZE_MAX;
    return len-marker-2;
}

/* A negative table identity requests a GC step once the client has
 * installed its address. Zero denotes an invalid wire identity. */
static inline int64_t table_identity(int64_t wire) {
    if (wire==INT64_MIN) return 0;
    return wire<0 ? -wire : wire;
}

static inline int read_binding_valid(int64_t file,int64_t thread) {
    return file<0 && file!=INT64_MIN && thread>=0;
}

static inline int print_binding_valid(int64_t wire,int64_t len,int64_t tab,size_t stored) {
    return wire!=0 && len>=0 && (uint64_t)len==stored && (tab==0 || tab==1);
}

static inline int write_binding_valid(int64_t wire,int64_t len,size_t stored) {
    return wire!=INT64_MIN && (wire<0 || wire>1) &&
           len>LUNOX_FILE_BLOCK && (uint64_t)len==stored;
}

static inline int read_room(size_t used,size_t goal,size_t bytes) {
    return goal && goal<=LUNOX_FILE_BLOCK && used<=bytes && goal<=bytes-used;
}

static inline int reply_frame_fits(int64_t status, int64_t value, int64_t n,
                                   int64_t pending, uint64_t limit) {
    if (n < 0 || (uint64_t)n > limit) return 0;
    if (pending || status == LX_END_RESIZE)
        return pending > 0 && status == LX_END_RESIZE && !n &&
               (value == pending || value == -pending);
    switch (status) {
    /* Ordinary Lua throw or a temporary memory-error transport slot. */
    case LX_ERROR: return value == 0 || value == 4;
    case LX_DONE: case LX_OUTPUT:
        return 1;
    case LX_SCRATCH_RESULT: return n==value && value>LUNOX_FILE_BLOCK && (uint64_t)value<limit;
    case LX_SCRATCH_FORMAT: return value>0 && n>LUNOX_FILE_BLOCK && (uint64_t)n<limit;
    case LX_END_FORMAT: return value>0 && (!n || n>40);
    case LX_OPEN_FORMAT: case LX_GROW_FORMAT:
    case LX_BEGIN_RESULT: return n==8 && value>LUNOX_FILE_BLOCK && (uint64_t)value<limit;
    case LX_LINE_STACK: return value>=21 && value<=1000000 && n==8;
    case LX_SEARCH: case LX_SEARCH_PATH: case LX_RESET_STACK: case LX_RESET_FRAMES:
    case LX_RETAIN_FRAME: case LX_RELEASE_FRAME: return value>=0 && !n;
    case LX_READ_TEXT: return value>=0 && value<=2 && !n;
    case LX_PARSER_CHILD: return value>=3 && n==1;
    case LX_PARSER_CACHE: return value>=3 && !n;
    case LX_UPVALUE_CELL: case LX_RELEASE_UPVALUE_CELL: return value>0 && !n;
    case LX_PARSER_FINISH: return (value==1 || value>=3) && n==2;
    case LX_PARSER_CODE: return (value==1 || value>=3) && n==1;
    case LX_PARSER_RESIZE: return value>=3 && n==16;
    case LX_PARSER_UPVALUES: return value>0 && n==1;
    case LX_PARSER_LEXER: return (value==1 || value>=3) && n==8;
    case LX_SEARCH_STEP: return (value==0 || value==1) && !n;
    case LX_PRINT: return value ? n==16 : n==0;
    case LX_WRITE_STRING: return value<0 && value!=INT64_MIN && n==16;
    case LX_WRITE_FILE:
        /* A foreign callback must never observe unread worker payload. */
        return value > 0 || (value < 0 && value != INT64_MIN && n <= LUNOX_FILE_BLOCK);
    case LX_CANCEL_FRAME: return value>0 && n==8;
    case LX_NUMBER_STRING: return value>=0 && value<=3 && n==8;
    case LX_CALL: return n == 24;
    case LX_HOOK: case LX_CLOSE_FILE:
    case LX_RESUME_YIELD: case LX_RESUME_ERROR:
    case LX_RESUME_HANDLER: case LX_RESUME_MEMORY:
        return n == 8;
    case LX_NEW_CLOSURE: return n==16 || n==32;
    case LX_NEW_TABLE: case LX_BEGIN_RESIZE:
    case LX_FILE_OPERATION:
        return n == 16;
    case LX_NEW_RANDOM: case LX_WRITE_RANDOM:
        return n == 32;
    case LX_DISPOSE: case LX_EXIT: case LX_EXIT_CLOSE:
    case LX_RELEASE_COPY: case LX_RELEASE_THREAD: case LX_RELEASE_IDENTITY:
    case LX_POLL_HOOKS: case LX_READ_RANDOM: case LX_DETACH_STREAM:
    case LX_BEGIN_READ: case LX_FILE_STATE:
        return n == 0;
    case LX_GROW_READ: return !n || (n==LUNOX_FILE_BLOCK && value==n);
    case LX_RESERVE_FRAMES: return n==8 && value>0 && value<=1000000;
    case LX_RESERVE_FINALIZERS: return n==8 && value && value >= -1000000 && value <= 1000000;
    case LX_WARNING: return value == 0 || value == 1;
    case LX_NEW_THREAD: return n == 0 && value > 0;
    case LX_STRING_COPY: return 1;  /* includes the first empty string */
    case LX_NEW_PATTERN: return n == 0 && value == 576;
    case LX_BUFFERED_INPUT: return n == 16 && (value == -1 || (value > 0 && value <= 1024));
    case LX_INPUT: return value >= -257 && value <= 1024 && (n == 0 || n == 1 || n == 8);
    case LX_NEW_STREAM: return n == 0 && value >= 0 && value < 5;
    case LX_DISPLAY: return n == 1;
    case LX_WRITE_STREAM: return value >= 0 && value < 6 && (value < 3 || n == 0);
    case LX_BUFFER_STREAM: return n == 8 && value >= 0 && value < 9;
    case LX_PUBLISH_READ: return n == value;
    case LX_FIXED_LITERAL: return n == 8 && value >= 0;
    default: return 0;
    }
}
#endif
