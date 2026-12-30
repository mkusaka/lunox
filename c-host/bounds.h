/* Pure size and handle computations shared with the CBMC harness. */
#ifndef LUNOX_HOST_BOUNDS_H
#define LUNOX_HOST_BOUNDS_H
#include <stddef.h>
#include <stdint.h>

/* Positive chunks only. Zero reports rejection, including overflow. */
static inline size_t reader_capacity(size_t used, size_t len, size_t capacity, size_t limit) {
    if (len > limit - used) return 0;
    size_t target = used + len;
    if (target <= capacity) return capacity;
    if (capacity <= limit / 2 && target < capacity * 2) return capacity * 2;
    return target;
}

/* Keep room for both the byte size and positive one-based wire IDs. */
static inline size_t catalog_bytes(size_t n, size_t width) {
    if (n > SIZE_MAX / width / 2 || n > INT64_MAX / 2) return 0;
    return 2 * n * width;
}

/* An allocated pointer catalog has fewer than INT64_MAX elements.
 * Negative wire handles distinguish C pointers from upvalue identities. */
static inline int64_t pointer_handle(size_t index) {
    return -(int64_t)(index + 1);
}

static inline uint64_t pointer_index(int64_t handle) {
    return (uint64_t)(-(handle + 1));
}

/* Default Lua 5.5 stack layout with five additional emergency slots. */
static inline size_t stack_bytes(size_t slots) {
    return (slots + 5) * 16;
}

static inline size_t stack_slots(size_t bytes) {
    return bytes / 16 - 5;
}

#endif
