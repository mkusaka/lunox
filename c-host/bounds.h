/* Pure size and handle computations shared with the CBMC harness. */
#ifndef LUNOX_HOST_BOUNDS_H
#define LUNOX_HOST_BOUNDS_H
enum { HOST_BUCKETS=8 };
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* The wire carries signed words. Preserve all binary64 object bits
 * without evaluating the number, including signaling NaN payloads. */
_Static_assert(sizeof(double)==sizeof(int64_t),"binary64 host numbers");
static inline int64_t number_bits(const double *value) {
    int64_t bits;
    memcpy(&bits,value,sizeof bits);
    return bits;
}

static inline void restore_number(double *value,int64_t bits) {
    memcpy(value,&bits,sizeof bits);
}

/* Admission also requires a fresh Rust headroom check on each deep call. */
static inline int worker_interval(uintptr_t low, size_t size, uintptr_t here) {
    return low && size >= (8u<<20) && size <= UINTPTR_MAX-low
        && here > low+size/2 && here < low+size;
}

/* Positive chunks only. Zero reports rejection, including overflow. */
static inline size_t reader_capacity(size_t used, size_t len, size_t capacity, size_t limit) {
    if (len > limit - used) return 0;
    size_t target = used + len;
    if (target <= capacity) return capacity;
    if (capacity <= limit / 2 && target < capacity * 2) return capacity * 2;
    return target;
}

/* Both buffer families start with positive inline capacity. A zero
 * result rejects inconsistent lengths or an unrepresentable request. */
static inline size_t format_capacity(size_t used, size_t len, size_t cap, size_t limit) {
    if (!cap || used > cap || cap > limit) return 0;
    if (len <= cap - used) return cap;
    if (len > limit - cap) return 0;
    return cap + len;
}

static inline size_t aux_capacity(size_t used, size_t len, size_t cap, size_t limit) {
    if (!cap || used > cap || cap > limit || len >= limit - used) return 0;
    if (len <= cap - used) return cap;
    size_t need = used + len + 1;
    if (cap <= limit / 3 * 2) cap += cap / 2;
    return cap < need ? need : cap;
}

/* Framed dumps append one u32 per block and a final u32 count.
 * Zero cannot denote a valid payload because every dump has a header. */
static inline size_t dump_payload(size_t total, size_t count) {
    if (!count || total <= 4 || count > (total - 5) / 4) return 0;
    return total - 4 - count * 4;
}

static inline int dump_range(size_t size, size_t start, size_t end, int literal) {
    return start <= end && end <= size && (!literal || start < end);
}

/* A long literal needs both the payload and a trailing NUL byte. */
static inline size_t fixed_offset(size_t begin, size_t size, size_t start, size_t len) {
    if (start < begin) return SIZE_MAX;
    size_t offset = start - begin;
    return offset < size && len < size - offset ? offset : SIZE_MAX;
}

/* Preserve an aliased range by offset across a realloc. The caller
 * supplies the integer representation of each address, never a wire ID. */
static inline size_t buffer_offset(uintptr_t base, uintptr_t src, size_t cap, size_t len) {
    if (src < base || src - base >= cap) return SIZE_MAX;
    size_t offset = src - base;
    return len <= cap - offset ? offset : SIZE_MAX;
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

/* Both string bytes and object identity use this wire encoding.
 * Never negate INT64_MIN or use a sentinel as a bucket index. */
typedef enum {
    STRING_MISSING, STRING_EMPTY, STRING_OOM, STRING_EXTERNAL, STRING_COPY
} StringKind;

typedef struct {
    StringKind kind;
    int64_t handle;
} StringId;

static inline StringId string_id(int64_t wire) {
    if (wire==INT64_MIN) return (StringId){STRING_OOM,0};
    if (wire<0) return (StringId){STRING_EXTERNAL,-wire};
    if (!wire) return (StringId){STRING_MISSING,0};
    if (wire==1) return (StringId){STRING_EMPTY,0};
    return (StringId){STRING_COPY,wire};
}

/* Default Lua 5.5 stack layout with five additional emergency slots. */
static inline size_t stack_bytes(size_t slots) {
    return (slots + 5) * 16;
}

/* Base CallInfo reserves one private slot and LUA_MINSTACK. Lua adds
 * one spare position before applying the strict 3x shrink threshold. */
static inline size_t shrink_slots(size_t capacity,size_t top,size_t limit) {
    if (capacity>1000000 || top>capacity || limit>capacity) return 0;
    size_t live=limit>top ? limit : top;
    if (live<21) live=21;
    ++live;
    return capacity>3*live ? 2*live : 0;
}

/* luaD_checkminstack accepts equality, unlike lua_checkstack. */
static inline size_t finalizer_slots(size_t top,size_t capacity) {
    if (top>1000000-40 || capacity>1000000) return 0;
    if (top+40<=capacity) return capacity;
    size_t target=capacity+capacity/2;
    if (target>1000000) target=1000000;
    return target<top+40 ? top+40 : target;
}

static inline size_t stack_slots(size_t bytes) {
    return bytes / 16 - 5;
}

typedef struct HostObject {
    struct HostObject *next;
    int64_t id;
    size_t bytes, offset;
} HostObject;

/* Default Linux LP64 layout, cross-checked against lobject.h.
 * A zero byte count is a rejection, even an empty payload has a header. */
static inline size_t userdata_offset(uint16_t slots, size_t align) {
    if (!slots) return 32;
    return (align == 16 ? 48 : 40) + (size_t)slots * 16;
}

static inline size_t userdata_bytes(uint16_t slots, size_t align, size_t len) {
    size_t offset = userdata_offset(slots, align);
    if (len > (size_t)INT64_MAX - offset) return 0;
    return offset + len;
}

/* LP64 luaL_Stream has two pointer fields. Zero offset denotes an
 * internal box and can never be interpreted as a host file. */
static inline int stream_payload_fits(size_t bytes, size_t offset) {
    return offset >= sizeof(HostObject) && offset % 8 == 0 &&
           offset <= bytes && bytes - offset >= 16;
}

/* Sum the completed prefixes of transport blocks, even on short writes. */
static inline int64_t advance_write(int64_t before, size_t requested, size_t actual) {
    if (before < 0 || requested > 1024 || actual > requested ||
        before > INT64_MAX - (int64_t)actual) return -1;
    return before + (int64_t)actual;
}

/* Three seek origins per standard stream, then stdin flush. */
static inline int standard_operation(int64_t request, int64_t *action) {
    if (request < 0 || request > 9) return -1;
    if (request == 9) {
        *action = 3;
        return 0;
    }
    *action = request % 3;
    return (int)(request / 3);
}

/* A load frame sends contiguous chunks separately. The complete body
 * must fit one signed length before sending any header bytes. */
static inline int load_fits(size_t source, size_t name, size_t mode, size_t limit) {
    return source <= limit && name <= limit - source && mode <= limit - source - name;
}

static inline size_t copy_prefix(size_t len) {
    return len > 40 ? 8 : 0;
}

static inline size_t string_allocation(size_t len) {
    /* Lua tests the full TString size even for inline storage. */
    if (len >= (size_t)INT64_MAX - 48) return 0;
    return 24 + copy_prefix(len) + len + 1;
}

/* A cookie read may receive a short reply. All other operations
 * reply with an integer only, even when the seek position is large. */
static inline int file_reply_fits(int output,int64_t requested,
                                  int64_t result,int64_t payload) {
    if (!output || result<=0) return payload==0;
    return payload==result && payload<=requested && requested<=65536;
}

static inline size_t file_chunk(size_t remaining) {
    return remaining>65536 ? 65536 : remaining;
}

#endif
