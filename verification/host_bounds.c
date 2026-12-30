/* Run with CBMC on the same header that the public C adapter includes.
 * These are arithmetic contracts, independent of any allocator.
 * The loader starts with used = capacity = 0. It calls the growth
 * function only for positive chunks and advances used on success. */
#include "../c-host/bounds.h"
#include <assert.h>

static size_t arbitrary_size(void) {
    size_t value;
    __CPROVER_havoc_object(&value);
    return value;
}
static int64_t arbitrary_handle(void) {
    int64_t value;
    __CPROVER_havoc_object(&value);
    return value;
}

static void check_reader(void) {
    size_t used = arbitrary_size(), len = arbitrary_size();
    size_t capacity = arbitrary_size(), limit = arbitrary_size();
    __CPROVER_assume(used <= capacity && capacity <= limit && len > 0);
    size_t result = reader_capacity(used, len, capacity, limit);
    assert((result == 0) == (len > limit - used));
    if (!result) return;
    assert(used + len <= result && capacity <= result && result <= limit);
    if (used + len <= capacity) assert(result == capacity);
    if (result > capacity) {
        assert(used + len > capacity);
        assert(result == used + len || result == 2 * capacity);
    }
}

static void check_catalog(void) {
    size_t n = arbitrary_size();
    size_t width = arbitrary_size();
    __CPROVER_assume(n > 0 && (width == 4 || width == 8));
    size_t bytes = catalog_bytes(n, width);
    assert((bytes == 0) == (n > SIZE_MAX / width / 2 || n > INT64_MAX / 2));
    if (!bytes) return;
    assert(bytes / 2 == n * width);
    assert(2 * n <= INT64_MAX);
    size_t index = arbitrary_size();
    __CPROVER_assume(index < 2 * n);
    int64_t handle = pointer_handle(index);
    assert(handle < 0 && handle > INT64_MIN);
    assert(pointer_index(handle) == index);
}

static void check_decode(void) {
    int64_t handle = arbitrary_handle();
    __CPROVER_assume(handle < 0);
    uint64_t index = pointer_index(handle);
    assert(index <= INT64_MAX);
    if (handle == INT64_MIN) assert(index == INT64_MAX);
}

static void check_stack(void) {
    size_t slots = arbitrary_size();
    __CPROVER_assume(slots <= 1000000);
    size_t bytes = stack_bytes(slots);
    assert(bytes >= 80 && bytes <= UINT32_MAX);
    assert(stack_slots(bytes) == slots);
}

static void check_objects(void) {
    size_t n = arbitrary_size(), len = arbitrary_size();
    __CPROVER_assume(n <= UINT16_MAX);
    uint16_t slots = (uint16_t)n;
    size_t align = arbitrary_size();
    __CPROVER_assume(align == 8 || align == 16);
    size_t offset = userdata_offset(slots, align);
    assert(offset % align == 0 && offset >= 32);
    if (n) assert(offset == ((40 + align - 1) / align) * align + 16 * n);
    else assert(offset == 32);
    size_t bytes = userdata_bytes(slots, align, len);
    assert((bytes == 0) == (len > (size_t)INT64_MAX - offset));
    if (bytes) {
        assert(bytes <= INT64_MAX && bytes >= offset);
        assert(bytes - offset == len);
    }
    size_t copy = string_allocation(len);
    assert((copy == 0) == (len >= (size_t)INT64_MAX - 48));
    if (copy) {
        assert(copy <= INT64_MAX && copy > len);
        assert(copy - len == (len <= 40 ? 25 : 33));
        assert(24 + copy_prefix(len) + len == copy - 1);
    }
}

int main(void) {
    check_objects();
    check_reader();
    check_catalog();
    check_decode();
    check_stack();
    return 0;
}
