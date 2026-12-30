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

static void check_number_bits(void) {
    int64_t word=arbitrary_handle(), observed;
    double number;
    restore_number(&number,word);
    memcpy(&observed,&number,sizeof observed);
    assert(observed==word);
    assert(number_bits(&number)==word);
}

static void check_worker_interval(void) {
    uintptr_t low = arbitrary_size(), here = arbitrary_size();
    size_t size = arbitrary_size();
    int accepted = worker_interval(low, size, here);
    /* Express containment by a displacement so this specification
     * never relies on wrapping the high address. */
    assert(accepted == (low != 0 && size >= 8388608 && low <= UINTPTR_MAX-size
            && here > low && here-low > size/2 && here-low < size));
    if (accepted) {
        assert(here-low > 4194304);
        assert(here < low+size);
    }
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

static void check_workspace_sizes(void) {
    size_t used = arbitrary_size(), len = arbitrary_size();
    size_t cap = arbitrary_size(), limit = arbitrary_size();
    size_t format = format_capacity(used, len, cap, limit);
    size_t aux = aux_capacity(used, len, cap, limit);
    if (!cap || used > cap || cap > limit) {
        assert(!format && !aux);
        return;
    }
    unsigned __int128 total = (unsigned __int128)used + len;
    unsigned __int128 grow = (unsigned __int128)cap + len;
    assert((!format) == (total > cap && grow > limit));
    if (format) {
        assert(total <= format && format <= limit);
        assert(format == (total <= cap ? cap : grow));
    }
    assert((!aux) == (total >= limit));
    if (aux) {
        assert(total <= aux && cap <= aux && aux <= limit);
        if (total <= cap) assert(aux == cap);
        else {
            assert(total + 1 <= aux);
            unsigned __int128 preferred = (unsigned __int128)cap + cap / 2;
            if (cap > limit / 3 * 2 || preferred <= total) assert(aux == total + 1);
            else assert(aux == preferred);
        }
    }
}

static void check_fixed_offset(void) {
    size_t begin = arbitrary_size(), size = arbitrary_size();
    size_t start = arbitrary_size(), len = arbitrary_size();
    size_t offset = fixed_offset(begin, size, start, len);
    unsigned __int128 end = (unsigned __int128)begin + size;
    unsigned __int128 nul = (unsigned __int128)start + len;
    assert((offset != SIZE_MAX) == (begin <= start && nul < end));
    if (offset != SIZE_MAX) {
        assert(begin + offset == start);
        assert(offset + len < size);
    }
}

static void check_buffer_offset(void) {
    uintptr_t base = arbitrary_size(), src = arbitrary_size();
    size_t cap = arbitrary_size(), len = arbitrary_size();
    size_t offset = buffer_offset(base, src, cap, len);
    unsigned __int128 end = (unsigned __int128)base + cap;
    unsigned __int128 last = (unsigned __int128)src + len;
    assert((offset != SIZE_MAX) == (base <= src && src < end && last <= end));
    if (offset != SIZE_MAX) {
        assert(base + offset == src);
        assert(offset < cap && offset + len <= cap);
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

static void check_string_handles(void) {
    int64_t wire=arbitrary_handle();
    StringId id=string_id(wire);
    assert((id.kind==STRING_OOM)==(wire==INT64_MIN));
    assert((id.kind==STRING_EXTERNAL)==(INT64_MIN<wire && wire<0));
    assert((id.kind==STRING_MISSING)==(wire==0));
    assert((id.kind==STRING_EMPTY)==(wire==1));
    assert((id.kind==STRING_COPY)==(wire>1));
    if (id.kind==STRING_EXTERNAL) {
        assert(id.handle>0 && id.handle+wire==0);
    } else if (id.kind==STRING_COPY) {
        assert(id.handle==wire && id.handle>1);
    } else {
        assert(id.handle==0);
    }
    assert(id.handle%HOST_BUCKETS>=0 && id.handle%HOST_BUCKETS<HOST_BUCKETS);
    assert(id.handle%128>=0 && id.handle%128<128);
}

static void check_stack(void) {
    size_t slots = arbitrary_size();
    __CPROVER_assume(slots <= 1000000);
    size_t bytes = stack_bytes(slots);
    assert(bytes >= 80 && bytes <= UINT32_MAX);
    assert(stack_slots(bytes) == slots);
    size_t top=arbitrary_size(), limit=arbitrary_size();
    size_t reserve=finalizer_slots(top,slots);
    assert((reserve!=0)==(top<=999960));
    if (reserve) {
        assert(reserve>=slots && reserve<=1000000 && reserve>=top+40);
        assert((reserve==slots)==(top+40<=slots));
        if (reserve>slots) {
            size_t grown=slots+(slots>>1);
            if (grown>1000000) grown=1000000;
            assert(reserve==(grown>top+40 ? grown : top+40));
        }
        assert(stack_slots(stack_bytes(reserve))==reserve);
    }
    size_t target=shrink_slots(slots,top,limit);
    if (target) {
        assert(target>=44 && target<slots && target>top && target>limit);
        assert(3*target<2*slots);
    }
}

static void check_userdata(size_t alignment) {
    size_t slots = arbitrary_size(), payload = arbitrary_size();
    __CPROVER_assume(slots <= 65535);
    size_t prefix = userdata_offset((uint16_t)slots, alignment);
    if (slots) assert(prefix == ((40 + alignment - 1) / alignment) * alignment + 16 * slots);
    else assert(prefix == 32);
    size_t header = sizeof(HostObject) + (slots ? sizeof(void *) : 0);
    assert(prefix >= header + slots * 16);
    assert(prefix < header + slots * 16 + alignment);
    assert(prefix % alignment == 0);
    if (sizeof(void *) == 8 && alignment == 16)
        assert(prefix == (slots ? 48 + slots * 16 : 32));
    size_t total = userdata_bytes((uint16_t)slots, alignment, payload);
    assert((total == 0) == (payload > (size_t)INT64_MAX - prefix));
    if (total) {
        assert(total <= (size_t)INT64_MAX && total >= prefix);
        assert(total - prefix == payload);
        assert(stream_payload_fits(total,prefix) == (payload>=16));
    }
}

static void check_advance_write(void) {
    int64_t before=arbitrary_handle();
    size_t requested=arbitrary_size(), actual=arbitrary_size();
    __int128 sum=(__int128)before+(__int128)actual;
    int64_t next=advance_write(before,requested,actual);
    assert((next>=0)==(before>=0 && requested<=1024 &&
                      actual<=requested && sum<=INT64_MAX));
    if (next>=0) {
        assert(next==sum);
        assert(next>=before && next-before<=1024);
    }
}

static void check_standard_operation(void) {
    int64_t request=arbitrary_handle(), action=-1;
    int role=standard_operation(request,&action);
    assert((role>=0)==(request>=0 && request<=9));
    if (role<0) {
        assert(action==-1);
        return;
    }
    assert(role<=2);
    if (request==9) {
        assert(role==0 && action==3);
    } else {
        assert(action>=0 && action<=2);
        assert(request==3*role+action);
    }
}

static void check_stream_payload(void) {
    size_t bytes=arbitrary_size(), offset=arbitrary_size();
    unsigned __int128 end=(unsigned __int128)offset+16;
    int ok=stream_payload_fits(bytes,offset);
    assert(ok==(offset>=sizeof(HostObject) && offset%8==0 && end<=bytes));
    if (ok) {
        assert(offset+16<=bytes);
        assert(offset!=0);
    }
}

static void check_dump(void) {
    size_t total = arbitrary_size(), count = arbitrary_size();
    size_t size = dump_payload(total, count);
    unsigned __int128 trailer = (unsigned __int128)count * 4 + 4;
    assert((size != 0) == (count != 0 && trailer < total));
    if (!size) return;
    assert(size + count * 4 + 4 == total);
    size_t index = arbitrary_size(), start = arbitrary_size(), end = arbitrary_size();
    if (index < count) assert(size + index * 4 + 4 <= total - 4);
    if (dump_range(size, start, end, 0)) {
        assert(start + (end - start) == end && end <= size);
    }
    if (dump_range(size, start, end, 1)) {
        assert(start <= end - 1 && end - 1 < size);
    }
}

static void check_load(void) {
    size_t source = arbitrary_size(), name = arbitrary_size();
    size_t mode = arbitrary_size(), limit = arbitrary_size();
    __CPROVER_assume(limit <= (size_t)INT64_MAX);
    int fits = load_fits(source, name, mode, limit);
    unsigned __int128 total = (unsigned __int128)source + name + mode;
    assert(fits == (total <= limit));
    if (fits) {
        int64_t wire = (int64_t)(source + name + mode);
        assert(wire >= 0 && (size_t)wire == total);
        assert((size_t)wire - mode - name == source);
    }
}

static void check_strings(void) {
    size_t len = arbitrary_size();
    size_t copy = string_allocation(len);
    assert((copy == 0) == (len >= (size_t)INT64_MAX - 48));
    if (copy) {
        assert(copy <= INT64_MAX && copy > len);
        assert(copy - len == (len <= 40 ? 25 : 33));
        assert(24 + copy_prefix(len) + len == copy - 1);
    }
}

static void check_file_reply(void) {
    size_t len=arbitrary_size();
    int64_t requested=(int64_t)file_chunk(len);
    int64_t result=arbitrary_handle(), payload=arbitrary_handle();
    assert(requested>=0 && requested<=65536 && (size_t)requested<=len);
    assert(file_reply_fits(0,arbitrary_handle(),result,payload)==(payload==0));
    if (file_reply_fits(1,requested,result,payload)) {
        assert(payload>=0 && (size_t)payload<=len);
        assert(result<=0 ? payload==0 : payload==result && result<=requested);
    }
    if (result>0 && result<=requested) assert(file_reply_fits(1,requested,result,result));
    if (result<=0) assert(file_reply_fits(1,requested,result,0));
}

static void check_file_write(void) {
    size_t len=arbitrary_size(), used=arbitrary_size();
    __CPROVER_assume(used<len && len<=INT64_MAX);
    size_t chunk=file_chunk(len-used);
    assert(chunk && chunk<=65536 && used+chunk<=len);
    assert((int64_t)(used+chunk)>(int64_t)used);
}

int main(void) {
    check_number_bits();
    check_string_handles();
    check_file_reply();
    check_file_write();
    check_strings();
    check_reader();
    check_worker_interval();
    check_workspace_sizes();
    check_buffer_offset();
    check_fixed_offset();
    check_catalog();
    check_decode();
    check_stack();
    check_dump();
    check_load();
    check_advance_write();
    check_standard_operation();
    check_stream_payload();
    check_userdata(8);
    check_userdata(16);
    return 0;
}
