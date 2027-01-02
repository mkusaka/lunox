/* Independent numeric specification of the little-endian LP64 worker ABI.
 * The dispatch helper uses the enum generated from the Rust worker. */
#include "../c-host/reply_frame.h"
#include "../c-host/bounds.h"
#include <assert.h>

static int shape(int64_t tag, int64_t value, int64_t length, uint64_t limit) {
    if (tag == -1) return value == 0 || value == 4;
    if (tag == 0 || tag == 101) return 1;
    if (tag == 207)
        return value != INT64_MIN && value != 0 && (length <= 1024 || value > 0);
    if (tag == 100) return length == 24;
    if (tag == 233) return value >= 0 && value <= 2 && !length;
    if (tag == 234) return value >= 3 && length == 1;
    if (tag == 235) return value >= 1 && length == 1;
    if (tag == 236) return value >= 1 && value != 2 && length == 8;
    if (tag == 237) return value >= 3 && !length;
    if (tag == 238) return value >= 3 && length == 16;
    if (tag == 239) return value >= 1 && value != 2 && length == 1;
    if (tag == 240) return value >= 1 && value != 2 && length == 2;
    if (tag == 241 || tag == 242) return value > 0 && !length;
    if (tag == 232) return value >= 1 && value <= 1000000 && length == 8;
    if ((tag >= 104 && tag <= 107) || tag == 111 || tag == 209)
        return length == 8;
    if ((tag >= 108 && tag <= 110) || (tag >= 112 && tag <= 115) ||
        tag == 122 || tag == 128 || tag == 203 || tag == 208)
        return length == 0;
    if (tag == 118) return length == 16 || length == 32;
    if (tag == 117 || tag == 119 || tag == 210) return length == 16;
    if (tag == 121 || tag == 123) return length == 32;
    if (tag == 103) return value >= 0 && value <= 1;
    if (tag == 116) return value >= 1 && !length;
    if (tag == 124) return 1;
    if (tag == 125) return value == 576 && !length;
    if (tag == 126)
        return value >= -257 && value <= 1024 && (length <= 1 || length == 8);
    if (tag == 127) return value >= 0 && value <= 4 && !length;
    if (tag == 129) return length == 1;
    if (tag == 201) return value >= 0 && value <= (length ? 2 : 5);
    if (tag == 202) return value >= 0 && value <= 8 && length == 8;
    if (tag == 205) return !length || (value == 1024 && length == 1024);
    if (tag == 204) return value == length;
    if (tag==230) return value>=1 && length==8;
    if (tag==231) return value>=0 && value<=3 && length==8;
    if (tag==227) return value>=1 && length>=1025 && (__int128)length+1<=limit;
    if (tag==226) return value>=1 && (length==0 || length>=41);
    if (tag == 219 || tag == 221 || tag == 224 || tag == 225) {
        return length==(tag==221 ? value : 8) && value>=1025 && (__int128)value+1<=limit;
    }
    if (tag == 217) return length==8 && value>=21 && value<=1000000;
    if (tag == 215 || tag == 218 || tag == 220 || tag == 222 || tag == 223 || tag == 228)
        return !length && value>=0;
    if (tag == 216) return !length && value>=0 && value<=1;
    if (tag == 214) return (!value && !length) || (value && length==16);
    if (tag == 213) return value > INT64_MIN && value <= -1 && length == 16;
    if (tag == 212) {
        __int128 magnitude = value < 0 ? -(__int128)value : value;
        return length == 8 && magnitude >= 1 && magnitude <= 1000000;
    }
    if (tag == 211) return length == 16 && value >= -1 && value <= 1024 && value != 0;
    if (tag == 206) return value >= 0 && length == 8;
    return 0;
}

/* Use the production reset operation with an opaque backing block.
 * Allocator results are refusal, in-place resize and relocation. */
#define LUA_MINSTACK 20
typedef struct {
    struct { void *data; uint32_t bytes, base_limit; } stack;
    unsigned char callback_growth;
    unsigned char cancelled, resized, choice;
    void *frames;
    unsigned char prior, replacement;
} lua_State;

static void cancel_continuations(lua_State *L, int64_t after) {
    assert(!after && !L->cancelled && !L->resized);
    L->cancelled=1;
}

static void reset_records(void *frames) {
    assert(!frames);
}

static void *client_resize(lua_State *L, void *ptr, size_t old, size_t bytes) {
    assert(ptr==&L->prior && old==L->stack.bytes && bytes==416);
    assert(L->cancelled && !L->resized);
    assert(!L->stack.base_limit && !L->callback_growth);
    L->resized=1;
    if (!L->choice) return NULL;
    return L->choice==1 ? ptr : &L->replacement;
}

#include "../c-host/reset_stack.inc"

static void check_reset(void) {
    lua_State state={0};
    unsigned char present;
    uint32_t slots;
    __CPROVER_havoc_object(&slots);
    __CPROVER_assume(21<=slots && slots<=1000000);
    __CPROVER_havoc_object(&present);
    unsigned char choice, growth;
    uint32_t base;
    __CPROVER_havoc_object(&choice);
    __CPROVER_havoc_object(&growth);
    __CPROVER_havoc_object(&base);
    state.choice=choice;
    state.callback_growth=growth;
    state.stack.base_limit=base;
    uint32_t old=present ? (uint32_t)stack_bytes(slots) : 0;
    void *prior=present ? &state.prior : NULL;
    state.stack.bytes=old;
    state.stack.data=prior;
    size_t result=reset_stack_size(&state);
    assert(state.cancelled && !state.stack.base_limit && !state.callback_growth);
    assert(state.resized==!!present);
    if (present && state.choice) {
        assert(result==416 && state.stack.bytes==result);
        assert(state.stack.data==(state.choice==1 ? prior : &state.replacement));
    } else {
        assert(!result && state.stack.bytes==old && state.stack.data==prior);
    }
}

int main(void) {
    check_reset();
    size_t path,position;
    __CPROVER_havoc_object(&path);
    __CPROVER_havoc_object(&position);
    size_t suffix=path_suffix(path,position);
    assert((suffix!=SIZE_MAX)==((__uint128_t)position+2<=path));
    if (suffix!=SIZE_MAX) {
        assert(position+2<=path && position+2+suffix==path);
        size_t delimiters=(position!=0 ? 1u : 0u)+(suffix!=0 ? 1u : 0u);
        assert(position+suffix+delimiters<=path);
        assert((position+2==path)==(suffix==0));
    }
    uint64_t slots,native;
    __CPROVER_havoc_object(&slots);
    __CPROVER_havoc_object(&native);
    size_t bytes=closure_extent(slots,native);
    if (slots>255 || native>1 || (native==1 && !slots)) assert(!bytes);
    else {
        assert(bytes>=32 && bytes<=4112);
        if (native) assert(bytes==16*(slots+2));
        else assert(bytes==8*(slots+4));
    }
    int code;
    __CPROVER_havoc_object(&code);
    int error=stream_error(code);
    assert(error>=1 && error<=4096 && -error<0);
    assert((error==4096)==(code==0));
    if (code>=1 && code<=4095) assert(error==code);
    else if (code) assert(error==5);
    int64_t tag, value, length, pending;
    uint64_t limit;
    __CPROVER_havoc_object(&tag);
    __CPROVER_havoc_object(&value);
    int64_t key=table_identity(value);
    assert((key>0)==(value!=0 && value!=INT64_MIN));
    if (key) {
        assert(key>0 && (value<0 ? -key : key)==value);
        assert(table_identity(-key)==key && table_identity(key)==key);
    }
    __CPROVER_havoc_object(&length);
    __CPROVER_havoc_object(&pending);
    __CPROVER_havoc_object(&limit);
    size_t used,goal,received;
    __CPROVER_havoc_object(&used);
    __CPROVER_havoc_object(&goal);
    __CPROVER_havoc_object(&received);
    int64_t file,thread;
    __CPROVER_havoc_object(&file);
    __CPROVER_havoc_object(&thread);
    __int128 raw=-(__int128)file;
    assert(read_binding_valid(file,thread)==(raw>0 && raw<=INT64_MAX && thread>=0));
    if (read_binding_valid(file,thread)) {
        int64_t handle=-file;
        assert(handle>0 && -handle==file);
        assert((int64_t)(size_t)thread==thread);
    }
    int print=print_binding_valid(value,length,thread,received);
    assert(print==(value!=0 && (__int128)received==length && thread>=0 && thread<=1));
    if (print) assert((size_t)length==received);
    int binding=write_binding_valid(value,length,received);
    __int128 magnitude=value<0 ? -(__int128)value : value;
    assert(binding == (magnitude<=INT64_MAX && (value<0 || value>=2) &&
                       received>1024 && (__int128)received==length));
    if (binding) {
        assert(value!=INT64_MIN && (value<0 ? -value : value)>0);
        assert((size_t)length==received);
        if (goal<=received) assert((int64_t)goal>=0 && (int64_t)goal<=length);
    }
    int room=read_room(used,goal,limit);
    assert(room == (goal>=1 && goal<=1024 && (__uint128_t)used+goal<=limit));
    if (room && received<=goal) assert(used+received<=limit);
    int accepted = reply_frame_fits(tag, value, length, pending, limit);
    int valid_size = length >= 0 && (uint64_t)length <= limit;
    if (pending) {
        __int128 signed_id = value;
        __int128 magnitude = signed_id < 0 ? -signed_id : signed_id;
        assert(accepted == (tag == 120 && !length && pending == magnitude));
    } else {
        assert(accepted == (valid_size && shape(tag, value, length, limit)));
    }
    if (accepted) {
        assert(valid_size);
        assert((tag == 120) == (pending > 0));
        if (tag == LX_WRITE_STREAM || tag == LX_BUFFER_STREAM) {
            int64_t role = value % 3, action = value / 3;
            assert(role >= 0 && role < 3);
            assert(action >= 0 && action < 3);
            assert(value == role + 3 * action);
            if (tag == LX_WRITE_STREAM) {
                assert(action <= 1);
                if (action) assert(!length);
            } else {
                assert(length == 8);
            }
        }
        if (tag == 206) assert(length == 8);
        if (tag == 207 && value < 0) {
            assert(-value > 0);
            assert(length <= 1024);
        }
        if (tag == LX_BUFFERED_INPUT) {
            assert(length == sizeof(int64_t[2]) && value != 0);
            assert(value == -1 || (value >= 1 && value <= LUNOX_FILE_BLOCK));
        }
        if (tag == LX_PRINT) assert(value ? length==sizeof(int64_t[2]) : !length);
        if (tag == LX_WRITE_STRING) assert(-value>0 && length==sizeof(int64_t[2]));
        if (tag==LX_SCRATCH_FORMAT) {
            assert(value>0 && length>LUNOX_FILE_BLOCK);
            assert((uint64_t)length+1<=limit);
        }
        if (tag==LX_END_FORMAT) assert(value>0 && (!length || length>40));
        if (tag == LX_BEGIN_RESULT || tag == LX_SCRATCH_RESULT ||
            tag==LX_OPEN_FORMAT || tag==LX_GROW_FORMAT) {
            assert(value>LUNOX_FILE_BLOCK);
            if (tag==LX_SCRATCH_RESULT) assert(length==value);
            else assert(length==sizeof(int64_t));
            size_t count=(size_t)value;
            assert(count+1<=limit);
            if (limit<=INT64_MAX) {
                size_t capacity=aux_capacity(0,count,LUNOX_FILE_BLOCK,INT64_MAX);
                assert(capacity==(count<1536 ? 1536 : count+1));
                assert(count<capacity && capacity<=INT64_MAX);
            }
        }
        if (tag == LX_CANCEL_FRAME) assert(value>0 && length==sizeof(int64_t));
        if (tag == LX_NUMBER_STRING) {
            assert(length==sizeof(int64_t));
            assert((value&1) + 2*((value&2)!=0)==value);
        }
        if (tag == LX_RESERVE_FINALIZERS) {
            assert(value != INT64_MIN);
            int64_t top = value<0 ? -value : value;
            assert(top>0 && top<=1000000);
        }
        if (tag == LX_RESET_FRAMES) assert(value>=0 && !length);
        if (tag == LX_LINE_STACK) {
            assert(length==sizeof(int64_t));
            assert((value+5)*16>=416 && (value+5)*16<=16000080);
        }
        if (tag == 210) assert(length == 16);
    }
}
