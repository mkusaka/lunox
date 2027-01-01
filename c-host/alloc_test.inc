#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

typedef union {
    max_align_t align;
    struct { size_t size; int userdata, string, thread, function; };
} Allocation;
enum {
    ARRAY_BYTES = 4096 * 9 + 4,
    HASH_BYTES = 256 * 24 + 8
};
typedef struct {
    size_t live;
    int reject;
    size_t userdata, limit, strings, threads;
    size_t arrays, hashes, denied;
    int reject_threads, child_pressure, block_buckets, growth, shrink;
    size_t watch_stack, resized;
    int refuse_shrink, force_move;
    size_t moves;
    size_t userdata_calls, userdata_bytes;
    int fail_userdata_once;
    size_t userdata_limit;
    size_t string_calls, string_bytes;
    int fail_string_once, single_hash;
    int reject_tag, reject_initial_stack, fail_growth_once;
    size_t function_bytes, deny_part, buffers;
    size_t functions, deny_function, function_denials;
} Ledger;

static void *tracked_alloc(void *ud, void *ptr, size_t old, size_t size) {
    Ledger *ledger = ud;
    Allocation *block = ptr ? (Allocation *)ptr-1 : NULL;
    if (block) assert(block->size == old);
    if (!size) {
        if (block) {
            assert(ledger->live);
            --ledger->live;
            if (old == 2*LUAL_BUFFERSIZE+1) --ledger->buffers;
            if (old == ARRAY_BYTES) --ledger->arrays;
            if (old == HASH_BYTES) --ledger->hashes;
            if (block->userdata) --ledger->userdata;
            if (block->string) --ledger->strings;
            if (block->thread) --ledger->threads;
            if (block->function) --ledger->functions;
            free(block);
        }
        return NULL;
    }
    if (!ptr && ledger->child_pressure && ledger->userdata &&
        (ledger->child_pressure==1 ? old==LUA_TTHREAD : size==(2*LUA_MINSTACK+5)*16)) {
        ++ledger->denied;
        return NULL;
    }
    if (!ptr && ledger->reject_initial_stack && size==(2*LUA_MINSTACK+5)*16) return NULL;
    if (ptr && old==ledger->watch_stack && old) {
        ledger->resized=size;
        if (ledger->refuse_shrink && size<old) return NULL;
    }
    if (ptr && old==1024 && size==2048) {
        ++ledger->growth;
        if (ledger->block_buckets) return NULL;
    }
    if (ptr && old==2048 && size==1024) ++ledger->shrink;
    if (ptr && ledger->fail_growth_once && size>old) {
        ledger->fail_growth_once=0;
        return NULL;
    }
    if (!ptr && old==LUA_TFUNCTION) {
        ledger->function_bytes=size;
        if (ledger->deny_function && ledger->functions+1>=ledger->deny_function) {
            ++ledger->function_denials;
            return NULL;
        }
    }
    if (!ptr && ledger->reject_tag && old==(size_t)ledger->reject_tag) return NULL;
    if (!ptr && old==0 && size==ledger->deny_part) {
        ledger->denied=size;
        return NULL;
    }
    if (ledger->single_hash && ledger->hashes && size==HASH_BYTES) {
        ledger->denied = size;
        return NULL;
    }
    if (!ptr && old==LUA_TSTRING) {
        ++ledger->string_calls;
        ledger->string_bytes=size;
        if (ledger->fail_string_once) {
            ledger->fail_string_once=0;
            return NULL;
        }
    }
    if (ledger->limit && size > ledger->limit) {
        ledger->denied = size;
        return NULL;
    }
    if (!ptr && old == LUA_TUSERDATA) {
        ++ledger->userdata_calls;
        ledger->userdata_bytes = size;
        if (ledger->userdata_limit && ledger->userdata >= ledger->userdata_limit)
            return NULL;
        if (ledger->fail_userdata_once) {
            ledger->fail_userdata_once = 0;
            return NULL;
        }
    }
    if (!ptr && old == LUA_TTHREAD && ledger->reject_threads) return NULL;
    if (ledger->reject || size > SIZE_MAX-sizeof(Allocation)) return NULL;
    int fresh = !ptr;
    Allocation *p;
    if (block && ledger->force_move) {
        p=malloc(sizeof(Allocation)+size);
        if (!p) return NULL;
        memcpy(p,block,sizeof(Allocation)+(size<old ? size : old));
        free(block);
        ++ledger->moves;
    } else p = realloc(block, sizeof(Allocation)+size);
    if (!p) return NULL;
    if (fresh) {
        ++ledger->live;
        p->userdata = old == LUA_TUSERDATA;
        if (p->userdata) ++ledger->userdata;
        p->string = (old & 15) == LUA_TSTRING;
        if (p->string) ++ledger->strings;
        p->thread = old == LUA_TTHREAD;
        if (p->thread) ++ledger->threads;
        p->function = old == LUA_TFUNCTION;
        if (p->function) ++ledger->functions;
    }
    if (!fresh && old == ARRAY_BYTES) --ledger->arrays;
    if (!fresh && old == HASH_BYTES) --ledger->hashes;
    if (!fresh && old == 2*LUAL_BUFFERSIZE+1) --ledger->buffers;
    if (size == 2*LUAL_BUFFERSIZE+1) ++ledger->buffers;
    if (size == ARRAY_BYTES) ++ledger->arrays;
    if (size == HASH_BYTES) ++ledger->hashes;
    p->size = size;
    return p+1;
}

static void *switched_alloc(void *ud, void *ptr, size_t old, size_t size) {
    return tracked_alloc(ud, ptr, old, size);
}

static int alloc_callback(lua_State *L) {
    lua_pushliteral(L,"ok");
    return 1;
}

static int inspect_source(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    Ledger *state=ud;
    const char *label=lua_touserdata(L,2);
    lua_Debug ar;
    lua_pushvalue(L,1);
    state->reject=1;
    assert(lua_getinfo(L,">S",&ar));
    state->reject=0;
    assert(ar.srclen==strlen(label) && !strcmp(ar.source,label));
    assert(!strcmp(ar.what,"main") && strlen(ar.short_src)==LUA_IDSIZE-1);
    assert(!strncmp(ar.short_src,"...",3));
    assert(!strcmp(ar.short_src+3,label+ar.srclen-(LUA_IDSIZE-4)));
    return 0;
}

static void source_quota(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    char label[512];
    for (int i=0;i<5;i++) {
        memset(label,'a'+i,sizeof(label)-1);
        label[0]='@';
        label[sizeof(label)-1]=0;
        lua_pushcfunction(L,inspect_source);
        assert(!luaL_loadbufferx(L,"return 11",9,label,"t"));
        lua_pushlightuserdata(L,label);
        assert(lua_pcall(L,2,0,0)==LUA_OK);
        lua_gc(L,LUA_GCCOLLECT);
    }
    lua_close(L);
    assert(!state.live);
}

static int scalar_handles(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    Ledger *state = ud;
    static char keys[5 * LUA_MINSTACK];
    state->reject = 1;
    lua_Debug ar;
    assert(lua_getstack(L, 0, &ar));
    assert(lua_getinfo(L, "Slu", &ar));
    assert(!strcmp(ar.what, "C") && !strcmp(ar.source, "=[C]"));
    assert(ar.currentline == -1 && ar.linedefined == -1);
    assert(lua_getstack(L, 0, &ar) && !lua_getstack(L, -1, &ar));
    lua_pushcfunction(L, alloc_callback);
    assert(lua_tocfunction(L, 1) == alloc_callback);
    const void *first = lua_topointer(L, 1);
    assert(first);
    for (size_t i = 0; i < sizeof(keys); ++i) {
        if (i == LUA_MINSTACK) state->reject = 0;
        lua_pushlightuserdata(L, keys+i);
        assert(lua_touserdata(L, -1) == keys+i);
        lua_pop(L, 1);
    }
    state->reject = 1;
    for (size_t i = sizeof(keys); i > 0; --i) {
        lua_pushlightuserdata(L, keys+i-1);
        assert(lua_topointer(L, -1) == keys+i-1);
        lua_pop(L, 1);
    }
    assert(lua_topointer(L, 1) == first);
    state->reject = 0;
    return 0;
}

static const char *aux_format(lua_State *L, const char *fmt, ...);

static int tracked_writer(lua_State *L, const void *ptr, size_t len, void *ud) {
    int *mode = ud;
    if (!ptr) {
        assert(!len && *mode == 0);
        *mode = -1;
        return 0;
    }
    if (*mode == 1) return 17;
    if (*mode == 2) {
        lua_pushinteger(L, 83);
        return lua_error(L);
    }
    if (*mode == 3) {
        assert(len);
        unsigned char first = *(const unsigned char *)ptr;
        int inner = 0;
        lua_pushvalue(L, 1);
        assert(!lua_dump(L, tracked_writer, &inner, 1) && inner == -1);
        lua_pop(L, 1);
        assert(*(const unsigned char *)ptr == first);
        *mode = 0;
    }
    return 0;
}

static int exercise_dump(lua_State *L) {
    int mode = (int)lua_tointeger(L, 2);
    lua_pop(L, 1);
    int result = lua_dump(L, tracked_writer, &mode, 0);
    assert(result == (mode == 1 ? 17 : 0));
    assert(mode == 1 || mode == -1);
    assert(lua_gettop(L) == 1);
    return 0;
}

typedef struct { int calls, stop, empty, ended, saved; const void *anchor; } DumpProbe;
static int field_writer(lua_State *L, const void *ptr, size_t len, void *ud) {
    DumpProbe *probe=ud;
    static const size_t header[]={4,1,1,6,1,4,1,4,1,8,1,8,1};
    assert(lua_gettop(L)==2 && lua_isfunction(L,1) && lua_istable(L,2));
    if (!probe->calls) {
        assert(len==4 && !memcmp(ptr,LUA_SIGNATURE,4));
        probe->anchor=lua_topointer(L,2);
    }
    assert(probe->anchor && lua_topointer(L,2)==probe->anchor);
    if (!ptr) {
        assert(!len && !probe->ended);
        probe->ended=1;
        return 0;
    }
    if ((size_t)probe->calls<sizeof(header)/sizeof(*header))
        assert(len==header[probe->calls]);
    if (len==0) ++probe->empty;
    if (lua_getfield(L,2,"quartz-marker")==LUA_TNUMBER) {
        assert(lua_tointeger(L,-1)==1);
        probe->saved=1;
    }
    lua_pop(L,1);
    ++probe->calls;
    return probe->calls==probe->stop ? 37 : 0;
}

static int inspect_dump(lua_State *L) {
    DumpProbe probe={0};
    int result=lua_dump(L,field_writer,&probe,1);
    assert(!result && probe.calls>13 && probe.ended && probe.empty==1 && probe.saved);
    assert(lua_gettop(L)==1);
    probe=(DumpProbe){.stop=8};
    result=lua_dump(L,field_writer,&probe,0);
    assert(result==37 && probe.calls==8 && !probe.ended && lua_gettop(L)==1);
    return 0;
}

static void writer_boundaries(lua_State *L, Ledger *state) {
    for (int deny=1;deny>=0;--deny) {
        lua_pushcfunction(L,inspect_dump);
        assert(!luaL_loadstring(L,"return 'quartz-marker'"));
        state->reject_tag=deny?LUA_TTABLE:0;
        int status=lua_pcall(L,1,0,0);
        state->reject_tag=0;
        assert(status==(deny?LUA_ERRMEM:LUA_OK));
        if (deny) lua_pop(L,1);
    }
    assert(!lua_gettop(L));
}

static void dump_lifetimes(lua_State *L, Ledger *state) {
    assert(lua_gettop(L) == 0);
    lua_pushcfunction(L, exercise_dump);
    assert(luaL_loadstring(L, "return 41") == LUA_OK);
    lua_gc(L, LUA_GCCOLLECT);
    size_t before = state->live;
    for (int mode=0; mode<4; ++mode) {
        lua_pushvalue(L, 1);
        lua_pushvalue(L, 2);
        lua_pushinteger(L, mode);
        int status = lua_pcall(L, 2, 0, 0);
        if (mode == 2) {
            assert(status == LUA_ERRRUN && lua_tointeger(L, -1) == 83);
            lua_pop(L, 1);
        } else assert(status == LUA_OK);
        lua_gc(L, LUA_GCCOLLECT);
        assert(state->live <= before);
    }
    lua_settop(L, 0);
}

static int large_table(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    Ledger *state=ud;
    state->limit=(size_t)lua_tointeger(L,1);
    lua_createtable(L,4096,129);
    return 1;
}

static void table_quotas(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    for (int array=0; array<2; ++array) {
        lua_pushcfunction(L,large_table);
        lua_pushinteger(L,array ? HASH_BYTES : HASH_BYTES-1);
        state->denied=0;
        int status=lua_pcall(L,1,1,0);
        state->limit=0;
        assert(status==LUA_ERRMEM);
        assert(state->denied==(array ? ARRAY_BYTES : HASH_BYTES));
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!state->arrays && !state->hashes);
    }
    lua_pushcfunction(L,large_table);
    lua_pushinteger(L,ARRAY_BYTES);
    assert(lua_pcall(L,1,1,0)==LUA_OK);
    state->limit=0;
    lua_pushinteger(L,42);
    lua_rawseti(L,-2,4096);
    lua_gc(L,LUA_GCCOLLECT);
    assert(state->arrays==1 && state->hashes==1);
    assert(lua_rawgeti(L,-1,4096)==LUA_TNUMBER && lua_tointeger(L,-1)==42);
    lua_pop(L,2);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!state->arrays && !state->hashes);
}

static int write_key(lua_State *L) {
    lua_pushinteger(L,42);
    if (lua_toboolean(L,3)) lua_rawseti(L,1,lua_tointeger(L,2));
    else lua_seti(L,1,lua_tointeger(L,2));
    return 0;
}

static void rehash_quotas(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    for (int raw=0; raw<=1; ++raw) {
        /* Array growth, hash growth, then a mixed rehash in which the
         * replacement hash succeeds but the new array is refused. */
        for (int mode=0; mode<3; ++mode) {
            int first=mode==0 ? 1 : -1;
            int second=mode==0 ? 2 : mode==1 ? -2 : 1;
            size_t bytes=mode==0 ? 22 : mode==1 ? 48 : 13;
            lua_createtable(L,mode==0,mode!=0);
            const void *address=lua_topointer(L,1);
            lua_pushinteger(L,71);
            lua_rawseti(L,1,first);
            for (int retry=0; retry<=1; ++retry) {
                lua_pushcfunction(L,write_key);
                lua_pushvalue(L,1);
                lua_pushinteger(L,second);
                lua_pushboolean(L,raw);
                state->denied=0;
                state->deny_part=retry ? 0 : bytes;
                int status=lua_pcall(L,3,0,0);
                state->deny_part=0;
                if (!retry) {
                    assert(status==LUA_ERRMEM && state->denied==bytes);
                    lua_pop(L,1);
                    assert(lua_rawgeti(L,1,second)==LUA_TNIL);
                } else {
                    assert(status==LUA_OK);
                    assert(lua_rawgeti(L,1,second)==LUA_TNUMBER && lua_tointeger(L,-1)==42);
                }
                lua_pop(L,1);
                assert(lua_topointer(L,1)==address);
                assert(lua_rawgeti(L,1,first)==LUA_TNUMBER && lua_tointeger(L,-1)==71);
                lua_pop(L,1);
            }
            lua_pop(L,1);
        }
    }
    lua_gc(L,LUA_GCCOLLECT);
}

/* The base library primitive is dispatched separately from lua_rawseti.
 * Refusing the new array must leave the old hash and its contents intact. */
static void base_rawset_quota(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    luaL_requiref(L,LUA_GNAME,luaopen_base,1);
    lua_pop(L,1);
    lua_createtable(L,0,1);
    lua_pushinteger(L,12);
    lua_rawseti(L,1,-1);
    const void *address=lua_topointer(L,1);
    for (int retry=0; retry<=1; ++retry) {
        assert(lua_getglobal(L,"rawset")==LUA_TFUNCTION);
        lua_pushvalue(L,1);
        lua_pushinteger(L,1);
        lua_pushinteger(L,23);
        state.deny_part=retry ? 0 : 13;
        int status=lua_pcall(L,3,1,0);
        state.deny_part=0;
        if (!retry) {
            assert(status==LUA_ERRMEM && state.denied==13);
            assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
            assert(lua_rawgeti(L,1,1)==LUA_TNIL);
        } else {
            assert(status==LUA_OK && lua_rawequal(L,1,2));
            assert(lua_rawgeti(L,1,1)==LUA_TNUMBER && lua_tointeger(L,-1)==23);
        }
        lua_pop(L,2);
        assert(lua_topointer(L,1)==address);
        assert(lua_rawgeti(L,1,-1)==LUA_TNUMBER && lua_tointeger(L,-1)==12);
        lua_pop(L,1);
    }
    lua_close(L);
    assert(!state.live);
}

static void move_quota(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    luaL_requiref(L,LUA_TABLIBNAME,luaopen_table,1);
    for (int overlap=0; overlap<=1; ++overlap) {
        lua_createtable(L,4,0);
        for (int i=1; i<=4; ++i) {
            lua_pushinteger(L,11*i);
            lua_rawseti(L,2,i);
        }
        /* A right shift writes the highest key first. A disjoint move
         * to 4..6 overwrites 4 before the first allocation at key 5. */
        for (int retry=0; retry<=1; ++retry) {
            assert(lua_getfield(L,1,"move")==LUA_TFUNCTION);
            lua_pushvalue(L,2);
            lua_pushinteger(L,1);
            lua_pushinteger(L,overlap ? 4 : 3);
            lua_pushinteger(L,overlap ? 2 : 4);
            state.deny_part=retry ? 0 : 76;
            int status=lua_pcall(L,4,1,0);
            state.deny_part=0;
            if (retry) assert(status==LUA_OK && lua_rawequal(L,2,3));
            else assert(status==LUA_ERRMEM && state.denied==76);
            lua_pop(L,1);
            for (int key=1; key<=6; ++key) {
                int expected=key<=4 ? key*11 : 0;
                if (overlap && retry && key>=2 && key<=5) expected=(key-1)*11;
                if (!overlap && key>=4 && (retry || key==4)) expected=(key-3)*11;
                int tag=lua_rawgeti(L,2,key);
                if (expected) assert(tag==LUA_TNUMBER && lua_tointeger(L,-1)==expected);
                else assert(tag==LUA_TNIL);
                lua_pop(L,1);
            }
        }
        lua_pop(L,1);
    }
    lua_close(L);
    assert(!state.live);
}

static int store_reference(lua_State *L) {
    lua_pushinteger(L,71);
    int id=luaL_ref(L,1);
    lua_pushinteger(L,id);
    return 1;
}

static void reference_quota(lua_State *L,Ledger *state) {
    assert(!lua_gettop(L));
    lua_newtable(L);
    const void *address=lua_topointer(L,1);
    /* First refuse the free-list head, then refuse the value slot.
     * A retry must pick up the committed head and start at key 2. */
    for (int i=0; i<2; ++i) {
        lua_pushcfunction(L,store_reference);
        lua_pushvalue(L,1);
        state->denied=0;
        state->deny_part=i ? 22 : 13;
        int status=lua_pcall(L,1,1,0);
        state->deny_part=0;
        assert(status==LUA_ERRMEM && state->denied==(i ? 22u : 13u));
        lua_pop(L,1);
        assert(lua_topointer(L,1)==address && lua_rawlen(L,1)==(lua_Unsigned)i);
        if (i) {
            assert(lua_rawgeti(L,1,1)==LUA_TNUMBER && lua_tointeger(L,-1)==0);
            lua_pop(L,1);
        }
    }
    lua_pushcfunction(L,store_reference);
    lua_pushvalue(L,1);
    assert(!lua_pcall(L,1,1,0) && lua_tointeger(L,-1)==2);
    lua_pop(L,1);
    assert(lua_rawgeti(L,1,2)==LUA_TNUMBER && lua_tointeger(L,-1)==71);
    lua_pop(L,1);
    state->reject=1;
    luaL_unref(L,1,2);
    lua_pushinteger(L,83);
    assert(luaL_ref(L,1)==2);
    state->reject=0;
    assert(lua_rawgeti(L,1,2)==LUA_TNUMBER && lua_tointeger(L,-1)==83);
    lua_pop(L,2);
}

static int rejected_object(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    int closure = lua_toboolean(L, 1);
    ((Ledger *)ud)->reject = 1;
    if (closure) lua_pushcclosure(L, rejected_object, 1);
    else lua_createtable(L, 4, 4);
    return 1;
}

typedef struct { size_t used; char bytes[1024]; } ConstructorChunk;
static int save_constructor(lua_State *L,const void *p,size_t n,void *context) {
    (void)L;
    ConstructorChunk *chunk=context;
    assert(n<=sizeof(chunk->bytes)-chunk->used);
    if (n) memcpy(chunk->bytes+chunk->used,p,n);
    chunk->used+=n;
    return 0;
}

/* A binary chunk owns its source string from load on. Debug queries
 * borrow it as they do for source text. */
static void bytecode_source_quota(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    char label[512];
    memset(label,'b',sizeof(label)-1);
    label[0]='@';
    label[sizeof(label)-1]=0;
    ConstructorChunk chunk={0};
    assert(!luaL_loadbufferx(L,"return 11",9,label,"t"));
    assert(!lua_dump(L,save_constructor,&chunk,0));
    lua_settop(L,0);
    lua_pushcfunction(L,inspect_source);
    assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=binary","b"));
    lua_pushlightuserdata(L,label);
    assert(lua_pcall(L,2,0,0)==LUA_OK);
    lua_close(L);
    assert(!state.live);
}

/* Changing the allocator can be a callback's final operation. There
 * need not be another C request before the next guest string result. */
static void *reject_new_text(void *ud,void *p,size_t old,size_t size) {
    if (!p && old==LUA_TSTRING && size) return NULL;
    return luaL_alloc(ud,p,old,size);
}

static int arm_text_quota(lua_State *L) {
    lua_setallocf(L,reject_new_text,NULL);
    return 0;
}

static void arm_text_warning(void *ud,const char *message,int more) {
    assert(!more && !strcmp(message,"arm"));
    arm_text_quota(ud);
}

static void arm_text_hook(lua_State *L,lua_Debug *ar) {
    assert(ar->event==LUA_HOOKCOUNT);
    lua_sethook(L,NULL,0,0);
    arm_text_quota(L);
}

static int convert_upvalue(lua_State *L) {
    size_t n;
    const char *s=lua_tolstring(L,lua_upvalueindex(1),&n);
    assert(s && n==strlen(s) && !lua_gettop(L));
    assert(lua_type(L,lua_upvalueindex(1))==LUA_TSTRING);
    lua_pushvalue(L,lua_upvalueindex(1));
    assert(lua_tostring(L,-1)==s);
    return 1;
}

static int change_converted_upvalue(lua_State *L) {
    lua_pushvalue(L,lua_upvalueindex(1));
    assert(lua_getupvalue(L,-1,1));
    assert(lua_type(L,-1)==LUA_TSTRING && !strcmp(lua_tostring(L,-1),"52743"));
    lua_pop(L,1);
    lua_pushliteral(L,"replacement");
    assert(lua_setupvalue(L,-2,1));
    return 0;
}

static int read_converted_upvalue(lua_State *L) {
    lua_gc(L,LUA_GCRESTART);
    size_t n;
    const char *text=lua_tolstring(L,lua_upvalueindex(1),&n);
    assert(text && n==11 && !strcmp(text,"replacement"));
    assert(!lua_gettop(L) && lua_tostring(L,lua_upvalueindex(1))==text);
    return 0;
}

static void upvalue_conversion_gc(void) {
    for (int cached=0;cached<2;cached++) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,0);
        if (cached) lua_pushliteral(L,"52743");
        lua_pushinteger(L,52743);
        lua_pushcclosure(L,read_converted_upvalue,1);
        lua_newtable(L);
        lua_newtable(L);
        lua_pushvalue(L,-3);
        lua_pushcclosure(L,change_converted_upvalue,1);
        lua_setfield(L,-2,"__gc");
        lua_setmetatable(L,-2);
        lua_pop(L,1);
        lua_call(L,0,0);
        lua_close(L);
    }
}

static void upvalue_conversion_quota(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    for (int integral=0;integral<=1;integral++) {
        if (integral) lua_pushinteger(L,52698741);
        else lua_pushnumber(L,92486.25);
        lua_pushcclosure(L,convert_upvalue,1);
        lua_pushvalue(L,1);
        state.reject_tag=LUA_TSTRING;
        int status=lua_pcall(L,0,1,0);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM);
        lua_pop(L,1);
        assert(lua_getupvalue(L,1,1));
        assert(lua_type(L,-1)==LUA_TNUMBER && lua_isinteger(L,-1)==integral);
        assert(lua_tonumber(L,-1)==(integral ? 52698741 : 92486.25));
        lua_pop(L,1);
        lua_pushvalue(L,1);
        assert(!lua_pcall(L,0,1,0));
        assert(lua_getupvalue(L,1,1));
        assert(lua_type(L,-1)==LUA_TSTRING && lua_rawequal(L,-1,-2));
        assert(!strcmp(lua_tostring(L,-1),integral ? "52698741" : "92486.25"));
        lua_settop(L,0);
    }
    lua_close(L);
    assert(!state.live);
}

static void callback_text_quota(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
    lua_setwarnf(L,arm_text_warning,L);
    static const char *const scripts[]={
        "local change=...; change(); return string.rep('ab',64)",
        "warn('arm'); return string.rep('ab',64)",
        "return string.rep('ab',64)"
    };
    for (int mode=0;mode<3;mode++) {
        assert(!luaL_loadstring(L,scripts[mode]));
        ConstructorChunk chunk={0};
        assert(!lua_dump(L,save_constructor,&chunk,1));
        assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=callback","b"));
        for (int i=1;i<=2;i++) {
            lua_pushvalue(L,i);
            if (!mode) lua_pushcfunction(L,arm_text_quota);
            if (mode==2) lua_sethook(L,arm_text_hook,LUA_MASKCOUNT,1);
            int status=lua_pcall(L,!mode,1,0);
            assert(lua_getallocf(L,NULL)==reject_new_text);
            lua_setallocf(L,luaL_alloc,NULL);
            assert(status==LUA_ERRMEM && lua_gettop(L)==3);
            assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
            lua_pop(L,1);
        }
        lua_settop(L,0);
    }
    /* The reader enters load with the default allocator, then switches
     * it before the parser has seen the first byte of source. */
    assert(!luaL_loadstring(L,
        "local arm=...; local first=true; return load(function() "
        "if first then first=false; arm(); "
        "return \"return 'abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJ'\" end end)"));
    lua_pushcfunction(L,arm_text_quota);
    int status=lua_pcall(L,1,2,0);
    assert(lua_getallocf(L,NULL)==reject_new_text);
    lua_setallocf(L,luaL_alloc,NULL);
    assert(status==LUA_OK && lua_isnil(L,1));
    assert(!strcmp(lua_tostring(L,2),"not enough memory"));
    lua_close(L);
}

static const char *lexer_quota_reader(lua_State *L,void *ud,size_t *len) {
    (void)L;
    int *calls=ud;
    const char *pieces[]={"return ", "42", NULL};
    assert(*calls<3);
    const char *piece=pieces[(*calls)++];
    *len=piece ? strlen(piece) : 0;
    return piece;
}

static void lexer_buffer_quota(void) {
    for (int streamed=0;streamed<=1;streamed++) {
        Ledger ledger={0};
        int calls=0;
        lua_State *L=lua_newstate(tracked_alloc,&ledger,42);
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        for (int refuse=1;refuse>=0;refuse--) {
            lua_pushinteger(L,17);
            ledger.deny_part=refuse ? 32 : 0;
            int status=streamed ? lua_load(L,lexer_quota_reader,&calls,"=lexer","t")
                               : luaL_loadbufferx(L,"return 42",9,"=lexer","t");
            ledger.deny_part=0;
            assert(lua_gettop(L)==2 && lua_tointeger(L,1)==17);
            if (refuse) {
                assert(status==LUA_ERRMEM && ledger.denied==32);
                assert(!strcmp(lua_tostring(L,2),"not enough memory"));
                assert(calls==streamed);
            } else {
                assert(status==LUA_OK && calls==(streamed ? 3 : 0));
                assert(lua_pcall(L,0,1,0)==LUA_OK && lua_tointeger(L,2)==42);
            }
            lua_settop(L,0);
            calls=0;
        }
        lua_close(L);
        assert(!ledger.live);
    }
}

static int guest_quota_reader(lua_State *L) {
    int *calls=lua_touserdata(L,lua_upvalueindex(1));
    if (++*calls!=1) return 0;
    lua_pushliteral(L,"return 42");
    return 1;
}

static void guest_reader_closure_quota(void) {
    Ledger ledger={0};
    int calls=0;
    lua_State *L=lua_newstate(tracked_alloc,&ledger,42);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    lua_gc(L,LUA_GCSTOP);
    assert(!luaL_loadstring(L,"return load(..., '=guest-reader', 't')"));
    lua_pushlightuserdata(L,&calls);
    lua_pushcclosure(L,guest_quota_reader,1);

    const int tags[]={LUA_TFUNCTION,LUA_NUMTYPES+1};
    for (size_t i=0;i<sizeof(tags)/sizeof(*tags);i++) {
        lua_pushvalue(L,1);
        lua_pushvalue(L,2);
        ledger.reject_tag=tags[i];
        assert(lua_pcall(L,1,2,0)==LUA_OK);
        ledger.reject_tag=0;
        assert(calls==1 && lua_isnil(L,-2));
        assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
        lua_pop(L,2);
        calls=0;
    }

    assert(lua_pcall(L,1,2,0)==LUA_OK);
    assert(calls==2 && lua_isfunction(L,1) && lua_isnil(L,2));
    lua_pop(L,1);
    assert(lua_pcall(L,0,1,0)==LUA_OK && lua_tointeger(L,1)==42);
    lua_close(L);
    assert(!ledger.live);
}

static int hook_finalized, hook_use_setlocal;

static int finalize_hook_argument(lua_State *L) {
    hook_finalized |= *(int *)lua_touserdata(L,1);
    return 0;
}

static void push_hook_argument(lua_State *L,int flag) {
    *(int *)lua_newuserdatauv(L,sizeof(int),0)=flag;
    luaL_setmetatable(L,"hook-argument");
}

static void replace_hook_argument(lua_State *L,lua_Debug *ar) {
    assert(ar->event==LUA_HOOKCALL && lua_gettop(L)==2);
    lua_sethook(L,NULL,0,0);
    push_hook_argument(L,2);
    if (hook_use_setlocal) {
        const char *name=lua_setlocal(L,ar,1);
        assert(name && !strcmp(name,"x"));
    } else lua_replace(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(hook_finalized==1);
}

static void check_edited_hook_argument(void) {
    for (int binary=0;binary<=1;++binary) {
        for (hook_use_setlocal=0;hook_use_setlocal<=1;++hook_use_setlocal) {
            lua_State *L=luaL_newstate();
            assert(L && luaL_newmetatable(L,"hook-argument"));
            lua_pushcfunction(L,finalize_hook_argument);
            lua_setfield(L,-2,"__gc");
            lua_pop(L,1);
            assert(luaL_dostring(L,"return function(x) return x end")==LUA_OK);
            if (binary) {
                ConstructorChunk chunk={0};
                assert(!lua_dump(L,save_constructor,&chunk,0));
                lua_pop(L,1);
                assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=hook-argument","b"));
            }
            hook_finalized=0;
            push_hook_argument(L,1);
            lua_gc(L,LUA_GCCOLLECT);
            lua_sethook(L,replace_hook_argument,LUA_MASKCALL,0);
            assert(lua_pcall(L,1,1,0)==LUA_OK);
            assert(lua_isuserdata(L,1) && *(int *)lua_touserdata(L,1)==2);
            assert(hook_finalized==1);
            lua_pop(L,1);
            lua_gc(L,LUA_GCCOLLECT);
            assert(hook_finalized==3);
            lua_close(L);
        }
    }
}

static int hook_stack_calls, hook_stack_nested;

static void hook_stack_probe(lua_State *L,lua_Debug *ar) {
    assert(ar->event==LUA_HOOKCALL);
    int top=hook_stack_nested ? (hook_stack_calls ? 12 : 13) : 24;
    assert(lua_gettop(L)==top);
    ++hook_stack_calls;
}

static void hook_stack_quota(void) {
    static const char *const scripts[]={
        "local a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x; x=42; return x",
        "local function inner() local a,b,c,d,e,f,g,h,i,j,k,l; l=42; return l end "
        "return function() local a,b,c,d,e,f,g,h,i,j,k,l; local r=inner(); return r end"
    };
    for (int nested=0;nested<=1;nested++) {
        Ledger ledger={0};
        lua_State *L=lua_newstate(tracked_alloc,&ledger,42);
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        assert(!luaL_loadstring(L,scripts[nested]));
        if (nested) assert(lua_pcall(L,0,1,0)==LUA_OK);
        lua_sethook(L,hook_stack_probe,LUA_MASKCALL,0);
        hook_stack_calls=0;
        hook_stack_nested=nested;
        lua_pushvalue(L,1);
        ledger.limit=ledger.watch_stack=(2*LUA_MINSTACK+5)*16;
        assert(lua_pcall(L,0,1,0)==LUA_ERRMEM);
        ledger.limit=0;
        assert(hook_stack_calls==nested && ledger.resized>ledger.watch_stack);
        assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
        lua_pop(L,1);

        hook_stack_calls=0;
        assert(lua_pcall(L,0,1,0)==LUA_OK);
        assert(hook_stack_calls==1+nested && lua_tointeger(L,1)==42);
        lua_close(L);
        assert(!ledger.live);
    }
}

static int vararg_hook_tops[3], vararg_hook_events[3], vararg_hook_calls;

static void vararg_hook_probe(lua_State *L,lua_Debug *ar) {
    assert(vararg_hook_calls<3);
    vararg_hook_tops[vararg_hook_calls]=lua_gettop(L);
    vararg_hook_events[vararg_hook_calls++]=ar->event;
}

static void vararg_hook_stack_quota(void) {
    static const struct {
        const char *source;
        int args, entered, calls, top[3], tail, result, prefix;
        size_t denied;
    } cases[]={
        {"return function(...) local a,b,c,d,e,f,g,h,i,j,k,p; p=42; "
         "return p + (... or 0) end", 2, 0, 1, {14}, 0, 43, 0, 0},
        {"return function(...) local a,b,c,d,e,f,g,h,i,j,k,p; p=42; "
         "return p + (... or 0) end", 16, 0, 1, {14}, 0, 43, 7, 1040},
        {"local function f(x,...) local a,b,c,d,e,f,g,h,i,j,k,l; l=42; "
         "local t=...; return l+x+t end; return function() "
         "local a,b,c,d,e,v,g,h,i; local r=f(1,2,3); return r end",
         0, 1, 2, {13,16}, 0, 45, 0, 0},
        {"local function f(x,...t) local a,b,c,d,e,f,g,h,i,j,k,l; l=42; "
         "return l+x+t[1] end; return function() "
         "local a,b,c,d,e,v,g,h,i; local r=f(1,2,3); return r end",
         0, 1, 2, {13,16}, 0, 45, 0, 0},
        {"local function f(x,...) local a,b,c,d,e,f,g,h,i,j,k,l; l=42; "
         "local t=...; return l+x+t end; return function() "
         "local a,b,c,d,e,v,g,h,i; return f(1,2,3) end",
         0, 1, 2, {13,16}, 1, 45, 0, 0},
        {"local function f(x) local a,b,c,d,e,f,g,h,i,j,k; k=42; return k+x end; "
         "local function g() return f(1) end; return function() "
         "local a,b,c,d,e,v,g0,h,i; local r=g(); return r end",
         0, 2, 3, {10,2,13}, 1, 43, 0, 0},
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        Ledger ledger={0};
        lua_State *L=lua_newstate(tracked_alloc,&ledger,42);
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        assert(!luaL_loadstring(L,cases[i].source));
        assert(lua_pcall(L,0,1,0)==LUA_OK);
        for (int j=0;j<cases[i].prefix;j++) lua_pushnil(L);
        assert(lua_checkstack(L,cases[i].args+1));
        lua_sethook(L,vararg_hook_probe,LUA_MASKCALL,0);
        for (int retry=0;retry<2;retry++) {
            lua_pushvalue(L,1);
            for (int j=1;j<=cases[i].args;j++) lua_pushinteger(L,j);
            vararg_hook_calls=0;
            ledger.watch_stack=(2*LUA_MINSTACK+5)*16;
            ledger.limit=retry ? 0 : ledger.watch_stack;
            int status=lua_pcall(L,cases[i].args,1,0);
            ledger.limit=0;
            assert(lua_gettop(L)==2+cases[i].prefix);
            if (retry) {
                assert(status==LUA_OK && lua_tointeger(L,-1)==cases[i].result);
            } else {
                assert(status==LUA_ERRMEM && ledger.resized>ledger.watch_stack);
                if (cases[i].denied) assert(ledger.resized==cases[i].denied);
                assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
            }
            assert(vararg_hook_calls==(retry ? cases[i].calls : cases[i].entered));
            for (int j=0;j<vararg_hook_calls;j++) {
                assert(vararg_hook_tops[j]==cases[i].top[j]);
                int tail=cases[i].tail && j==cases[i].calls-1;
                assert(vararg_hook_events[j]==(tail ? LUA_HOOKTAILCALL : LUA_HOOKCALL));
            }
            lua_pop(L,1);
        }
        lua_close(L);
        assert(!ledger.live);
    }
}

static void loop_quota(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    for (int offset=0; offset<=1; ++offset) {
        const char *src=offset ? "local t=...; for i=1,65 do t[i]=i+7 end"
                               : "local t=...; for i=1,65 do t[i]=i end";
        assert(!luaL_loadstring(L,src));
        ConstructorChunk chunk={0};
        assert(!lua_dump(L,save_constructor,&chunk,1));
        assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=store","b"));
        for (int index=1; index<=2; ++index) {
            lua_newtable(L);
            for (int retry=0; retry<=1; ++retry) {
                lua_pushvalue(L,index);
                lua_pushvalue(L,3);
                state->denied=0;
                state->deny_part=retry ? 0 : 16*9+4;
                int status=lua_pcall(L,1,0,0);
                state->deny_part=0;
                if (retry) assert(status==LUA_OK);
                else {
                    assert(status==LUA_ERRMEM && state->denied==16*9+4);
                    lua_pop(L,1);
                }
                int last=retry ? 65 : 8;
                assert(lua_rawlen(L,3)==(lua_Unsigned)last);
                for (int i=1; i<=last; ++i) {
                    assert(lua_rawgeti(L,3,i)==LUA_TNUMBER);
                    assert(lua_tointeger(L,-1)==i+offset*7);
                    lua_pop(L,1);
                }
                assert(lua_rawgeti(L,3,last+1)==LUA_TNIL);
                lua_pop(L,1);
            }
            lua_pop(L,1);
        }
        lua_settop(L,0);
        lua_gc(L,LUA_GCCOLLECT);
    }
}

static void list_quota(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    assert(!luaL_loadstring(L,"return {71,...}"));
    ConstructorChunk chunk={0};
    assert(!lua_dump(L,save_constructor,&chunk,1));
    assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=list","b"));
    for (int index=1; index<=2; ++index) {
        for (int retry=0; retry<=1; ++retry) {
            lua_pushvalue(L,index);
            lua_pushinteger(L,72);
            lua_pushinteger(L,73);
            state->denied=0;
            state->deny_part=retry ? 0 : 31;  /* 3 slots, no power-of-two rounding */
            int status=lua_pcall(L,2,1,0);
            state->deny_part=0;
            if (!retry) assert(status==LUA_ERRMEM && state->denied==31);
            else {
                assert(status==LUA_OK && lua_rawlen(L,3)==3);
                for (int i=1; i<=3; ++i) {
                    assert(lua_rawgeti(L,3,i)==LUA_TNUMBER && lua_tointeger(L,-1)==70+i);
                    lua_pop(L,1);
                }
            }
            lua_pop(L,1);
        }
    }
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
}

static void script_allocations(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    for (int closure=0; closure<=1; ++closure) {
        const char *src=closure ? "local x=71 return function() return x end" : "return {71}";
        assert(!luaL_loadstring(L,src));
        ConstructorChunk chunk={0};
        assert(!lua_dump(L,save_constructor,&chunk,1));
        assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=constructor","b"));
        for (int index=1; index<=2; ++index) {
            lua_pushvalue(L,index);
            state->reject_tag=closure ? LUA_TFUNCTION : LUA_TTABLE;
            int status=lua_pcall(L,0,1,0);
            state->reject_tag=0;
            assert(status==LUA_ERRMEM);
            lua_pop(L,1);
            lua_pushvalue(L,index);
            assert(!lua_pcall(L,0,1,0));
            state->reject=1;
            const void *p=lua_topointer(L,3);
            assert(p && lua_topointer(L,3)==p);
            state->reject=0;
            lua_gc(L,LUA_GCCOLLECT);
            assert(lua_topointer(L,3)==p);
            if (closure) lua_call(L,0,1);
            else {
                lua_rawgeti(L,3,1);
                lua_remove(L,3);
            }
            assert(lua_tointeger(L,3)==71);
            lua_pop(L,1);
        }
        lua_settop(L,0);
    }
    for (int i=0; i<6; ++i) lua_pushinteger(L,i);
    lua_pushcclosure(L,alloc_callback,6);
    if (sizeof(void *)==8) assert(state->function_bytes==32+6*16);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
}

static void object_lifetimes(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    for (int closure=0; closure<=1; ++closure) {
        lua_pushcfunction(L, rejected_object);
        lua_pushboolean(L, closure);
        int status = lua_pcall(L, 1, 1, 0);
        state->reject = 0;
        assert(status == LUA_ERRMEM);
        lua_pop(L, 1);
    }
    lua_gc(L, LUA_GCCOLLECT);
    size_t before = state->live;
    for (int trial=0; trial<4; ++trial) {
        lua_createtable(L, 4, 8);
        lua_pushinteger(L, 17);
        lua_pushcclosure(L, rejected_object, 1);
        state->reject = 1;
        const void *table = lua_topointer(L, 1);
        const void *fn = lua_topointer(L, 2);
        assert(table && fn && table != fn);
        state->reject = 0;
        lua_gc(L, LUA_GCCOLLECT);
        assert(lua_topointer(L, 1) == table && lua_topointer(L, 2) == fn);
        lua_settop(L, 0);
        lua_gc(L, LUA_GCCOLLECT);
        assert(state->live <= before);
    }
}

static int oversized_string(lua_State *L) {
    lua_pushlstring(L,"", (size_t)LUA_MAXINTEGER);
    return 1;
}

static int concatenate(lua_State *L) {
    lua_concat(L,lua_gettop(L));
    return 1;
}

static void concat_quota(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    static const char data[]="0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    const char *original=lua_pushexternalstring(L,data,sizeof(data)-1,NULL,NULL);
    const void *identity=lua_topointer(L,1);
    lua_pushliteral(L,"");
    state->reject=1;
    lua_concat(L,2);
    assert(lua_tostring(L,1)==original && lua_topointer(L,1)==identity);
    lua_pushliteral(L,"");
    lua_insert(L,1);
    lua_concat(L,2);
    assert(lua_tostring(L,1)==original && lua_topointer(L,1)==identity);
    state->reject=0;
    for (int empty=0; empty<=1; ++empty) {
        for (int retry=0; retry<=1; ++retry) {
            lua_pushcfunction(L,concatenate);
            lua_pushvalue(L,1);
            if (empty) lua_pushexternalstring(L,"",0,NULL,NULL);
            else {
                lua_pushlstring(L,"a\0b",3);
                lua_pushvalue(L,1);
            }
            state->reject_tag=retry ? 0 : LUA_TSTRING;
            int status=lua_pcall(L,empty ? 2 : 3,1,0);
            state->reject_tag=0;
            if (!retry) assert(status==LUA_ERRMEM);
            else {
                assert(status==LUA_OK);
                state->reject=1;
                size_t len;
                const char *result=lua_tolstring(L,2,&len);
                assert(result && result!=original);
                size_t size=sizeof(data)-1;
                assert(len==(empty ? size : 2*size+3));
                assert(!memcmp(data,result,size));
                if (!empty) {
                    assert(!memcmp(result+size,"a\0b",3));
                    assert(!memcmp(result+size+3,data,size));
                }
                state->reject=0;
            }
            lua_pop(L,1);
            assert(lua_topointer(L,1)==identity);
        }
    }
    lua_pop(L,1);
}

static const char trace_note[]="a long diagnostic to force allocation of a fresh traceback";

static int traced_location(lua_State *L) {
    if (lua_isthread(L,1)) luaL_traceback(L,lua_tothread(L,1),trace_note,0);
    else if (lua_gettop(L)) luaL_traceback(L,L,trace_note,0);
    else luaL_where(L,1);
    return 1;
}

static int buffered_trace(lua_State *L) {
    char note[2*LUAL_BUFFERSIZE+1];
    memset(note,'q',sizeof(note)-1);
    note[sizeof(note)-1]=0;
    lua_State *from=lua_isthread(L,1) ? lua_tothread(L,1) : lua_touserdata(L,1);
    luaL_traceback(L,from ? from : L,lua_toboolean(L,2) ? note : "here",0);
    return 1;
}

static void independent_trace_quota(void) {
    Ledger source={0}, target={0};
    lua_State *from=lua_newstate(tracked_alloc,&source,1);
    lua_State *L=lua_newstate(tracked_alloc,&target,1);
    assert(L && from);
    lua_pushinteger(from,77);
    size_t before=source.string_calls;
    for (int large=0;large<=1;large++) {
        for (int pass=0;pass<3;pass++) {
            lua_pushcfunction(L,buffered_trace);
            lua_pushlightuserdata(L,from);
            lua_pushboolean(L,large);
            target.reject_tag=pass==1 ? LUA_TSTRING : pass==2 && large ? LUA_TUSERDATA : 0;
            int status=lua_pcall(L,2,1,0);
            int denied=target.reject_tag;
            target.reject_tag=0;
            assert(lua_gettop(from)==1 && lua_tointeger(from,1)==77);
            assert(source.string_calls==before);
            if (denied) assert(status==LUA_ERRMEM);
            else {
                assert(status==LUA_OK);
                assert(lua_rawlen(L,1)==(large ? 2*LUAL_BUFFERSIZE : 4)+17);
            }
            lua_pop(L,1);
            lua_gc(L,LUA_GCCOLLECT);
        }
    }
    lua_close(L);
    lua_close(from);
    assert(!source.live && !target.live);
}

static void diagnostic_quota(lua_State *L, Ledger *state) {
    independent_trace_quota();
    assert(!lua_gettop(L));
    lua_State *co=lua_newthread(L);
    lua_pushinteger(co,433);
    for (int thread=0;thread<=1;thread++) {
        for (int pass=0;pass<2;pass++) {
            lua_pushcfunction(L,buffered_trace);
            if (thread) lua_pushvalue(L,1); else lua_pushnil(L);
            lua_pushboolean(L,1);
            state->reject_tag=pass ? 0 : LUA_TUSERDATA;
            int status=lua_pcall(L,2,1,0);
            state->reject_tag=0;
            assert(lua_gettop(co)==1 && lua_tointeger(co,1)==433);
            if (!pass) assert(status==LUA_ERRMEM);
            else assert(status==LUA_OK && lua_rawlen(L,-1)>2*LUAL_BUFFERSIZE);
            lua_pop(L,1);
        }
    }
    for (int mode=0; mode<3; ++mode) {
        for (int retry=0; retry<=1; ++retry) {
            if (!mode) {
                const char code[]="local fn=...; local where=fn(); return where";
                assert(!luaL_loadbuffer(L,code,sizeof(code)-1,
                    "@long-source-location-with-a-distinct-name.lua"));
            }
            lua_pushcfunction(L,traced_location);
            if (mode==1) lua_pushnil(L);
            if (mode==2) lua_pushvalue(L,1);
            state->reject_tag=retry ? 0 : LUA_TSTRING;
            int status=lua_pcall(L,1,1,0);
            state->reject_tag=0;
            assert(lua_gettop(co)==1 && lua_tointeger(co,1)==433);
            if (!retry) assert(status==LUA_ERRMEM);
            else {
                assert(status==LUA_OK);
                state->reject=1;
                const char *text=lua_tostring(L,-1);
                assert(text);
                if (!mode) assert(!strcmp(text,"long-source-location-with-a-distinct-name.lua:1: "));
                else assert(!strncmp(text,trace_note,sizeof(trace_note)-1));
                state->reject=0;
            }
            lua_pop(L,1);
        }
    }
    lua_pop(L,1);
}

static void string_quota(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    char data[41];
    memset(data,'q',sizeof(data));
    for (size_t n=40; n<=41; ++n) {
        size_t calls=state->string_calls;
        state->fail_string_once=1;
        const char *copy=lua_pushlstring(L,data,n);
        assert(state->string_calls==calls+2);
        if (sizeof(void *)==8) assert(state->string_bytes==(n==40 ? 24 : 32)+n+1);
        assert(copy && !memcmp(data,copy,n) && !copy[n]);
        assert(lua_tostring(L,-1)==copy);
        lua_pop(L,1);
    }
    static const char text[]="outside";
    state->fail_string_once=1;
    assert(lua_pushexternalstring(L,text,sizeof(text)-1,NULL,NULL)==text);
    if (sizeof(void *)==8) assert(state->string_bytes==32);
    Ledger storage={0};
    char *owned=tracked_alloc(&storage,NULL,0,sizeof(text));
    assert(owned);
    memcpy(owned,text,sizeof(text));
    state->fail_string_once=1;
    assert(lua_pushexternalstring(L,owned,sizeof(text)-1,tracked_alloc,&storage)==owned);
    if (sizeof(void *)==8) assert(state->string_bytes==48);
    assert(lua_tostring(L,1)==text && lua_tostring(L,2)==owned);
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!storage.live);
    lua_pushcfunction(L,oversized_string);
    assert(lua_pcall(L,0,1,0)==LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L,-1),"memory allocation error: block too big"));
    lua_pop(L,1);
}

static int missing_field(lua_State *L) {
    void *ud=NULL;
    lua_getallocf(L,&ud);
    ((Ledger *)ud)->reject=1;
    lua_getfield(L,1,"a new field name that must allocate a long string for lookup");
    return 1;
}

static void cached_api_strings(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    char name[65];
    memset(name,'x',sizeof(name)-1);
    name[sizeof(name)-1]=0;
    const char *x=lua_pushstring(L,name);
    name[0]='y';
    const char *y=lua_pushstring(L,name);
    assert(y!=x);
    name[0]='x';
    state->reject=1;
    assert(lua_pushstring(L,name)==x);
    state->reject=0;
    name[0]='z';
    assert(lua_pushstring(L,name)!=x);
    name[0]='x';
    const char *fresh=lua_pushstring(L,name);
    assert(fresh!=x && !strcmp(fresh,x));
    assert(lua_pushlstring(L,name,sizeof(name)-1)!=fresh);
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
    size_t calls=state->string_calls;
    lua_pushstring(L,name);
    assert(state->string_calls==calls+1);
    lua_pop(L,1);

    lua_pushcfunction(L,missing_field);
    lua_newtable(L);
    int status=lua_pcall(L,1,1,0);
    state->reject=0;
    assert(status==LUA_ERRMEM);
    lua_pop(L,1);
}

static int ordinary_strings(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    Ledger *state = ud;
    const char *short_string = lua_pushliteral(L, "shared bytes");
    char text[2048];
    memset(text, 'x', sizeof(text));
    text[5] = 0;
    const char *first = lua_pushlstring(L, text, sizeof(text));
    const char *second = lua_pushlstring(L, text, sizeof(text));
    assert(first != second && lua_rawequal(L, 2, 3));
    lua_gc(L, LUA_GCCOLLECT);
    size_t held = state->strings;
    assert(held >= 3);
    lua_pop(L, 1);
    lua_gc(L, LUA_GCCOLLECT);
    assert(state->strings + 1 == held);
    size_t len = 0;
    state->reject = 1;
    assert(lua_tolstring(L, 2, &len) == first && len == sizeof(text));
    assert(!memcmp(first, text, len) && first[len] == 0);
    assert(lua_pushliteral(L, "shared bytes") == short_string);
    state->reject = 0;
    lua_remove(L, 1);
    lua_gc(L, LUA_GCCOLLECT);
    assert(lua_tostring(L, 2) == short_string);
    lua_remove(L, 1);
    lua_gc(L, LUA_GCCOLLECT);
    assert(state->strings + 2 == held);
    return 0;
}

static int fail_buffer(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    Ledger *ledger=ud;
    int mode=(int)lua_tointeger(L,1);
    luaL_Buffer buffer;
    size_t n=2*LUAL_BUFFERSIZE;
    char *text=luaL_buffinitsize(L,&buffer,n);
    memset(text,'s',n);
    luaL_addsize(&buffer,n);
    assert(ledger->buffers==1);
    if (mode==0) return luaL_error(L,"abandoned");
    if (mode==1) {
        ledger->fail_growth_once=1;
        luaL_prepbuffsize(&buffer,n);
        abort();
    }
    if (mode==2) ledger->reject_tag=LUA_TSTRING;
    luaL_pushresult(&buffer);
    assert(lua_tostring(L,-1)==text);
    return 1;
}

static void buffer_quota(lua_State *L, Ledger *ledger) {
    assert(!lua_gettop(L) && !ledger->buffers);
    for (int mode=0; mode<4; ++mode) {
        lua_pushcfunction(L,fail_buffer);
        lua_pushinteger(L,mode);
        int status=lua_pcall(L,1,1,0);
        ledger->reject_tag=0;
        assert(status==(mode==0 ? LUA_ERRRUN : mode==3 ? LUA_OK : LUA_ERRMEM));
        assert(ledger->buffers==(mode==3 ? 1u : 0u));
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!ledger->buffers);
    }
}

static int format_quota(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    Ledger *ledger=ud;
    const char *existing=lua_pushliteral(L,"score 314159 / -271828 / 2.75");
    ledger->reject=1;
    const char *again=aux_format(L,"score %d / %I / %f",314159,(lua_Integer)-271828,2.75);
    ledger->reject=0;
    assert(again==existing && lua_gettop(L)==2);
    lua_pop(L,2);

    enum { INLINE=LUA_IDSIZE+LUA_N2SBUFFSZ+95 };
    char text[INLINE+2];
    memset(text,'x',sizeof(text)-1);
    text[sizeof(text)-1]=0;
    ledger->denied=0;
    ledger->deny_part=2*INLINE+1;
    assert(!aux_format(L,"%s",text));
    ledger->deny_part=0;
    assert(!lua_gettop(L) && ledger->denied==2*INLINE+1);
    /* Refuse the final string after two successful buffer allocations.
     * The protected formatter must release its resized workspace. */
    lua_gc(L,LUA_GCCOLLECT);
    size_t before=ledger->live;
    ledger->reject_tag=LUA_TSTRING;
    assert(!aux_format(L,"%s%s",text,text));
    ledger->reject_tag=0;
    assert(!lua_gettop(L) && ledger->live<=before);
    assert(aux_format(L,"%s%s",text,text));
    assert(lua_rawlen(L,-1)==2*(INLINE+1));
    return 0;
}

static int conversion_without_allocator(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    Ledger *ledger = ud;
    lua_pushnumber(L, 1.25);
    char text[LUA_N2SBUFFSZ];
    ledger->reject = 1;
    unsigned n = lua_numbertocstring(L, -1, text);
    ledger->reject = 0;
    assert(n == sizeof("1.25") && !strcmp(text, "1.25"));
    assert(lua_type(L, -1) == LUA_TNUMBER);

    lua_settop(L, 0);
    lua_pushinteger(L, 77);
    char large[2 * LUAL_BUFFERSIZE];
    memset(large, 'x', sizeof(large) - 1);
    large[sizeof(large) - 1] = 0;
    ledger->reject = 1;
    const char *message = aux_format(L, "%s", large);
    ledger->reject = 0;
    assert(!message && lua_gettop(L) == 1 && lua_tointeger(L, 1) == 77);
    assert(!strcmp(aux_format(L, "v=%d", 42), "v=42"));
    lua_pop(L, 1);

    /* Permit the initial growth, then deny the larger combined buffer. */
    luaL_Buffer outer;
    char *bytes = luaL_buffinitsize(L, &outer, sizeof(large));
    bytes[0] = 'x';
    int base = lua_gettop(L);
    size_t before = ledger->live;
    ledger->limit = 3 * LUAL_BUFFERSIZE;
    message = aux_format(L, "%s%s", large, large);
    ledger->limit = 0;
    assert(!message && lua_gettop(L) == base && ledger->live <= before);
    luaL_pushresultsize(&outer, 1);
    assert(!strcmp(lua_tostring(L, -1), "x"));
    return 0;
}

static int throwing_format(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    char large[2 * LUAL_BUFFERSIZE];
    memset(large, 'x', sizeof(large) - 1);
    large[sizeof(large) - 1] = 0;
    ((Ledger *)ud)->reject = 1;
    lua_pushfstring(L, "%s", large);
    return 1;
}

static int same_error_text(lua_State *L) {
    static const char msg[] = "not enough memory";
    if (lua_toboolean(L, 1)) lua_pushexternalstring(L, msg, sizeof(msg)-1, NULL, NULL);
    else lua_pushstring(L, msg);
    return lua_error(L);
}

static int denied_in_thread(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    lua_pushinteger(L,123);
    ((Ledger *)ud)->reject=1;
    lua_newuserdatauv(L,12,0);
    return 1;
}

static int return_number(lua_State *L) {
    lua_pushinteger(L,99);
    return 1;
}

static int resume_edited(lua_State *L, int status, lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==19);
    lua_gc(L,LUA_GCCOLLECT);
    assert(lua_gettop(L)==2 && lua_tointeger(L,1)==333);
    assert(lua_tointeger(L,2)==456);
    return 2;
}

static int yield_with_slots(lua_State *L) {
    lua_pushinteger(L,23);
    return lua_yieldk(L,1,19,resume_edited);
}

static void edit_suspended(lua_State *L) {
    lua_State *t=lua_newthread(L);
    int *hidden=lua_newuserdatauv(t,sizeof(*hidden),0);
    *hidden=222;
    lua_pushcfunction(t,yield_with_slots);
    lua_pushinteger(t,77);
    Ledger strings={0};
    char *temporary=tracked_alloc(&strings,NULL,0,2);
    assert(temporary);
    memcpy(temporary,"x",2);
    lua_pushexternalstring(t,temporary,1,tracked_alloc,&strings);
    int n;
    assert(lua_resume(t,L,2,&n)==LUA_YIELD && n==1);
    assert(lua_gettop(t)==3 && lua_tointeger(t,1)==77 && lua_tointeger(t,3)==23);
    assert(lua_tostring(t,2)==temporary);
    lua_pop(t,2);
    lua_gc(L,LUA_GCCOLLECT);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!strings.live);
    lua_pushinteger(t,111);
    lua_replace(t,1);
    lua_Debug ar;
    assert(lua_getstack(t,0,&ar));
    assert(lua_getlocal(t,&ar,1) && lua_tointeger(t,-1)==111);
    lua_pop(t,1);
    lua_pushinteger(t,333);
    assert(lua_setlocal(t,&ar,1) && lua_tointeger(t,1)==333);
    lua_gc(L,LUA_GCCOLLECT);
    lua_pushinteger(t,456);
    assert(lua_resume(t,L,1,&n)==LUA_OK && n==3);
    assert(lua_gettop(t)==3 && lua_touserdata(t,1)==hidden && *hidden==222);
    assert(lua_tointeger(t,2)==333 && lua_tointeger(t,3)==456);
    lua_pop(L,1);
}

static int self_close_order, self_close_fail, self_close_mode;

static int self_close_method(lua_State *L) {
    int marker=(int)lua_tointeger(L,lua_upvalueindex(1));
    self_close_order=self_close_order*10+marker;
    assert(lua_istable(L,1) && !lua_isyieldable(L));
    if (marker!=1 && self_close_fail) {
        assert(lua_gettop(L)==2 && !strcmp(lua_tostring(L,2),"close-failed"));
    } else {
        assert(lua_gettop(L)==1);
    }
    lua_gc(L,LUA_GCCOLLECT);
    if (marker==1 && self_close_fail) {
        lua_pushliteral(L,"close-failed");
        return lua_error(L);
    }
    return 0;
}

static void self_close_table(lua_State *L, int marker) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushinteger(L,marker);
    lua_pushcclosure(L,self_close_method,1);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
}

static int self_close_inner(lua_State *L) {
    self_close_table(L,1);
    lua_toclose(L,-1);
    lua_closethread(L,L);
    abort();
}

static int self_close_unreachable(lua_State *L, int status, lua_KContext ctx) {
    (void)L; (void)status; (void)ctx;
    abort();
}

static int self_close_outer(lua_State *L) {
    self_close_table(L,2);
    lua_toclose(L,-1);
    if (self_close_mode) {
        assert(luaL_loadstring(L,"local t,f=...; local m <close> = t; f()")==LUA_OK);
        self_close_table(L,3);
    }
    lua_pushcfunction(L,self_close_inner);
    lua_pcallk(L,self_close_mode ? 2 : 0,0,0,0,
               self_close_mode==2 ? self_close_unreachable : NULL);
    abort();
}

static void nested_self_close(lua_State *L, int main_thread) {
    for (self_close_fail=0; self_close_fail<2; ++self_close_fail) {
        lua_State *t=main_thread ? L : lua_newthread(L);
        lua_pushinteger(t,42);  /* A reset also clears the caller prefix. */
        lua_pushcfunction(t,self_close_outer);
        self_close_order=0;
        int n=-1;
        int status=lua_resume(t,main_thread ? NULL : L,0,&n);
        assert(self_close_order==(self_close_mode ? 132 : 12) && lua_status(t)==status);
        assert(lua_gettop(t)==n);
        if (self_close_fail) {
            assert(status==LUA_ERRRUN && n==2 && lua_rawequal(t,1,2));
            assert(!strcmp(lua_tostring(t,1),"close-failed"));
        } else {
            assert(status==LUA_OK && n==0);
        }
        if (main_thread) {
            assert(lua_closethread(t,NULL)==status && lua_status(t)==LUA_OK);
            lua_settop(t,0);
        } else {
            lua_pop(L,1);
        }
    }
}

static int replaced_slot, pause_slot;

static int edited_close(lua_State *L) {
    replaced_slot=replaced_slot*10+(int)lua_tointeger(L,lua_upvalueindex(1));
    return 0;
}

static void editable_slot(lua_State *L, int marker) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushinteger(L,marker);
    lua_pushcclosure(L,edited_close,1);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
}

static int expose_close_slot(lua_State *L) {
    editable_slot(L,1);
    lua_toclose(L,-1);
    if (pause_slot) return lua_yield(L,0);
    lua_pushliteral(L,"failed");
    return lua_error(L);
}

static void edit_close_slot(lua_State *L) {
    for (pause_slot=0; pause_slot<3; ++pause_slot) {
        lua_State *t=lua_newthread(L);
        lua_pushcfunction(t,expose_close_slot);
        int n;
        assert(lua_resume(t,L,0,&n)==(pause_slot ? LUA_YIELD : LUA_ERRRUN));
        lua_Debug ar;
        assert(lua_getstack(t,0,&ar));
        editable_slot(t,2);
        assert(lua_setlocal(t,&ar,1));
        replaced_slot=0;
        lua_gc(L,LUA_GCCOLLECT);
        assert(replaced_slot==0);
        int status=pause_slot==2 ? lua_resume(t,L,0,&n) : lua_closethread(t,L);
        assert(status==(pause_slot ? LUA_OK : LUA_ERRRUN));
        assert(replaced_slot==2);
        lua_pop(L,1);
    }
}

static void exposed_close_markers(lua_State *L) {
    pause_slot=1;
    for (int mode=0; mode<3; ++mode) {
        lua_State *t=lua_newthread(L);
        lua_pushcfunction(t,expose_close_slot);
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_YIELD && n==0);
        replaced_slot=0;
        if (mode==0) lua_settop(t,0);
        else if (mode==1) {
            editable_slot(t,2);
            lua_toclose(t,2);
        } else {
            lua_closeslot(t,1);
            assert(lua_isnil(t,1));
        }
        lua_gc(L,LUA_GCCOLLECT);
        assert(replaced_slot==(mode==1 ? 0 : 1));
        assert(lua_closethread(t,L)==LUA_OK);
        assert(replaced_slot==(mode==1 ? 21 : 1));
        lua_pop(L,1);
    }
}

static void failed_register_frames(lua_State *L) {
    static const struct {
        const char *source, *operand;
        int count;
    } cases[]={
        {"local x=9; return x//0",NULL,4},
        {"local x=9; local y=0; return x%y",NULL,5},
        {"local x=9; local y=nil; return y+1"," (local 'y')",6},
        {"local x=9; local y=nil; return y.bad"," (local 'y')",6},
        {"local x=9; local y=nil; return y()"," (local 'y')",6},
        {"local x=9; local y=nil; return x .. y"," (local 'y')",7},
    };
    for (size_t i=0; i<sizeof cases/sizeof cases[0]; ++i) {
        lua_State *t=lua_newthread(L);
        assert(luaL_loadstring(t,cases[i].source)==LUA_OK);
        int n=-1;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==cases[i].count);
        assert(lua_gettop(t)==n && lua_tointeger(t,1)==9);
        lua_gc(L,LUA_GCCOLLECT);
        assert(lua_rawequal(t,-1,-2) && lua_topointer(t,-1)==lua_topointer(t,-2));
        if (cases[i].operand) {
            assert(!strcmp(lua_tostring(t,-3),cases[i].operand));
            assert(strstr(lua_tostring(t,-1),cases[i].operand));
        }
        lua_Debug ar;
        assert(lua_getstack(t,0,&ar));
        const char *name=lua_getlocal(t,&ar,1);
        assert(name && !strcmp(name,"x") && lua_tointeger(t,-1)==9);
        lua_pop(t,1);
        name=lua_getlocal(t,&ar,n);
        assert(name && !strcmp(name,"(temporary)") && lua_rawequal(t,-1,n));
        lua_pop(t,1);
        lua_pushinteger(t,44);
        assert(lua_setlocal(t,&ar,1) && lua_tointeger(t,1)==44);
        lua_pushinteger(t,55);
        lua_replace(t,1);
        assert(lua_getlocal(t,&ar,1) && lua_tointeger(t,-1)==55);
        lua_pop(t,1);
        assert(lua_closethread(t,L)==LUA_ERRRUN && lua_gettop(t)==1);
        lua_pop(L,1);
    }
}

static void captured_error_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    lua_State *t=lua_newthread(L);
    assert(luaL_loadstring(t,"local x=9; function readx() return x end; "
        "function writex(v) x=v end; local y=nil; return y+1")==LUA_OK);
    int n;
    assert(lua_resume(t,L,0,&n)==LUA_ERRRUN);
    lua_pushinteger(t,44);
    lua_replace(t,1);
    lua_getglobal(L,"readx");
    lua_call(L,0,1);
    assert(lua_tointeger(L,-1)==44);
    lua_pop(L,1);
    lua_getglobal(L,"writex");
    lua_pushinteger(L,55);
    lua_call(L,1,0);
    lua_gc(L,LUA_GCCOLLECT);
    assert(lua_tointeger(t,1)==55);
    lua_Debug ar;
    assert(lua_getstack(t,0,&ar));
    assert(lua_getlocal(t,&ar,1) && lua_tointeger(t,-1)==55);
    lua_pop(t,1);
    /* A write through a captured cell on t must survive the same request. */
    lua_getglobal(t,"writex");
    lua_pushinteger(t,66);
    assert(lua_pcall(t,1,0,0)==LUA_OK && lua_tointeger(t,1)==66);
    lua_getglobal(t,"readx");
    lua_pushinteger(t,77);
    assert(lua_setupvalue(t,-2,1) && lua_tointeger(t,1)==77);
    lua_pop(t,1);
    lua_gc(L,LUA_GCCOLLECT);
    lua_getglobal(L,"readx");
    lua_call(L,0,1);
    assert(lua_tointeger(L,-1)==77);
    lua_close(L);
}

static int failing_operation;

static int fail_with_operands(lua_State *L) {
    lua_pushinteger(L,42);
    lua_pushnil(L);
    switch (failing_operation) {
    case 0: lua_arith(L,LUA_OPADD); break;
    case 1: lua_arith(L,LUA_OPUNM); break;
    case 2: lua_concat(L,2); break;
    case 3: lua_gettable(L,-2); break;
    case 4: lua_pushinteger(L,3); lua_settable(L,-3); break;
    case 5: lua_getfield(L,1,"test"); break;
    case 6: lua_setfield(L,1,"test"); break;
    case 7: lua_geti(L,1,3); break;
    case 8: lua_seti(L,1,3); break;
    case 9:
        lua_newtable(L);
        lua_pushnil(L);
        lua_pushinteger(L,5);
        lua_rawset(L,3);
        break;
    case 10:
        lua_newtable(L);
        lua_pushliteral(L,"missing");
        lua_next(L,3);
        break;
    }
    abort();
}

static void preserved_operands(lua_State *L) {
    static const int counts[]={4,5,4,4,5,5,5,4,4,7,6};
    for (size_t i=0; i<sizeof counts/sizeof counts[0]; ++i) {
        failing_operation=(int)i;
        lua_State *t=lua_newthread(L);
        lua_pushcfunction(t,fail_with_operands);
        int n=-1;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN);
        assert(n==counts[i] && lua_gettop(t)==n);
        assert(lua_tointeger(t,1)==42 && lua_isnil(t,2));
        assert(lua_isstring(t,-1) && lua_rawequal(t,-1,-2));
        if (i==1) assert(lua_isnil(t,3));
        if (i==4) assert(lua_tointeger(t,3)==3);
        if (i==5 || i==6) assert(!strcmp(lua_tostring(t,3),"test"));
        if (i==9) assert(lua_istable(t,3) && lua_isnil(t,4) && lua_tointeger(t,5)==5);
        if (i==10) assert(lua_istable(t,3) && !strcmp(lua_tostring(t,4),"missing"));
        lua_pop(L,1);
    }
    lua_newtable(L);
    lua_pushinteger(L,77);
    lua_seti(L,-2,LUA_MININTEGER);
    assert(lua_geti(L,-1,LUA_MININTEGER)==LUA_TNUMBER && lua_tointeger(L,-1)==77);
    lua_rawseti(L,-2,LUA_MAXINTEGER);
    assert(lua_rawgeti(L,-1,LUA_MAXINTEGER)==LUA_TNUMBER && lua_tointeger(L,-1)==77);
    lua_pop(L,2);
}

static int fail_collectible(lua_State *L) {
    lua_getglobal(L,"weak");
    lua_newtable(L);
    lua_pushvalue(L,-1);
    lua_rawseti(L,-3,1);
    return lua_error(L);
}

static lua_State *move_parent, *move_sibling;

static int exchange_stacks(lua_State *t) {
    assert(lua_gettop(t)==2 && lua_tointeger(t,1)==30);
    /* t is running while the parent is parked inside lua_resume. */
    lua_xmove(t,move_parent,1);
    assert(lua_gettop(t)==1 && lua_tointeger(move_parent,-1)==40);
    lua_xmove(move_parent,move_sibling,2);
    assert(lua_tointeger(move_sibling,1)==20 && lua_tointeger(move_sibling,2)==40);
    lua_pushinteger(move_sibling,50);
    lua_xmove(move_sibling,t,2);
    assert(lua_gettop(t)==3 && lua_tointeger(t,2)==40 && lua_tointeger(t,3)==50);
    lua_xmove(move_sibling,move_parent,1);
    return 3;
}

static void parked_stack_moves(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    move_parent=L;
    lua_State *t=lua_newthread(L);
    move_sibling=lua_newthread(L);
    lua_pushinteger(L,10);
    lua_pushinteger(L,20);
    lua_pushcfunction(t,exchange_stacks);
    lua_pushinteger(t,30);
    lua_pushinteger(t,40);
    lua_xmove(t,L,0);
    lua_xmove(L,L,2);
    assert(lua_gettop(L)==4 && lua_gettop(t)==3);
    int n;
    assert(lua_resume(t,L,2,&n)==LUA_OK && n==3);
    assert(lua_gettop(L)==4 && lua_gettop(move_sibling)==0);
    assert(lua_tointeger(L,3)==10 && lua_tointeger(L,4)==20);
    assert(lua_tointeger(t,1)==30 && lua_tointeger(t,2)==40 && lua_tointeger(t,3)==50);
    lua_close(L);
    move_parent=move_sibling=NULL;
}

static void move_failed_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    lua_State *a=lua_newthread(L), *b=lua_newthread(L);
    assert(luaL_loadstring(a,"local x=11; function readx() return x end; "
        "local t=nil; return t.bad")==LUA_OK);
    assert(luaL_loadstring(b,"local y=12; function ready() return y end; "
        "local t=nil; return t.bad")==LUA_OK);
    int n;
    assert(lua_resume(a,L,0,&n)==LUA_ERRRUN);
    assert(lua_resume(b,L,0,&n)==LUA_ERRRUN);
    lua_settop(a,1);
    lua_settop(b,0);
    lua_xmove(a,b,1);
    assert(lua_gettop(a)==0 && lua_tointeger(b,1)==11);
    lua_pushinteger(L,22);
    lua_xmove(L,a,1);
    lua_gc(L,LUA_GCCOLLECT);
    lua_getglobal(L,"readx");
    lua_call(L,0,1);
    lua_getglobal(L,"ready");
    lua_call(L,0,1);
    assert(lua_tointeger(L,-2)==22 && lua_tointeger(L,-1)==11);
    lua_close(L);
}

/* Moving every exposed slot makes the failed function the fallback
 * error. Moving them back restores the two original top values. */
static void move_back_errors(void) {
    for (int back=0; back<2; ++back) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_State *a=lua_newthread(L), *b=lua_newthread(L);
        assert(luaL_loadstring(a,"local x,y={},{}; function pair() return x,y end; "
            "local t=nil; return t.bad")==LUA_OK);
        assert(luaL_loadstring(b,"local z={}; function single() return z end; "
            "local t=nil; return t.bad")==LUA_OK);
        const void *body=lua_topointer(a,1);
        int n;
        assert(lua_resume(a,L,0,&n)==LUA_ERRRUN && n>=2);
        assert(lua_resume(b,L,0,&n)==LUA_ERRRUN && n>=1);
        lua_settop(a,2);
        lua_settop(b,1);
        const void *x=lua_topointer(a,1), *y=lua_topointer(a,2), *z=lua_topointer(b,1);
        assert(body && x && y && z && x!=y && x!=z && y!=z);
        assert(lua_checkstack(b,2));
        lua_xmove(a,b,2);
        lua_gc(L,LUA_GCCOLLECT);
        assert(lua_gettop(a)==0 && lua_gettop(b)==3);
        assert(lua_topointer(b,1)==z && lua_topointer(b,2)==x && lua_topointer(b,3)==y);
        if (back) {
            assert(lua_checkstack(a,2));
            lua_xmove(b,a,2);
            lua_gc(L,LUA_GCCOLLECT);
            assert(lua_gettop(a)==2 && lua_gettop(b)==1);
            assert(lua_topointer(a,1)==x && lua_topointer(a,2)==y && lua_topointer(b,1)==z);
        }
        assert(lua_closethread(a,L)==LUA_ERRRUN && lua_topointer(a,1)==(back ? y : body));
        assert(lua_closethread(b,L)==LUA_ERRRUN && lua_topointer(b,1)==(back ? z : y));
        lua_close(L);
    }
}

/* A client can discard the exposed yield result while a protected Lua
 * error is suspended. Reset skips the active closer and its handler. */
static void reset_suspended_handler(void) {
    for (int fail=0;fail<2;++fail) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_pushboolean(L,fail);
        lua_setglobal(L,"fail");
        assert(luaL_loadstring(t,
            "calls=0; steps=0; replacement={};"
            "local function guard(i) return setmetatable({}, {__close=function(_,e) "
            "  steps=steps+1; assert(steps==i);"
            "  if i==1 then coroutine.yield(e); error('resumed') "
            "  elseif i==2 then assert(e==nil); if fail then error(replacement,0) end "
            "  else assert(e==(fail and replacement or nil)) end end}) end;"
            "xpcall(function() "
            "  local a <close> = guard(3); local b <close> = guard(2);"
            "  local c <close> = guard(1); error({},0) "
            "end,function(e) calls=calls+1; return {e} end)")==LUA_OK);
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_YIELD && n==1 && lua_istable(t,-1));
        lua_pop(t,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(lua_closethread(t,L)==(fail ? LUA_ERRRUN : LUA_OK));
        assert(lua_gettop(t)==fail);
        if (fail) {
            lua_getglobal(L,"replacement");
            assert(lua_topointer(L,-1)==lua_topointer(t,1));
            lua_pop(L,1);
        }
        assert(lua_closethread(t,L)==LUA_OK);
        assert(!luaL_dostring(L,"assert(calls==1 and steps==3)"));
        lua_close(L);
    }
}

static int moved_arguments(lua_State *t,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==1);
    assert(lua_gettop(t)==2 && lua_tointeger(t,1)==22 && lua_tointeger(t,2)==77);
    return 2;
}

static int suspend_for_move(lua_State *t) {
    lua_pushinteger(t,44);
    return lua_yieldk(t,1,1,moved_arguments);
}

static void move_yielded_suffix(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    lua_State *t=lua_newthread(L);
    lua_pushinteger(t,999);
    lua_pushcfunction(t,suspend_for_move);
    lua_pushinteger(t,22);
    int n;
    assert(lua_resume(t,L,1,&n)==LUA_YIELD && n==1);
    lua_xmove(t,L,1);
    assert(lua_gettop(t)==1 && lua_tointeger(L,-1)==44);
    lua_pushinteger(L,77);
    lua_xmove(L,t,1);
    assert(lua_resume(t,L,1,&n)==LUA_OK && n==3);
    assert(lua_tointeger(t,1)==999 && lua_tointeger(t,2)==22 && lua_tointeger(t,3)==77);
    lua_close(L);
}

static void close_exposed_register(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
    lua_State *t=lua_newthread(L);
    lua_setglobal(L,"t");
    assert(luaL_loadstring(t,"local x=1; function writex(v) x=v end; "
        "local y=nil; return y.bad")==LUA_OK);
    int n;
    assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n>1);
    lua_settop(t,1);
    assert(!luaL_dostring(L,"writex(89); local ok,e=coroutine.close(t); "
        "assert(not ok and e==89)"));
    assert(lua_status(t)==LUA_OK && lua_gettop(t)==0);
    lua_close(L);
}

static void replaced_failure(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
    assert(!luaL_dostring(L,"weak=setmetatable({},{__mode='v'})"));
    lua_State *t=lua_newthread(L);
    lua_setglobal(L,"t");
    lua_pushcfunction(t,fail_collectible);
    int n;
    assert(lua_resume(t,L,0,&n)==LUA_ERRRUN);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!luaL_dostring(L,"assert(type(weak[1])=='table')"));
    lua_settop(t,0);
    lua_pushinteger(t,42);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!luaL_dostring(L,"assert(weak[1]==nil); local ok,e=coroutine.close(t); assert(not ok and e==42)"));
    lua_close(L);
}

static void truncated_error_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_requiref(L,LUA_GNAME,luaopen_base,1);
    lua_pop(L,1);
    lua_State *t=lua_newthread(L);
    assert(luaL_loadstring(t,"local x,y={},{}; weak=setmetatable({x,y},{__mode='v'}); "
        "function readx() return x end; local t; return t.bad")==LUA_OK);
    int n;
    assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n>2);
    lua_settop(t,1);
    lua_gc(L,LUA_GCCOLLECT);
    lua_getglobal(L,"weak");
    assert(lua_rawgeti(L,-1,2)==LUA_TNIL);
    lua_pop(L,2);
    assert(lua_istable(t,1));
    /* lua_settop alone does not close the captured cell. Atomic
       traversal clears the dead slice, including the open cell. */
    lua_gc(L,LUA_GCSTOP);
    lua_settop(t,0);
    lua_getglobal(L,"readx");
    lua_call(L,0,1);
    assert(lua_istable(L,-1));
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    lua_getglobal(L,"readx");
    lua_call(L,0,1);
    assert(lua_isnil(L,-1));
    lua_close(L);
}

static int failed_meta, meta_closed;
static const char *const failing_metamethods[]={
    "__index","__newindex","__add","__len","__lt","__concat","__unm","__eq","__call"
};

static int close_meta_slot(lua_State *L) {
    assert(!strcmp(lua_tostring(L,2),"meta-failed"));
    ++meta_closed;
    return 0;
}

static int fail_metamethod(lua_State *L) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,close_meta_slot);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    lua_pushliteral(L,"meta-failed");
    return lua_error(L);
}

static int invoke_failing_meta(lua_State *L) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,fail_metamethod);
    lua_setfield(L,-2,failing_metamethods[failed_meta]);
    lua_setmetatable(L,-2);
    switch (failed_meta) {
    case 0: lua_getfield(L,1,"key"); break;
    case 1: lua_pushinteger(L,4); lua_setfield(L,1,"key"); break;
    case 2: lua_pushinteger(L,2); lua_arith(L,LUA_OPADD); break;
    case 3: lua_len(L,1); break;
    case 4: lua_pushinteger(L,2); lua_compare(L,1,2,LUA_OPLT); break;
    case 5: lua_pushinteger(L,2); lua_concat(L,2); break;
    case 6: lua_arith(L,LUA_OPUNM); break;
    case 7: lua_newtable(L); lua_compare(L,1,2,LUA_OPEQ); break;
    case 8: lua_call(L,0,0); break;
    }
    abort();
}

static void deferred_metamethods(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    for (size_t i=0; i<sizeof failing_metamethods/sizeof failing_metamethods[0]; ++i) {
        lua_State *t=lua_newthread(L);
        failed_meta=(int)i;
        meta_closed=0;
        lua_pushcfunction(t,invoke_failing_meta);
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN);
        assert(n==(i==1 ? 6 : i==8 ? 4 : 5) && lua_gettop(t)==n);
        assert(lua_istable(t,1) && lua_istable(t,-3) && lua_rawequal(t,-1,-2));
        lua_gc(L,LUA_GCCOLLECT);
        assert(!meta_closed);
        lua_Debug frame;
        assert(lua_getstack(t,0,&frame) && lua_getinfo(t,"f",&frame));
        assert(lua_tocfunction(t,-1)==fail_metamethod);
        lua_pop(t,1);
        assert(lua_closethread(t,L)==LUA_ERRRUN && meta_closed==1);
        lua_pop(L,1);
    }
    lua_close(L);
}

static int base_close_order, base_close_fail, base_close_mode;

static int base_close_method(lua_State *L) {
    int marker=(int)lua_tointeger(L,lua_upvalueindex(1));
    base_close_order=base_close_order*10+marker;
    if (base_close_fail && marker==1)
        assert(lua_gettop(L)==2 && !strcmp(lua_tostring(L,2),"base-failed"));
    else if (base_close_mode==3)
        assert(lua_gettop(L)==2 && !strcmp(lua_tostring(L,2),"body-failed"));
    else
        assert(lua_gettop(L)==1);
    lua_gc(L,LUA_GCCOLLECT);
    if (base_close_fail && marker==2) {
        lua_pushliteral(L,"base-failed");
        return lua_error(L);
    }
    return 0;
}

static int base_close_entry(lua_State *L) {
    if (base_close_mode==2) return lua_yield(L,0);
    if (base_close_mode==3) {
        lua_pushliteral(L,"body-failed");
        return lua_error(L);
    }
    lua_closethread(L,L);
    abort();
}

static void close_base_slots(void) {
    for (base_close_mode=0; base_close_mode<5; ++base_close_mode) {
        for (base_close_fail=0; base_close_fail<2; ++base_close_fail) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_State *t=base_close_mode==0 ? L : lua_newthread(L);
            for (int marker=1; marker<=2; ++marker) {
                lua_newtable(t);
                lua_newtable(t);
                lua_pushinteger(t,marker);
                lua_pushcclosure(t,base_close_method,1);
                lua_setfield(t,-2,"__close");
                lua_setmetatable(t,-2);
                lua_toclose(t,-1);
            }
            int status=LUA_OK, n=-1;
            base_close_order=0;
            if (base_close_mode>=2) {
                lua_pushcfunction(t,base_close_entry);
                status=lua_resume(t,L,0,&n);
                if (base_close_mode==2) assert(status==LUA_YIELD);
                if (base_close_mode==3) assert(status==LUA_ERRRUN);
            }
            if (base_close_mode!=4) {
                assert(!base_close_order);
                lua_gc(L,LUA_GCCOLLECT);
                status=lua_closethread(t,t==L ? NULL : L);
                assert(lua_status(t)==LUA_OK);
            }
            assert(base_close_order==21);
            assert(status==(base_close_fail || base_close_mode==3 ? LUA_ERRRUN : LUA_OK));
            if (status!=LUA_OK) {
                assert(!strcmp(lua_tostring(t,-1),base_close_fail ? "base-failed" : "body-failed"));
            }
            lua_close(L);
            assert(base_close_order==21);
        }
    }
}

static int shutdown_closed, shutdown_mode;

static int shutdown_method(lua_State *L) {
    assert(lua_gettop(L)==1 && lua_istable(L,1));
    ++shutdown_closed;
    return 0;
}

static int shutdown_nested(lua_State *L) {
    assert(!lua_isyieldable(L));
    return 0;
}

static int shutdown_entry(lua_State *L) {
    assert(lua_isyieldable(L));
    lua_pushcfunction(L,shutdown_nested);
    lua_call(L,0,0);
    assert(lua_isyieldable(L));
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,shutdown_method);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    if (shutdown_mode&1) return lua_yield(L,0);
    lua_pushliteral(L,"failed");
    return lua_error(L);
}

static void shutdown_main_stack(void) {
    for (shutdown_mode=0; shutdown_mode<4; ++shutdown_mode) {
        lua_State *L=luaL_newstate();
        assert(L && !lua_isyieldable(L));
        lua_State *t=shutdown_mode<2 ? L : lua_newthread(L);
        lua_pushcfunction(t,shutdown_entry);
        shutdown_closed=0;
        int n=-1, status=lua_resume(t,t==L ? NULL : L,0,&n);
        assert(status==((shutdown_mode&1) ? LUA_YIELD : LUA_ERRRUN));
        assert(n==((shutdown_mode&1) ? 0 : 3) && !shutdown_closed);
        assert(lua_isyieldable(t));
        lua_close(L);
        assert(shutdown_closed==(shutdown_mode<2));
    }
    lua_State *L=luaL_newstate();
    assert(L && !lua_isyieldable(L));
    assert(lua_closethread(L,NULL)==LUA_OK && lua_isyieldable(L));
    lua_pushcfunction(L,shutdown_nested);
    lua_call(L,0,0);
    lua_close(L);
}

static void reentry_hook(lua_State *L,lua_Debug *ar) {
    (void)L;
    (void)ar;
}

static int reenter_caller(lua_State *L) {
    lua_State *child=lua_tothread(L,1);
    assert(child && child!=L);
    assert(!lua_isyieldable(L));
    assert(lua_isyieldable(child));
    lua_sethook(L,reentry_hook,LUA_MASKCOUNT,123);
    lua_pushinteger(L,73);
    return 1;
}

static int check_caller_yield(lua_State *L) {
    lua_State *caller=lua_tothread(L,1);
    assert(caller && lua_isyieldable(L));
    assert(lua_isyieldable(caller)==lua_toboolean(L,2));
    lua_pushcfunction(caller,reenter_caller);
    lua_pushthread(L);
    lua_xmove(L,caller,1);
    lua_call(caller,1,1);
    assert(lua_tointeger(caller,-1)==73);
    lua_pop(caller,1);
    assert(lua_gethook(caller)==reentry_hook && lua_gethookcount(caller)==123);
    assert(lua_isyieldable(L));
    assert(lua_isyieldable(caller)==lua_toboolean(L,2));
    if (lua_toboolean(L,3)) {
        lua_pushliteral(L,"child failure");
        return lua_error(L);
    }
    return 0;
}

static int nested_caller_yield(lua_State *L) {
    int n=-1, expected=lua_toboolean(L,1);
    assert(lua_isyieldable(L)==expected);
    for (int fail=1;fail>=0;--fail) {
        lua_State *t=lua_newthread(L);
        lua_pushcfunction(t,check_caller_yield);
        lua_pushthread(L);
        lua_xmove(L,t,1);
        lua_pushboolean(t,expected);
        lua_pushboolean(t,fail);
        int status=lua_resume(t,L,3,&n);
        assert(status==(fail ? LUA_ERRRUN : LUA_OK));
        assert(lua_isyieldable(L)==expected);
        assert(lua_gethook(L)==reentry_hook && lua_gethookcount(L)==123);
        lua_sethook(L,NULL,0,0);
        assert(lua_closethread(t,L)==status);
        assert(lua_isyieldable(L)==expected);
        lua_pop(L,1);
    }
    return 0;
}

static void parked_caller_yield(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    for (int step=0; step<4; ++step) {
        if (step==1) assert(lua_closethread(L,NULL)==LUA_OK);
        lua_pushcfunction(L,nested_caller_yield);
        lua_pushboolean(L,step==2);
        if (step==2) {
            int n=-1;
            assert(lua_resume(L,NULL,1,&n)==LUA_OK && n==0);
        } else lua_call(L,1,0);
        assert(lua_isyieldable(L)==(step!=0));
    }
    lua_State *t=lua_newthread(L);
    lua_pushcfunction(t,nested_caller_yield);
    lua_pushboolean(t,0);
    lua_call(t,1,0);
    assert(lua_isyieldable(t));
    lua_close(L);
}

static int suspended_callee(lua_State *L) {
    lua_pushinteger(L,10);
    return lua_yield(L,0);
}

static int suspended_continue(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==17);
    assert(lua_gettop(L)==1 && lua_tointeger(L,1)==55);
    return 1;
}

static int suspended_caller(lua_State *L) {
    int protected_call=lua_toboolean(L,1);
    lua_settop(L,0);
    lua_pushinteger(L,30);
    lua_pushcfunction(L,suspended_callee);
    lua_pushinteger(L,9);
    if (protected_call) lua_pcallk(L,1,0,0,17,suspended_continue);
    else lua_callk(L,1,0,17,suspended_continue);
    abort();
}

static void suspended_caller_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    for (int protected_call=0;protected_call<=1;++protected_call) {
        lua_State *t=lua_newthread(L);
        lua_setglobal(L,"thread");
        lua_pushcfunction(t,suspended_caller);
        lua_pushboolean(t,protected_call);
        int n=-1;
        assert(lua_resume(t,L,1,&n)==LUA_YIELD && n==0);
        lua_Debug ar;
        assert(lua_getstack(t,1,&ar));
        const char *name=lua_getlocal(t,&ar,1);
        assert(name && !strcmp(name,"(C temporary)") && lua_tointeger(t,-1)==30);
        lua_pop(t,1);
        assert(!lua_getlocal(t,&ar,2));
        lua_pushinteger(t,44);
        assert(lua_setlocal(t,&ar,1));
        assert(luaL_dostring(L,
            "local name,v=debug.getlocal(thread,1,1); assert(v==44); "
            "assert(debug.setlocal(thread,1,1,55)==name)")==LUA_OK);
        lua_gc(L,LUA_GCCOLLECT);
        assert(lua_resume(t,L,0,&n)==LUA_OK && n==1 && lua_tointeger(t,1)==55);
    }
    lua_close(L);
}

static int prepared_function(lua_State *L) {
    lua_pushinteger(L,luaL_checkinteger(L,1)+1);
    return 1;
}

static void prepared_coroutines(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    lua_State *t=lua_newthread(L);
    lua_setglobal(L,"child");
    assert(!luaL_dostring(L,
        "assert(coroutine.status(child)=='dead'); "
        "local ok,e=coroutine.resume(child); assert(not ok and e=='cannot resume dead coroutine')"));
    lua_pushinteger(t,9);
    lua_pushcfunction(t,prepared_function);
    assert(!luaL_dostring(L,
        "assert(coroutine.status(child)=='suspended'); "
        "local ok,a,b=coroutine.resume(child,12); assert(ok and a==9 and b==13); "
        "assert(coroutine.status(child)=='dead')"));
    assert(!lua_gettop(t));
    lua_pushcfunction(t,prepared_function);
    assert(!luaL_dostring(L,
        "assert(coroutine.status(child)=='suspended'); "
        "local ok,v=coroutine.resume(child,6); assert(ok and v==7)"));
    for (int mode=0; mode<3; ++mode) {
        assert(!luaL_dostring(L,"co=coroutine.create(function(x) return x+1 end); return co"));
        lua_State *co=lua_tothread(L,-1);
        assert(co && lua_gettop(co)==1 && lua_isfunction(co,1));
        lua_pop(L,1);
        if (mode==0) {
            assert(!luaL_dostring(L,"local ok,v=coroutine.resume(co,5); assert(ok and v==6)"));
        } else if (mode==1) {
            lua_settop(co,0);
        } else {
            assert(!luaL_dostring(L,"assert(coroutine.close(co))"));
        }
        assert(!lua_gettop(co));
        assert(!luaL_dostring(L,"assert(coroutine.status(co)=='dead')"));
    }
    lua_pushthread(L);
    lua_setglobal(L,"main");
    assert(!luaL_dostring(t,"assert(coroutine.status(main)=='dead')"));
    lua_pushcfunction(L,prepared_function);
    assert(!luaL_dostring(t,
        "assert(coroutine.status(main)=='suspended'); "
        "local ok,v=coroutine.resume(main,10); assert(ok and v==11)"));
    assert(!lua_gettop(L));
    lua_close(L);
}

static void noncallable_entries(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    for (int mode=0; mode<6; ++mode) {
        int guest=mode>=3, kind=mode%3;
        lua_State *t=lua_newthread(L);
        lua_setglobal(L,"child");
        lua_pushinteger(t,9);
        if (kind==0) lua_pushinteger(t,6);
        else if (kind==1) lua_pushnil(t);
        else {
            lua_newtable(t);
            lua_newtable(t);
            lua_pushinteger(t,8);
            lua_setfield(t,-2,"__call");
            lua_setmetatable(t,-2);
        }
        int top=5+(kind==2)-guest;
        if (guest) {
            assert(!luaL_dostring(L,"local ok,e=coroutine.resume(child,12); assert(not ok); return e"));
            assert(lua_status(t)==LUA_ERRRUN);
            lua_pop(L,1);
        } else {
            int n=-1;
            lua_pushinteger(t,12);
            assert(lua_resume(t,L,1,&n)==LUA_ERRRUN && n==top);
            assert(lua_rawequal(t,-1,-2));
        }
        lua_gc(L,LUA_GCCOLLECT);
        lua_Debug ar;
        assert(!lua_getstack(t,0,&ar));
        assert(lua_gettop(t)==top && lua_tointeger(t,1)==9);
        if (kind==0) assert(lua_tointeger(t,2)==6);
        if (kind==1) assert(lua_isnil(t,2));
        if (kind==2) assert(lua_tointeger(t,2)==8 && lua_istable(t,3));
        assert(lua_tointeger(t,3+(kind==2))==12);
        assert(!strcmp(lua_tostring(t,-1),kind==1 ?
            "attempt to call a nil value" : "attempt to call a number value"));
        assert(lua_closethread(t,L)==LUA_ERRRUN && lua_gettop(t)==1);
    }
    lua_close(L);
}

static void *diagnostic_alloc(void *ud,void *p,size_t old,size_t bytes) {
    Ledger *state=ud;
    if (!p && bytes && old==LUA_TSTRING && state->reject_tag==LUA_TSTRING) ++state->denied;
    return tracked_alloc(ud,p,old,bytes);
}

static int diagnostic_arithmetic(lua_State *L) {
    lua_pushboolean(L,1);
    lua_pushinteger(L,9);
    lua_arith(L,LUA_OPADD);
    abort();
}

static int diagnostic_handler(lua_State *L) {
    (void)L;
    abort();
}

static void vm_fault_quota(void) {
    for (int mode=0; mode<9; ++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        lua_State *t=lua_newthread(L);
        int handler=mode>=6;
        if (handler) lua_pushcfunction(t,diagnostic_handler);
        if (mode%3==0) lua_pushinteger(t,6);
        else if (mode%3==1) lua_pushcfunction(t,diagnostic_arithmetic);
        else assert(luaL_loadstring(t,"return 1+nil")==LUA_OK);
        int n=-1;
        state.reject_tag=LUA_TSTRING;
        int status=mode<3 ? lua_resume(t,L,0,&n) : lua_pcall(t,0,0,handler);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && state.denied==2);
        assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
        if (mode<3) {
            assert(n==(mode==0 ? 2 : 3) && n==lua_gettop(t));
            assert(lua_status(t)==LUA_ERRMEM && lua_closethread(t,L)==LUA_ERRMEM);
        } else assert(lua_gettop(t)==handler+1);
        lua_close(L);
        assert(!state.live);
    }
}

static void base_fault_quota(void) {
    static const struct { const char *code; int status,n,denied; } cases[]={
        {"error('bad')",LUA_ERRMEM,2,2},
        {"error('bad',0)",LUA_ERRRUN,2,0},
        {"assert(false)",LUA_ERRMEM,1,2},
        {"assert(false,'bad')",LUA_ERRMEM,2,2},
        {"error(nil)",LUA_ERRMEM,2,2},
        {"error(42)",LUA_ERRRUN,2,0},
        {"error('bad',20)",LUA_ERRMEM,2,2},
        {"assert(false,nil)",LUA_ERRMEM,2,2},
        {"error('not enough memory',0)",LUA_ERRMEM,2,0}
    };
    for (int protected_call=0;protected_call<2;++protected_call) {
        for (size_t i=0;i<sizeof(cases)/sizeof(cases[0]);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_requiref(L,LUA_GNAME,luaopen_base,1);
            lua_pop(L,1);
            lua_State *t=lua_newthread(L);
            assert(luaL_loadstring(t,cases[i].code)==LUA_OK);
            int n=-1;
            state.reject_tag=LUA_TSTRING;
            int status=protected_call ? lua_pcall(t,0,0,0) : lua_resume(t,L,0,&n);
            state.reject_tag=0;
            assert(status==cases[i].status && state.denied==(size_t)cases[i].denied);
            if (!protected_call) {
                assert(n==cases[i].n && lua_gettop(t)==n);
                if (i==4 || i==7) assert(lua_isnil(t,1));
                if (i==0 || i==3) assert(!strcmp(lua_tostring(t,1),"bad"));
            }
            if (status==LUA_ERRMEM) assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void native_name_quota(void) {
    static const struct { const char *code, *text; int fresh; } cases[]={
        {"return type(1)","number",1},
        {"return type(false)","boolean",1},
        {"return type(nil)","nil",0},
        {"return type('')","string",0},
        {"return type({})","table",0},
        {"return type(coroutine.running())","thread",1},
        {"return type(print)","function",0},
        {"return coroutine.status(coroutine.running())","running",0},
        {"return math.type(1)","integer",1},
        {"return math.type(1.1)","float",1},
        {"return io.type(io.stdout)","file",1},
        {"return type(io.stdout)","userdata",1},
        {"return os.setlocale(nil)","C",1}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(cases[0]);++i) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openlibs(L);
        assert(luaL_loadstring(L,cases[i].code)==LUA_OK);
        lua_pushvalue(L,1);
        state.reject_tag=LUA_TSTRING;
        int status=lua_pcall(L,0,1,0);
        state.reject_tag=0;
        assert(status==(cases[i].fresh ? LUA_ERRMEM : LUA_OK));
        assert(state.denied==(size_t)(2*cases[i].fresh));
        lua_pop(L,1);
        assert(lua_pcall(L,0,1,0)==LUA_OK);
        state.reject_tag=LUA_TSTRING;
        assert(!strcmp(lua_tostring(L,-1),cases[i].text));
        state.reject_tag=0;
        lua_close(L);
        assert(!state.live);
    }
}

static void resume_refusal_quota(void) {
    static const char *const targets[]={
        "return coroutine.resume(coroutine.running())",
        "return coroutine.resume(child)",
        "return coroutine.resume(done)",
        "return coroutine.resume(fail)",
        "return coroutine.resume(mem)"
    };
    for (size_t i=0;i<sizeof(targets)/sizeof(*targets);++i) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
        lua_State *child=lua_newthread(L);
        lua_setglobal(L,"child");
        assert(!luaL_dostring(L,
            "done=coroutine.create(function() return 1 end); coroutine.resume(done); "
            "fail=coroutine.create(function() error('copy') end); "
            "mem=coroutine.create(function() error('not enough memory',0) end)"));
        assert(!luaL_loadstring(L,targets[i]));
        state.reject_tag=LUA_TSTRING;
        int status=lua_pcall(L,0,LUA_MULTRET,0);
        state.reject_tag=0;
        assert(state.denied==(i==4 ? 0 : 2));
        assert(status==(i<3 ? LUA_ERRMEM : LUA_OK));
        assert(lua_gettop(L)==(i<3 ? 1 : 2));
        assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
        if (i>=3) assert(!lua_toboolean(L,1));
        if (i==1) {
            assert(lua_status(child)==LUA_ERRMEM && lua_gettop(child)==1);
            assert(!strcmp(lua_tostring(child,1),"not enough memory"));
            assert(lua_closethread(child,L)==LUA_ERRMEM);
        }
        lua_close(L);
        assert(!state.live);
    }
}

static lua_State *refusal_child;
static int refusal_count, refusal_returned, refusal_closed;
static int refusal_closer(lua_State *L) {
    assert(!strcmp(lua_tostring(L,2),"not enough memory"));
    ++refusal_closed;
    lua_pushinteger(L,418);
    return lua_error(L);
}
static int refusal_failure(lua_State *L) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,refusal_closer);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,1);
    lua_pushboolean(L,0);
    return lua_error(L);
}
static int denied_resume_callback(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    ((Ledger *)ud)->reject_tag=LUA_TSTRING;
    lua_resume(refusal_child ? refusal_child : L,L,0,&refusal_count);
    refusal_returned=1;
    return 0;
}
static void direct_refusal_quota(void) {
    for (int mode=0;mode<4;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        refusal_count=77;
        refusal_closed=refusal_returned=0;
        refusal_child=mode==1 ? NULL : lua_newthread(L);
        if (mode>=2) {
            if (mode==2) lua_pushinteger(refusal_child,42);
            else lua_pushcfunction(refusal_child,refusal_failure);
            int n;
            assert(lua_resume(refusal_child,L,0,&n)==LUA_ERRRUN && !refusal_closed);
        }
        lua_pushcfunction(L,denied_resume_callback);
        int status=lua_pcall(L,0,0,0);
        state.reject_tag=0;
        assert(status==(mode==3 ? LUA_ERRRUN : LUA_ERRMEM));
        assert(state.denied==2 && !refusal_returned && refusal_count==77);
        assert(refusal_closed==(mode==3));
        if (mode==3) assert(lua_tointeger(L,-1)==418);
        else assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
        if (refusal_child) {
            assert(lua_status(refusal_child)==status && lua_gettop(refusal_child)==1);
            if (mode==3) assert(lua_tointeger(refusal_child,1)==418);
            else assert(!strcmp(lua_tostring(refusal_child,1),"not enough memory"));
            assert(lua_closethread(refusal_child,L)==status);
            assert(lua_status(refusal_child)==LUA_OK && refusal_closed==(mode==3));
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void wrapped_error_quota(void) {
    for (int mode=0;mode<8;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
        const char *chunk=
            mode==1 ? "w=coroutine.wrap(function() error(42,0) end)" :
            mode==2 ? "w=coroutine.wrap(function() error('not enough memory',0) end)" :
            mode==3 ? "w=coroutine.wrap(function() end);w()" :
            mode==7 ? "w=coroutine.wrap(function() local a <close> =setmetatable({},"
                      "{__close=function() error('not enough memory',0) end});"
                      "error('bad',0) end)" :
                      "w=coroutine.wrap(function() error('bad',0) end)";
        assert(!luaL_dostring(L,chunk));
        if (mode==4 || mode==5) lua_pushliteral(L,"w:1: ");
        if (mode==5) lua_pushliteral(L,"w:1: bad");
        if (mode==6) lua_getglobal(L,"w");
        else assert(!luaL_loadbuffer(L,"w()",3,"=w"));
        lua_State *t=L;
        if (mode!=3) {
            t=lua_newthread(L);
            lua_insert(L,-2);
            lua_xmove(L,t,1);
        }
        int n=1;
        state.reject_tag=LUA_TSTRING;
        int status=t==L ? lua_pcall(L,0,0,0) : lua_resume(t,L,0,&n);
        state.reject_tag=0;
        int denied=mode==0 || mode==3 || mode==4 || mode==6;
        assert(state.denied==(denied ? 2u : 0u));
        assert(status==(mode==1 || mode==5 ? LUA_ERRRUN : LUA_ERRMEM));
        assert(n==lua_gettop(t) && n==(mode==3 ? 1 : mode==4 ? 4 : 3));
        if (mode==1) {
            for (int i=1;i<=3;++i) assert(lua_tointeger(t,i)==42);
        } else {
            const char *memory="not enough memory";
            assert(!strcmp(lua_tostring(t,-1),mode==5 ? "w:1: bad" : memory));
            if (mode!=3) {
                assert(!strcmp(lua_tostring(t,1),mode==2 ? memory : "bad"));
                if (mode==4) assert(!strcmp(lua_tostring(t,2),"w:1: "));
                if (denied) assert(!strcmp(lua_tostring(t,-2),"bad"));
                else assert(lua_rawequal(t,-2,-1));
            }
        }
        lua_close(L);
        assert(!state.live);
    }
}

static int denied_yield(lua_State *L) {
    return lua_yield(L,0);
}

static void coroutine_diagnostics(void) {
    static const char *const cases[][2]={
        {"coroutine.yield()","attempt to yield from outside a coroutine"},
        {"cy()","attempt to yield from outside a coroutine"},
        {"coroutine.close()","w:1: cannot close main thread"},
        {"coroutine.resume(2)","w:1: bad argument #1 to 'resume' (thread expected, got number)"},
        {"coroutine.close(2)","w:1: bad argument #1 to 'close' (thread expected, got number)"},
        {"coroutine.create(2)","w:1: bad argument #1 to 'create' (function expected, got number)"},
        {"coroutine.wrap(2)","w:1: bad argument #1 to 'wrap' (function expected, got number)"},
        {"coroutine.status()","w:1: bad argument #1 to 'status' (thread expected, got no value)"},
        {"coroutine.isyieldable(nil)","w:1: bad argument #1 to 'isyieldable' (thread expected, got nil)"}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
        lua_pushcfunction(L,denied_yield);
        lua_setglobal(L,"cy");
        assert(!luaL_loadbuffer(L,cases[i][0],strlen(cases[i][0]),"=w"));
        lua_pushvalue(L,1);
        state.reject_tag=LUA_TSTRING;
        int status=lua_pcall(L,0,0,0);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && state.denied==2);
        assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
        lua_pop(L,1);
        assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L,-1),cases[i][1]));
        lua_close(L);
        assert(!state.live);
    }
}

static void interrupted_type_error(void) {
    static const int counts[]={3,9,9,5,5,6,3,4,5,5};
    for (int mode=0;mode<10;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
        lua_State *t=lua_newthread(L);
        if (mode<6) {
            lua_getglobal(t,"coroutine");
            lua_getfield(t,-1,"resume");
            lua_remove(t,-2);
            lua_pushinteger(t,21);
            lua_pushinteger(t,98);
        } else {
            static const char source[]="coroutine.resume(21,98)";
            assert(!luaL_loadbuffer(t,source,sizeof(source)-1,"=w"));
        }
        int warmed=mode<6 ? mode : mode-6;
        if (warmed>=1) lua_pushliteral(L,"thread expected, got number");
        if (warmed>=2) { lua_pushliteral(L,"."); lua_pushliteral(L,"w:1: "); }
        if (warmed>=3) lua_pushliteral(L,"coroutine.resume");
        if (warmed>=4) lua_pushliteral(L,"");
        int n=0;
        state.reject_tag=mode==5 || mode==9 ? 0 : LUA_TSTRING;
        int status=lua_resume(t,L,mode<6 ? 2 : 0,&n);
        state.reject_tag=0;
        assert(state.denied==(mode==5 || mode==9 ? 0u : mode==8 ? 4u : 2u));
        assert(status==(mode==4 || mode==5 || mode==9 ? LUA_ERRRUN : LUA_ERRMEM));
        assert(n==counts[mode] && n==lua_gettop(t));
        assert(lua_tointeger(t,1)==21 && lua_tointeger(t,2)==98);
        if (n>3) assert(!strcmp(lua_tostring(t,3),"thread expected, got number"));
        if (status==LUA_ERRMEM) assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
        else assert(lua_rawequal(t,-2,-1));
        if (mode==1 || mode==2) {
            assert(lua_isfunction(t,4) && lua_istable(t,5));
            assert(!strcmp(lua_tostring(t,6),"coroutine"));
            if (mode==1) assert(lua_istable(t,7));
            else assert(!strcmp(lua_tostring(t,7),"."));
            assert(!strcmp(lua_tostring(t,8),"resume"));
        }
        if (mode>=3 && mode<=5) assert(!strcmp(lua_tostring(t,4),"coroutine.resume"));
        if (mode==5) assert(!strcmp(lua_tostring(t,5),
            "bad argument #1 to 'coroutine.resume' (thread expected, got number)"));
        if (mode==8) assert(!strcmp(lua_tostring(t,4),"w:1: "));
        if (mode==9) assert(!strcmp(lua_tostring(t,4),
            "w:1: bad argument #1 to 'resume' (thread expected, got number)"));
        lua_close(L);
        assert(!state.live);
    }
}

static int blocked_parent_resume(lua_State *L) {
    lua_State *child=lua_tothread(L,1);
    int n;
    int status=lua_resume(child,L,0,&n);
    assert(n==lua_gettop(child));
    lua_pushinteger(L,status);
    return 2;
}

static void blocked_close_slots(void) {
    static const char *const calls[]={
        "coroutine.close()", "coroutine.close(main)", "coroutine.close(main,11)",
        "coroutine.close(main)"
    };
    for (int mode=0;mode<8;++mode) {
        int i=mode%4, denied=mode>=4, parent=i==3;
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
        lua_pushthread(L);
        lua_setglobal(L,"main");
        if (parent) lua_pushcfunction(L,blocked_parent_resume);
        lua_State *t=parent ? lua_newthread(L) : L;
        assert(!luaL_loadbuffer(t,calls[i],strlen(calls[i]),"=w"));
        state.reject_tag=denied ? LUA_TSTRING : 0;
        int n=0, status;
        if (parent) {
            assert(lua_pcall(L,1,2,0)==LUA_OK);
            status=(int)lua_tointeger(L,-1);
            n=lua_gettop(t);
        } else status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(state.denied==(denied ? 2u : 0u));
        assert(status==(denied ? LUA_ERRMEM : LUA_ERRRUN));
        int slots=parent ? 1 : i+1;
        assert(n==slots+(denied ? 1 : 2) && n==lua_gettop(t));
        assert(lua_tothread(t,1)==L && lua_tothread(t,slots)==L);
        if (i==2) assert(lua_tointeger(t,2)==11);
        if (denied) assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
        else {
            assert(lua_rawequal(t,-2,-1));
            assert(!strcmp(lua_tostring(t,-1),parent ?
                "w:1: cannot close a normal coroutine" : "w:1: cannot close main thread"));
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void base_argument_slots(void) {
    static const char *const cases[][2]={
        {"rawget(1)","bad argument #1 to 'rawget' (table expected, got number)"},
        {"rawset({},7)","bad argument #3 to 'rawset' (value expected)"},
        {"rawlen(true)","bad argument #1 to 'rawlen' (table or string expected, got boolean)"},
        {"rawequal(nil)","bad argument #2 to 'rawequal' (value expected)"},
        {"next()","bad argument #1 to 'next' (table expected, got no value)"},
        {"setmetatable({})","bad argument #2 to 'setmetatable' (nil or table expected, got no value)"},
        {"setmetatable(setmetatable({},{__metatable=false}),{})","cannot change a protected metatable"},
        {"getmetatable()","bad argument #1 to 'getmetatable' (value expected)"},
        {"local t={['hi\\0there']=type};t['hi\\0there']()","bad argument #1 to 'hi' (value expected)"},
        {"local f=tonumber;f()","bad argument #1 to 'f' (value expected)"},
        {"local f=tostring;f()","bad argument #1 to 'f' (value expected)"},
        {"local f=assert;f()","bad argument #1 to 'f' (value expected)"}
    };
    for (int denied=0;denied<2;++denied) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"type");
        int n;
        state.reject_tag=denied ? LUA_TSTRING : 0;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(state.denied==(denied ? 2u : 0u));
        assert(status==(denied ? LUA_ERRMEM : LUA_ERRRUN));
        assert(n==lua_gettop(t) && n==(denied ? 6 : 3));
        if (denied) {
            assert(lua_isfunction(t,1) && lua_istable(t,2) && lua_istable(t,4));
            assert(!strcmp(lua_tostring(t,3),"_G") && !strcmp(lua_tostring(t,5),"type"));
            assert(!strcmp(lua_tostring(t,6),"not enough memory"));
        } else {
            assert(!strcmp(lua_tostring(t,1),"type") && lua_rawequal(t,2,3));
            assert(!strcmp(lua_tostring(t,2),"bad argument #1 to 'type' (value expected)"));
        }
        lua_pop(L,1);
        if (!denied) {
            for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
                lua_State *c=lua_newthread(L);
                assert(!luaL_loadbuffer(c,cases[i][0],strlen(cases[i][0]),"=w"));
                assert(lua_resume(c,L,0,&n)==LUA_ERRRUN && n==lua_gettop(c));
                assert(n>=2 && lua_rawequal(c,-2,-1));
                const char *text=lua_tostring(c,-1);
                assert(text && !strncmp(text,"w:1: ",5) && !strcmp(text+5,cases[i][1]));
                if (i==6) assert(n==5 && lua_isboolean(c,3) && !lua_toboolean(c,3));
                lua_pop(L,1);
            }
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void base_integer_slots(void) {
    static const struct {
        const char *call, *message;
        int slots;
    } cases[]={
        {"tonumber(2,2)","bad argument #1 to 'tonumber' (string expected, got number)",5},
        {"tonumber({},2147483648)","bad argument #1 to 'tonumber' (string expected, got table)",5},
        {"tonumber({},'x')","bad argument #2 to 'tonumber' (number expected, got string)",5},
        {"tonumber('1',37)","bad argument #2 to 'tonumber' (base out of range)",4},
        {"tonumber('1',2.5)","bad argument #2 to 'tonumber' (number has no integer representation)",4},
        {"select()","bad argument #1 to 'select' (number expected, got no value)",3},
        {"select(false)","bad argument #1 to 'select' (number expected, got boolean)",4},
        {"select(-5,1)","bad argument #1 to 'select' (index out of range)",4},
        {"select(2.5)","bad argument #1 to 'select' (number has no integer representation)",3},
        {"error('e',false)","bad argument #2 to 'error' (number expected, got boolean)",5},
        {"error('e',1.1)","bad argument #2 to 'error' (number has no integer representation)",4}
    };
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadbuffer(t,cases[i].call,strlen(cases[i].call),"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==lua_gettop(t));
        assert(n==cases[i].slots && lua_rawequal(t,-2,-1));
        const char *text=lua_tostring(t,-1);
        assert(text && !strncmp(text,"w:1: ",5) && !strcmp(text+5,cases[i].message));
        lua_pop(L,1);
    }
    assert(!luaL_dostring(L,"assert(tonumber('ff','16')==255 and tonumber('10',nil)==10); "
        "assert(select('2',false,3)==3 and select('#x',false,3)==2)"));
    lua_close(L);
}

typedef struct {
    lua_State *thread;
    int count, total;
} WarningParts;

static void converted_warning(void *ud,const char *message,int more) {
    WarningParts *parts=ud;
    assert(parts->count<parts->total);
    const char *expected=parts->count==0 ? "42361" :
        parts->total==2 ? "71865" : parts->count==1 ? "ab" : "7.5";
    assert(!strcmp(message,expected));
    assert(lua_gettop(parts->thread)==parts->total);
    for (int i=1;i<=parts->total;++i) assert(lua_type(parts->thread,i)==LUA_TSTRING);
    ++parts->count;
    assert(more==(parts->count<parts->total));
}

typedef struct {
    Ledger *ledger;
    int calls;
    char long_message[513];
} WarningTransport;

static void reject_warning_allocations(void *ud,const char *message,int more) {
    WarningTransport *probe=ud;
    int part=probe->calls++;
    assert(part<3 && more==(part<2));
    assert(!strcmp(message,part==0 ? "start" : part==1 ? probe->long_message : ""));
    probe->ledger->reject=1;
}

static void warning_transport_quota(void) {
    Ledger ledger={0};
    WarningTransport probe={.ledger=&ledger};
    memset(probe.long_message,'x',sizeof(probe.long_message)-1);
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    lua_setwarnf(L,reject_warning_allocations,&probe);
    assert(luaL_loadstring(L,"local long=...; warn('start',long,'')")==LUA_OK);
    lua_pushlstring(L,probe.long_message,sizeof(probe.long_message)-1);
    int status=lua_pcall(L,1,0,0);
    ledger.reject=0;
    assert(status==LUA_OK && probe.calls==3 && lua_gettop(L)==0);
    lua_close(L);
    assert(!ledger.live);
}

static void warning_quota(void) {
    static const char *const cases[]={
        "warn()", "warn('a',false)", "warn('a',42361)", "warn(42361,false)",
        "warn(42361,71865)", "warn(42361,71865)", "warn(42361,71865)",
        "warn(42361,'ab\\0de',7.5)"
    };
    for (int mode=0;mode<10;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        int i=mode<8 ? mode : mode-4;
        if (i==5 || i==6) lua_pushliteral(L,"42361");
        if (i==6) lua_pushliteral(L,"71865");
        lua_State *t=lua_newthread(L);
        WarningParts parts={t,0,i==7 ? 3 : 2};
        if (mode<8) lua_setwarnf(L,converted_warning,&parts);
        assert(!luaL_loadbuffer(t,cases[i],strlen(cases[i]),"=w"));
        int n;
        int memory=i==2 || i==4 || i==5;
        state.reject_tag=memory || i==6 ? LUA_TSTRING : 0;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(state.denied==(memory ? 2u : 0u));
        assert(status==(memory ? LUA_ERRMEM : i>=6 ? LUA_OK : LUA_ERRRUN));
        assert(parts.count==(i>=6 ? parts.total : 0));
        assert(n==lua_gettop(t));
        if (memory) {
            assert(n==3 && !strcmp(lua_tostring(t,-1),"not enough memory"));
            assert(lua_type(t,1)==(i==4 ? LUA_TNUMBER : LUA_TSTRING));
            assert(lua_type(t,2)==LUA_TNUMBER);
        } else if (i<6) {
            assert(n==(i ? 5 : 3) && lua_rawequal(t,-2,-1));
            assert(!strcmp(lua_tostring(t,-1),i ?
                "w:1: bad argument #2 to 'warn' (string expected, got boolean)" :
                "w:1: bad argument #1 to 'warn' (string expected, got no value)"));
            if (i==3) assert(lua_type(t,1)==LUA_TSTRING && !strcmp(lua_tostring(t,1),"42361"));
        } else assert(!n);
        lua_close(L);
        assert(!state.live);
    }
}

static void protected_argument_slots(void) {
    static const struct {
        const char *call, *message;
        int slots;
    } cases[]={
        {"pcall()","w:1: bad argument #1 to 'pcall' (value expected)",2},
        {"xpcall()","w:1: bad argument #2 to 'xpcall' (function expected, got no value)",3},
        {"xpcall(nil,nil)","w:1: bad argument #2 to 'xpcall' (function expected, got nil)",5},
        {"local f=xpcall;f(1,false)","w:1: bad argument #2 to 'f' (function expected, got boolean)",5},
        {"return pcall()","w:1: bad argument #1 to 'pcall' (value expected)",2},
        {"return xpcall(1)","w:1: bad argument #2 to 'xpcall' (function expected, got no value)",4},
        {"pairs()","w:1: bad argument #1 to 'pairs' (value expected)",2},
        {"local f=ipairs({});f({},false)","w:1: bad argument #2 to 'f' (number expected, got boolean)",5},
        {"local f=ipairs({});f({})","w:1: bad argument #2 to 'f' (number expected, got no value)",4},
        {"local f=ipairs({});f({},1.5)","w:1: bad argument #2 to 'f' (number has no integer representation)",4},
        {"local ok,e=pcall(xpcall,1);error(e,0)","bad argument #2 to 'xpcall' (function expected, got no value)",2}
    };
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        const char *call=cases[i].call;
        assert(!luaL_loadbuffer(L,call,strlen(call),"=w"));
        assert(lua_pcall(L,0,LUA_MULTRET,0)==LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L,-1),cases[i].message));
        lua_pop(L,1);
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadbuffer(t,call,strlen(call),"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==lua_gettop(t));
        assert(n==cases[i].slots && lua_rawequal(t,-2,-1));
        assert(!strcmp(lua_tostring(t,-1),cases[i].message));
        lua_pop(L,1);
    }
    assert(!luaL_dostring(L,
        "local f=ipairs({});local i,v=f({'first'},'0');assert(i==1 and v=='first');"
        "assert(not pcall(nil));assert(not xpcall(nil,tostring))"));
    lua_close(L);
}

static void interrupted_tostring(void) {
    static const struct {
        const char *call;
        int slots, temporary;
    } cases[]={
        {"tostring(x,3)",4,LUA_TBOOLEAN}, {"print(x)",3,LUA_TBOOLEAN},
        {"tostring(y,7)",4,LUA_TNUMBER}, {"print(y)",3,LUA_TNUMBER},
        {"tostring(z)",3,LUA_TTABLE}, {"tostring(q)",3,LUA_TNIL},
        {"tostring(912345,9)",3,LUA_TNONE}, {"print(912345,9)",3,LUA_TNONE},
        {"tostring(t,8)",4,LUA_TSTRING}, {"tostring(t2,8)",4,LUA_TBOOLEAN}
    };
    for (int mode=0;mode<12;++mode) {
        int i=mode%10, denied=mode<10;
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        assert(!luaL_dostring(L,
            "x=setmetatable({},{__tostring=function() return false end});"
            "y=setmetatable({},{__tostring=function() return 67894 end});"
            "z=setmetatable({},{__tostring=function() return {} end});"
            "q=setmetatable({},{__tostring=function() end});"
            "t=setmetatable({},{__name='Custom'});t2=setmetatable({},{__name=false})"));
        lua_State *child=lua_newthread(L);
        assert(!luaL_loadbuffer(child,cases[i].call,strlen(cases[i].call),"=w"));
        int n;
        state.reject_tag=denied ? LUA_TSTRING : 0;
        int status=lua_resume(child,L,0,&n);
        state.reject_tag=0;
        assert(status==(denied ? LUA_ERRMEM : LUA_ERRRUN));
        assert(state.denied==(denied ? 2u : 0u));
        assert(n==lua_gettop(child) && n==cases[i].slots+!denied);
        assert(!strcmp(lua_tostring(child,-1),denied ?
            "not enough memory" : "w:1: '__tostring' must return a string"));
        if (!denied) assert(lua_rawequal(child,-1,-2));
        int slot=cases[i].slots-1;
        if (cases[i].temporary==LUA_TNONE) {
            assert(lua_tointeger(child,1)==912345 && lua_tointeger(child,2)==9);
        } else {
            assert(lua_istable(child,1));
            assert(lua_type(child,slot)==cases[i].temporary);
            if (i==2 || i==3) assert(lua_tointeger(child,slot)==67894);
            if (i==8) assert(!strcmp(lua_tostring(child,slot),"Custom"));
        }
        lua_close(L);
        assert(!state.live);
    }
}

typedef struct {
    lua_State *thread;
    Ledger *ledger;
    int mode, calls;
} EditedWarning;

static void edit_warning(void *ud,const char *message,int more) {
    EditedWarning *warning=ud;
    lua_State *t=warning->thread;
    int i=warning->calls++;
    assert(i<3 && more==(i<2) && lua_gettop(t)==3);
    const char *expected=i==0 ? "one" : i==2 ? "three" :
        warning->mode==3 ? "next" : "93762";
    assert(!strcmp(message,expected));
    assert(lua_type(t,2)==LUA_TSTRING);
    if (!i) {
        if (warning->mode==3) lua_pushliteral(t,"next");
        else lua_pushinteger(t,93762);
        lua_replace(t,2);
        if (warning->mode==1 || warning->mode==2)
            warning->ledger->reject_tag=LUA_TSTRING;
    }
}

static void edited_warning_slots(void) {
    for (int mode=0;mode<4;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        if (mode==2) lua_pushliteral(L,"93762");
        lua_State *t=lua_newthread(L);
        EditedWarning warning={t,&state,mode,0};
        lua_setwarnf(L,edit_warning,&warning);
        assert(!luaL_loadstring(t,"warn('one','two','three')"));
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(status==(mode==1 ? LUA_ERRMEM : LUA_OK));
        assert(state.denied==(mode==1 ? 2u : 0u));
        assert(warning.calls==(mode==1 ? 1 : 3));
        assert(n==lua_gettop(t) && n==(mode==1 ? 4 : 0));
        if (mode==1) {
            assert(lua_isinteger(t,2) && lua_tointeger(t,2)==93762);
            assert(!strcmp(lua_tostring(t,1),"one") && !strcmp(lua_tostring(t,3),"three"));
            assert(!strcmp(lua_tostring(t,4),"not enough memory"));
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void load_argument_slots(void) {
    static const struct {
        const char *source, *reason;
        int slots;
    } cases[]={
        {"load(false)","#1 to 'load' (function expected, got boolean)",4},
        {"load()","#1 to 'load' (function expected, got no value)",3},
        {"load({},'x')","#1 to 'load' (function expected, got table)",5},
        {"load('return 1',false)","#2 to 'load' (string expected, got boolean)",5},
        {"load('return 1','x',false)","#3 to 'load' (string expected, got boolean)",6},
        {"load(94521,{},'B')","#3 to 'load' (invalid mode)",5},
        {"load(false,false)","#2 to 'load' (string expected, got boolean)",5},
        {"load(false,2,3)","#1 to 'load' (function expected, got boolean)",6}
    };
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadbuffer(t,cases[i].source,strlen(cases[i].source),"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==cases[i].slots);
        assert(n==lua_gettop(t) && lua_rawequal(t,-1,-2));
        const char *msg=lua_tostring(t,-1);
        static const char prefix[]="w:1: bad argument ";
        assert(msg && !strncmp(msg,prefix,sizeof(prefix)-1));
        assert(!strcmp(msg+sizeof(prefix)-1,cases[i].reason));
        if (i==5) assert(lua_type(t,1)==LUA_TSTRING && !strcmp(lua_tostring(t,1),"94521"));
        if (i==7) assert(lua_type(t,2)==LUA_TSTRING && lua_type(t,3)==LUA_TSTRING);
        lua_pop(L,1);
    }
    assert(!luaL_dostring(L,
        "local calls=0;local function reader() calls=calls+1 end;"
        "assert(not pcall(load,reader,false) and calls==0);"
        "assert(load('return 2',3,'t\\0B')()==2)"));
    lua_close(L);
    for (int mode=0;mode<3;++mode) {
        Ledger state={0};
        L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        if (mode>0) lua_pushliteral(L,"94521");
        if (mode>1) lua_pushliteral(L,"71324");
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadstring(t,"load(94521,86423,71324)"));
        state.reject_tag=LUA_TSTRING;
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && state.denied==2 && n==4 && lua_gettop(t)==4);
        assert(lua_type(t,1)==(mode>0 ? LUA_TSTRING : LUA_TNUMBER));
        assert(lua_type(t,2)==LUA_TNUMBER);
        assert(lua_type(t,3)==(mode>1 ? LUA_TSTRING : LUA_TNUMBER));
        assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
        lua_close(L);
        assert(!state.live);
    }
}

static void file_argument_slots(void) {
    static const struct {
        const char *call, *reason;
        int slots;
    } cases[]={
        {"loadfile(false,2)","#1 to 'loadfile' (string expected, got boolean)",5},
        {"loadfile('not-read',false)","#2 to 'loadfile' (string expected, got boolean)",5},
        {"loadfile(nil,'B')","#2 to 'loadfile' (invalid mode)",4},
        {"loadfile(94521,'B')","#2 to 'loadfile' (invalid mode)",4},
        {"dofile(false)","#1 to 'dofile' (string expected, got boolean)",4},
        {"dofile({},true)","#1 to 'dofile' (string expected, got table)",5}
    };
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadbuffer(t,cases[i].call,strlen(cases[i].call),"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==cases[i].slots);
        assert(n==lua_gettop(t) && lua_rawequal(t,-1,-2));
        const char *msg=lua_tostring(t,-1);
        static const char prefix[]="w:1: bad argument ";
        assert(msg && !strncmp(msg,prefix,sizeof(prefix)-1));
        assert(!strcmp(msg+sizeof(prefix)-1,cases[i].reason));
        if (i==3) assert(lua_type(t,1)==LUA_TSTRING && !strcmp(lua_tostring(t,1),"94521"));
        lua_pop(L,1);
    }
    lua_close(L);
    for (int mode=0;mode<3;++mode) {
        Ledger state={0};
        L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        if (mode==2) lua_pushliteral(L,"94521");
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadstring(t,mode ? "loadfile(94521,71324)" : "dofile(94521,3)"));
        state.reject_tag=LUA_TSTRING;
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && state.denied==2 && n==3 && lua_gettop(t)==3);
        assert(lua_type(t,1)==(mode==2 ? LUA_TSTRING : LUA_TNUMBER));
        assert(lua_type(t,2)==LUA_TNUMBER);
        assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
        lua_close(L);
        assert(!state.live);
    }
}

static void collector_argument_slots(void) {
    static const struct {
        const char *args, *reason;
        int slots;
    } cases[]={
        {"'what'","1 to 'collectgarbage' (invalid option 'what')",4},
        {"false","1 to 'collectgarbage' (string expected, got boolean)",4},
        {"'step',false","2 to 'collectgarbage' (number expected, got boolean)",5},
        {"'step',0.5","2 to 'collectgarbage' (number has no integer representation)",4},
        {"'param'","2 to 'collectgarbage' (string expected, got no value)",4},
        {"'param','bad'","2 to 'collectgarbage' (invalid option 'bad')",5},
        {"'param','pause',false","3 to 'collectgarbage' (number expected, got boolean)",6},
        {"71324","1 to 'collectgarbage' (invalid option '71324')",4},
        {"'param',71235","2 to 'collectgarbage' (invalid option '71235')",5}
    };
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_State *t=lua_newthread(L);
        char call[96];
        int size=snprintf(call,sizeof(call),"collectgarbage(%s)",cases[i].args);
        assert(size>0 && (size_t)size<sizeof(call));
        assert(!luaL_loadbuffer(t,call,(size_t)size,"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==cases[i].slots);
        assert(lua_gettop(t)==n && lua_rawequal(t,-1,-2));
        const char *message=lua_tostring(t,-1);
        static const char prefix[]="w:1: bad argument #";
        assert(message && !strncmp(message,prefix,sizeof(prefix)-1));
        assert(!strcmp(message+sizeof(prefix)-1,cases[i].reason));
        if (i>=7) assert(lua_type(t,i==7 ? 1 : 2)==LUA_TSTRING);
        lua_pop(L,1);
    }
    assert(!luaL_dostring(L,
        "local result,wrong;local obj=setmetatable({}, {__gc=function() "
        "result=collectgarbage('param','pause');wrong=pcall(collectgarbage,'bad') end});"
        "obj=nil;collectgarbage();assert(result==-1 and wrong==false)"));
    lua_close(L);
    static const char *const calls[]={
        "collectgarbage('generational')","collectgarbage('incremental')",
        "collectgarbage('param',71235)","collectgarbage(71324)"
    };
    for (int mode=0;mode<4;++mode) {
        Ledger state={0};
        L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadstring(t,calls[mode]));
        state.reject_tag=LUA_TSTRING;
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(status==(mode==1 ? LUA_OK : LUA_ERRMEM));
        assert(state.denied==(mode==1 ? 0u : 2u));
        assert(n==lua_gettop(t) && n==(mode==1 ? 0 : mode==2 ? 3 : 2));
        if (mode!=1) assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
        if (mode>=2) assert(lua_isinteger(t,-2));
        if (!mode) assert(lua_gc(L,LUA_GCINC)==LUA_GCGEN);
        lua_close(L);
        assert(!state.live);
    }
}

static void numeric_reader_slots(void) {
    static const char *const parts[]={"93762","9312.25","false","'93762'","nil"};
    for (int mode=0;mode<10;mode++) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        char script[256];
        int part=mode%5;
        int size=snprintf(script,sizeof(script),
            "calls=0;return load(function() calls=calls+1;"
            "if calls==1 then return 'return ' elseif calls==2 then return %s end end,'=reader')",
            parts[part]);
        assert(size>0 && (size_t)size<sizeof(script));
        assert(!luaL_loadbuffer(L,script,(size_t)size,"=w"));
        if (mode>=5) state.reject_tag=LUA_TSTRING;
        assert(lua_pcall(L,0,LUA_MULTRET,0)==LUA_OK);
        state.reject_tag=0;
        int failed=mode>=5 && part<=2;
        assert(state.denied==(failed?2:0));
        if (failed || part==2) {
            assert(lua_gettop(L)==2 && lua_isnil(L,1));
            assert(!strcmp(lua_tostring(L,2),failed?"not enough memory":
                           "w:1: reader function must return a string"));
        } else {
            assert(lua_gettop(L)==1 && lua_isfunction(L,1));
            assert(lua_pcall(L,0,LUA_MULTRET,0)==LUA_OK);
            if (part==4) assert(!lua_gettop(L));
            else assert(lua_tonumber(L,1)==(part==1?9312.25:93762));
        }
        lua_getglobal(L,"calls");
        assert(lua_tointeger(L,-1)==(failed || part==2 || part==4 ? 2 : 3));
        lua_close(L);
        assert(!state.live);
    }
}

static void guest_load_diagnostics(void) {
    static const struct { const char *arguments, *message; } cases[]={
        {"'return 3','=a','b'","attempt to load a text chunk (mode is 'b')"},
        {"'\\27A','=a','t'","attempt to load a binary chunk (mode is 't')"},
        {"'@','=\\255'","\xff:1: unexpected symbol near '@'"},
        {"'\\27A','=a'","a: bad binary format (truncated chunk)"},
        {"'return 3','=a','\\255'","attempt to load a text chunk (mode is '\xff')"},
        {"function() return 'aa' end,'=a','b'","attempt to load a text chunk (mode is 'b')"}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK,0);
        char script[128];
        int size=snprintf(script,sizeof(script),"return load(%s)",cases[i].arguments);
        assert(size>0 && (size_t)size<sizeof(script));
        assert(!luaL_loadbuffer(L,script,(size_t)size,"=w"));
        lua_pushvalue(L,1);
        state.reject_tag=LUA_TSTRING;
        assert(lua_pcall(L,0,LUA_MULTRET,0)==LUA_OK);
        state.reject_tag=0;
        assert(state.denied==2 && lua_gettop(L)==3 && lua_isnil(L,2));
        assert(!strcmp(lua_tostring(L,3),"not enough memory"));
        lua_pop(L,2);
        assert(lua_pcall(L,0,LUA_MULTRET,0)==LUA_OK);
        assert(lua_gettop(L)==2 && lua_isnil(L,1));
        assert(!strcmp(lua_tostring(L,2),cases[i].message));
        lua_close(L);
        assert(!state.live);
    }
}

static void primitive_error_slots(void) {
    static const struct {
        const char *source, *message;
        int operands;
    } cases[]={
        {"next({},true,3)","invalid key to 'next'",2},
        {"next({},0/0)","invalid key to 'next'",2},
        {"rawset({},nil,4)","table index is nil",3},
        {"rawset({},0/0,3,4)","table index is NaN",3},
        {"local f=ipairs({});f(false,0)","attempt to index a boolean value",3},
        {"rawset({},nil,nil,4)","table index is nil",3},
        {"next({},99)","invalid key to 'next'",2},
        {"next({},-1)","invalid key to 'next'",2}
    };
    for (int deny=0;deny<=1;deny++) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK,0);
            lua_State *t=lua_newthread(L);
            assert(!luaL_loadstring(t,cases[i].source));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            assert(status==(deny?LUA_ERRMEM:LUA_ERRRUN));
            assert(state.denied==2u*(unsigned)deny && n==cases[i].operands+2-deny);
            assert(lua_gettop(t)==n);
            assert(!strcmp(lua_tostring(t,n),deny?"not enough memory":cases[i].message));
            if (!deny) assert(lua_rawequal(t,n,n-1));
            if (i==4) {
                assert(lua_isboolean(t,1) && !lua_toboolean(t,1));
                assert(lua_tointeger(t,2)==0 && lua_tointeger(t,3)==1);
            } else {
                assert(lua_istable(t,1));
                if (i==3) assert(lua_tointeger(t,3)==3);
            }
            lua_close(L);
            assert(!state.live);
        }
    }
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    lua_State *t=lua_newthread(L);
    /* Reuse an existing C frame so it is table growth that fails. */
    lua_getglobal(t,"type");
    lua_pushnil(t);
    lua_call(t,1,0);
    lua_getglobal(t,"rawset");
    lua_newtable(t);
    lua_pushinteger(t,1);
    lua_pushinteger(t,42);
    lua_pushinteger(t,3);
    int n;
    state.reject=1;
    int status=lua_resume(t,L,4,&n);
    state.reject=0;
    assert(status==LUA_ERRMEM && n==4 && lua_istable(t,1));
    assert(lua_tointeger(t,2)==1 && lua_tointeger(t,3)==42);
    assert(!strcmp(lua_tostring(t,4),"not enough memory"));
    assert(lua_rawgeti(t,1,1)==LUA_TNIL);
    lua_close(L);
    assert(!state.live);
}

static void numeric_string_arguments(void) {
    static const struct { const char *call; int count; } inputs[]={
        {"len(73124)",1},{"sub(73124,2)",2},{"byte(73124)",1},
        {"lower(73124)",1},{"rep(73124,2,3)",3},{"rep(73124,0,31942)",3},
        {"reverse(73124)",1},{"upper(73124)",1},{"len(3.5)",1},
        {"rep('73124',0,31942)",3}
    };
    for (size_t i=0;i<sizeof(inputs)/sizeof(*inputs);++i) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        char source[128];
        int size=snprintf(source,sizeof(source),"return string.%s",inputs[i].call);
        assert(size>0 && (size_t)size<sizeof(source));
        assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
        state.reject_tag=LUA_TSTRING;
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && state.denied==2 && n==inputs[i].count+1);
        assert(!strcmp(lua_tostring(t,n),"not enough memory"));
        if (lua_type(t,1)==LUA_TSTRING) {
            assert(i==9 && lua_tointeger(t,3)==31942);
        } else assert(i!=9 && lua_type(t,1)==LUA_TNUMBER);
        lua_close(L);
        assert(!state.live);
    }
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
    assert(!luaL_dostring(L,
        "assert(string.len(73124)==5 and string.len(3.5)==3);"
        "assert(string.sub(73124,2)=='3124' and string.byte(73124)==55);"
        "assert(string.lower(73124)=='73124' and string.upper(73124)=='73124');"
        "assert(string.rep(73124,2,3)=='73124373124' and string.rep(73124,0,31942)=='');"
        "assert(string.reverse(73124)=='42137')"));
    static const struct { const char *call,*reason; int slots; } errors[]={
        {"byte()","1 to 'byte' (string expected, got no value)",3},
        {"sub(73124)","2 to 'sub' (number expected, got no value)",4},
        {"sub(73124,0.5)","2 to 'sub' (number has no integer representation)",4},
        {"rep(73124,false,{})","2 to 'rep' (number expected, got boolean)",6},
        {"rep(73124,0,{})","3 to 'rep' (string expected, got table)",6},
        {"byte(73124,'1',false)","3 to 'byte' (number expected, got boolean)",6},
        {"len(false)","1 to 'len' (string expected, got boolean)",4}
    };
    for (size_t i=0;i<sizeof(errors)/sizeof(*errors);++i) {
        lua_State *t=lua_newthread(L);
        char source[80],message[128];
        int size=snprintf(source,sizeof(source),"string.%s",errors[i].call);
        assert(size>0 && (size_t)size<sizeof(source));
        assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==errors[i].slots);
        snprintf(message,sizeof(message),"w:1: bad argument #%s",errors[i].reason);
        assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
        if (i>0 && i<6) assert(lua_type(t,1)==LUA_TSTRING);
        if (i==5) assert(lua_type(t,2)==LUA_TSTRING);
        lua_pop(L,1);
    }
    lua_close(L);
}

static void numeric_pattern_arguments(void) {
    static const struct { const char *call; int slots; } inputs[]={
        {"find(73124,31)",3},{"match(73124,31)",3},{"gmatch(73124,31)()",3},
        {"gsub(73124,31,42)",4},{"find('73124',31)",3},{"gsub('73124',31,'x')",4}
    };
    for (size_t i=0;i<sizeof(inputs)/sizeof(*inputs);++i) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        char source[128];
        int size=snprintf(source,sizeof(source),"return string.%s",inputs[i].call);
        assert(size>0 && (size_t)size<sizeof(source));
        assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
        state.reject_tag=LUA_TSTRING;
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && state.denied==2 && n==inputs[i].slots);
        assert(!strcmp(lua_tostring(t,n),"not enough memory"));
        assert(lua_type(t,1)==(i>=4?LUA_TSTRING:LUA_TNUMBER));
        assert(lua_isinteger(t,2) && lua_tointeger(t,2)==31);
        lua_close(L);
        assert(!state.live);
    }
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
    assert(!luaL_dostring(L,
        "local i,j=string.find(73124,31);assert(i==2 and j==3);"
        "assert(string.match(73124,31)=='31' and string.gmatch(73124,31)()=='31');"
        "local s,n=string.gsub(73124,31,42);assert(s=='74224' and n==1);"
        "assert(string.gsub(73124,31,{['31']='x'})=='7x24')"));
    static const struct { const char *call,*reason; int slots; } errors[]={
        {"gmatch(73124,false)","2 to 'gmatch' (string expected, got boolean)",5},
        {"find(73124,31,false)","3 to 'find' (number expected, got boolean)",6},
        {"match(73124,31,0.125)","3 to 'match' (number has no integer representation)",5},
        {"gsub(73124,31,false)","3 to 'gsub' (string/function/table expected, got boolean)",6},
        {"gsub(73124,31,false,false)","4 to 'gsub' (number expected, got boolean)",7},
        {"gsub(73124,31)","3 to 'gsub' (string/function/table expected, got no value)",5}
    };
    for (size_t i=0;i<sizeof(errors)/sizeof(*errors);++i) {
        lua_State *t=lua_newthread(L);
        char source[80],message[128];
        int size=snprintf(source,sizeof(source),"string.%s",errors[i].call);
        assert(size>0 && (size_t)size<sizeof(source));
        assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==errors[i].slots);
        snprintf(message,sizeof(message),"w:1: bad argument #%s",errors[i].reason);
        assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
        assert(lua_type(t,1)==LUA_TSTRING && !strcmp(lua_tostring(t,1),"73124"));
        if (i) assert(lua_type(t,2)==LUA_TSTRING && !strcmp(lua_tostring(t,2),"31"));
        lua_pop(L,1);
    }
    lua_close(L);
}

static void interrupted_pattern_iterator(void) {
    for (int closure=0;closure<2;closure++) {
        Ledger state={0};
        lua_State *L=lua_newstate(tracked_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadstring(t,"return string.gmatch(73124,31,1,4)"));
        state.reject_tag=closure?LUA_TFUNCTION:LUA_TUSERDATA;
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && n==3+closure && lua_gettop(t)==n);
        assert(lua_type(t,1)==LUA_TSTRING && !strcmp(lua_tostring(t,1),"73124"));
        assert(lua_type(t,2)==LUA_TSTRING && !strcmp(lua_tostring(t,2),"31"));
        assert(!strcmp(lua_tostring(t,n),"not enough memory"));
        if (closure) {
            assert(lua_type(t,3)==LUA_TUSERDATA && lua_rawlen(t,3)>0);
            void *address=lua_touserdata(t,3);
            assert(address);
            lua_gc(L,LUA_GCCOLLECT);
            assert(lua_touserdata(t,3)==address);
        }
        assert(lua_closethread(t,L)==LUA_ERRMEM);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_close(L);
        assert(!state.live);
    }
}

static void numeric_replacement_quota(void) {
    static const char *const replacements[]={"73124","{a=73124}","function() return 73124 end"};
    for (int mode=0;mode<8;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        char script[192];
        int size=snprintf(script,sizeof(script),
            "local warm='%s';return string.gsub('aa','%s',%s%s)",
            (mode<3 || mode>=6)?"7312473124":"73124",mode==6?"z":"a",
            replacements[mode<6?mode%3:0],mode==7?",0":"");
        assert(size>0 && (size_t)size<sizeof(script));
        assert(!luaL_loadbuffer(t,script,(size_t)size,"=w"));
        state.reject_tag=LUA_TSTRING;
        int n;
        int status=lua_resume(t,L,0,&n);
        state.reject_tag=0;
        if (mode>=6) {
            assert(status==LUA_OK && !state.denied && n==2);
            assert(!strcmp(lua_tostring(t,1),"aa") && lua_tointeger(t,2)==0);
        } else {
            assert(status==LUA_ERRMEM && state.denied==2);
            assert(n==(mode==1 || mode==2 ? 6 : 5));
            assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            assert(lua_type(t,4)==LUA_TLIGHTUSERDATA);
            void *marker=lua_touserdata(t,4);
            assert(marker);
            lua_pushlightuserdata(t,marker);
            assert(lua_rawequal(t,4,-1));
            lua_pop(t,1);
            if (mode==0) assert(lua_isinteger(t,3) && lua_tointeger(t,3)==73124);
            if (mode==3) assert(lua_type(t,3)==LUA_TSTRING && !strcmp(lua_tostring(t,3),"73124"));
            if (n==6) assert(lua_isinteger(t,5) && lua_tointeger(t,5)==73124);
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void character_argument_slots(void) {
    static const struct { const char *source,*reason; int args,buffer,slots; } cases[]={
        {"string.char(-1)","1 to 'char' (value out of range)",1,1,4},
        {"string.char(0,256)","2 to 'char' (value out of range)",2,1,5},
        {"string.char(65,0.125)","2 to 'char' (number has no integer representation)",2,1,5},
        {"string.char(false)","1 to 'char' (number expected, got boolean)",1,1,5},
        {"utf8.char(false)","1 to 'char' (number expected, got boolean)",1,0,4},
        {"utf8.char(-1)","1 to 'char' (value out of range)",1,0,3},
        {"utf8.char(nil,1)","1 to 'char' (number expected, got nil)",2,1,6},
        {"utf8.char(65,0x80000000)","2 to 'char' (value out of range)",2,1,5},
        {"utf8.char(65,0.125)","2 to 'char' (number has no integer representation)",2,1,5},
        {"return string.char(80,81)","PQ",2,1,1},
        {"return utf8.char(128)","\xc2\x80",1,0,1},
        {"local warm='AB';return utf8.char(65,66)","AB",2,1,1}
    };
    for (int deny=0;deny<=1;deny++) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK|LUA_UTF8LIBK,0);
            lua_State *t=lua_newthread(L);
            assert(!luaL_loadbuffer(t,cases[i].source,strlen(cases[i].source),"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2);
                assert(n==cases[i].args+cases[i].buffer+1);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else if (cases[i].slots>1) {
                char message[128];
                snprintf(message,sizeof(message),"w:1: bad argument #%s",cases[i].reason);
                assert(status==LUA_ERRRUN && n==cases[i].slots);
                assert(lua_rawequal(t,n,n-1) && !strcmp(lua_tostring(t,n),message));
            } else {
                assert(status==LUA_OK && n==1 && !strcmp(lua_tostring(t,1),cases[i].reason));
            }
            if (status!=LUA_OK && cases[i].buffer)
                assert(lua_type(t,cases[i].args+1)==LUA_TLIGHTUSERDATA);
            lua_close(L);
            assert(!state.live);
        }
    }
}

static int main_resume_events;

static void main_resume_hook(lua_State *L, lua_Debug *ar) {
    (void)L;
    assert(ar->event==LUA_HOOKCALL || ar->event==LUA_HOOKRET);
    ++main_resume_events;
}

static int main_resume_callback(lua_State *L) {
    assert(lua_gethook(L)==main_resume_hook);
    if (lua_gettop(L)) return lua_error(L);
    return 0;
}

static void main_resume_debug(void) {
    for (int mode=0; mode<3; ++mode) {
        lua_State *L=luaL_newstate();
        assert(L);
        main_resume_events=0;
        lua_sethook(L,main_resume_hook,LUA_MASKCALL|LUA_MASKRET,0);
        if (mode==2) {
            assert(luaL_loadstring(L,"local x=23; return x+{}")==LUA_OK);
        } else {
            lua_pushcfunction(L,main_resume_callback);
            if (mode==1) lua_pushinteger(L,4);
        }
        int n=-1;
        int status=lua_resume(L,NULL,mode==1,&n);
        assert(status==(mode==0 ? LUA_OK : LUA_ERRRUN));
        assert(main_resume_events==(mode==0 ? 2 : 1));
        assert(lua_gethook(L)==main_resume_hook);
        lua_Debug frame;
        assert(lua_getstack(L,0,&frame)==(mode!=0));
        if (mode!=0) {
            assert(lua_getinfo(L,"Sf",&frame));
            assert(!strcmp(frame.what,mode==1 ? "C" : "main"));
            if (mode==1) assert(lua_tocfunction(L,-1)==main_resume_callback);
            lua_pop(L,1);
        }
        assert(lua_closethread(L,NULL)==status);
        assert(!lua_getstack(L,0,&frame) && lua_gethook(L)==main_resume_hook);
        lua_close(L);
    }
}

static void native_error_frames(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    static const struct {
        const char *source, *original;
        int count, status;
    } cases[]={
        {"error('stop',0)","stop",2,LUA_ERRRUN},
        {"error('stop')","stop",3,LUA_ERRRUN},
        {"error('stop',100)","stop",3,LUA_ERRRUN},
        {"error(nil)","<no error object>",2,LUA_ERRRUN},
        {"assert(false)","assertion failed!",3,LUA_ERRRUN},
        {"assert(false,nil)","<no error object>",2,LUA_ERRRUN},
        {"pcall(error,'caught'); error('real')","real",3,LUA_ERRRUN},
        {"error('not enough memory',0)","not enough memory",2,LUA_ERRMEM},
    };
    luaL_requiref(L,LUA_GNAME,luaopen_base,1);
    lua_pop(L,1);
    for (size_t i=0; i<sizeof cases/sizeof cases[0]; ++i) {
        lua_State *t=lua_newthread(L);
        assert(luaL_loadstring(t,cases[i].source)==LUA_OK);
        int n=-1;
        assert(lua_resume(t,L,0,&n)==cases[i].status);
        assert(n==cases[i].count && lua_gettop(t)==n);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!strcmp(lua_tostring(t,1),cases[i].original));
        assert(lua_rawequal(t,-1,-2));
        assert(lua_closethread(t,L)==cases[i].status);
        lua_pop(L,1);
    }
    lua_close(L);
}

static int clear_failure(lua_State *L) {
    lua_pushliteral(L,"failed");
    return lua_error(L);
}

static int call_clear_failure(lua_State *L) {
    lua_pushcfunction(L,clear_failure);
    lua_call(L,0,0);
    abort();
}

static void cleared_error_stack(lua_State *L) {
    for (int mode=0; mode<3; ++mode) {
        lua_State *t=lua_newthread(L);
        if (mode==2) {
            assert(luaL_loadstring(t,"local x=nil; return x+1")==LUA_OK);
        } else {
            lua_pushcfunction(t,mode ? call_clear_failure : clear_failure);
        }
        const void *body=lua_topointer(t,1);
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN);
        lua_settop(t,0);
        lua_gc(L,LUA_GCCOLLECT);
        assert(lua_closethread(t,L)==LUA_ERRRUN && lua_gettop(t)==1);
        if (mode==2) assert(lua_isfunction(t,1) && lua_topointer(t,1)==body);
        else assert(lua_tocfunction(t,1)==clear_failure);
        lua_pop(L,1);
    }
}

static int late_closes, replace_error;

static int late_close(lua_State *L) {
    ++late_closes;
    assert(lua_istable(L,1));
    assert(!strcmp(lua_tostring(L,2),"not enough memory"));
    lua_gc(L,LUA_GCCOLLECT);
    if (replace_error) {
        lua_pushliteral(L,"replaced");
        return lua_error(L);
    }
    return 0;
}

static int fail_with_pending_close(lua_State *L) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,late_close);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    lua_pushliteral(L,"not enough memory");
    return lua_error(L);
}

static void deferred_closing(lua_State *L) {
    for (replace_error=0; replace_error<2; ++replace_error) {
        lua_State *t=lua_newthread(L);
        lua_pushcfunction(t,fail_with_pending_close);
        int n;
        late_closes=0;
        assert(lua_resume(t,L,0,&n)==LUA_ERRMEM && n==3);
        assert(!late_closes && lua_gettop(t)==3 && lua_istable(t,1));
        lua_gc(L,LUA_GCCOLLECT);
        assert(!late_closes);
        assert(lua_closethread(t,L)==(replace_error ? LUA_ERRRUN : LUA_ERRMEM));
        assert(late_closes==1 && lua_gettop(t)==1 && lua_status(t)==LUA_OK);
        assert(!strcmp(lua_tostring(t,1),replace_error ? "replaced" : "not enough memory"));
        assert(lua_closethread(t,L)==LUA_OK && late_closes==1);
        lua_pop(L,1);
    }
}

/* The first coroutine still owns a failed frame and a pending closer
 * when the second explicitly throws the same interned string. */
static void shared_memory_throw(lua_State *L) {
    lua_State *tasks[2];
    late_closes=replace_error=0;
    for (int i=0; i<2; ++i) {
        lua_State *t=tasks[i]=lua_newthread(L);
        lua_pushcfunction(t,fail_with_pending_close);
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRMEM && n==3);
        assert(lua_istable(t,1) && lua_rawequal(t,2,3));
    }
    assert(lua_tostring(tasks[0],2)==lua_tostring(tasks[1],2));
    lua_gc(L,LUA_GCCOLLECT);
    assert(late_closes==0);
    for (int i=1; i>=0; --i) {
        lua_State *t=tasks[i];
        assert(lua_gettop(t)==3 && lua_status(t)==LUA_ERRMEM);
        assert(lua_closethread(t,L)==LUA_ERRMEM);
        assert(late_closes==2-i && lua_gettop(t)==1);
        assert(!strcmp(lua_tostring(t,1),"not enough memory"));
        lua_pop(L,1);
    }
}

static int nested_late_close(lua_State *L) {
    assert(late_closes==1 && lua_gettop(L)==2 && lua_istable(L,1));
    assert(!strcmp(lua_tostring(L,2),replace_error ? "replaced" : "not enough memory"));
    ++late_closes;
    return 0;
}

static int unprotected_failure(lua_State *L) {
    int with_continuation=lua_toboolean(L,1);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,nested_late_close);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    lua_pushcfunction(L,fail_with_pending_close);
    lua_callk(L,0,0,0,with_continuation ? self_close_unreachable : NULL);
    abort();
}

static void deferred_nested_closing(lua_State *L, int with_continuation) {
    for (replace_error=0; replace_error<2; ++replace_error) {
        lua_State *t=lua_newthread(L);
        lua_pushcfunction(t,unprotected_failure);
        lua_pushboolean(t,with_continuation);
        int n=-1;
        late_closes=0;
        assert(lua_resume(t,L,1,&n)==LUA_ERRMEM && !late_closes);
        /* Only the innermost failed stack is exposed to the caller. */
        assert(n==3 && lua_gettop(t)==3 && lua_istable(t,1));
        assert(!strcmp(lua_tostring(t,2),"not enough memory") && lua_rawequal(t,2,3));
        lua_gc(L,LUA_GCCOLLECT);
        lua_Debug inner, outer;
        assert(lua_getstack(t,0,&inner) && lua_getinfo(t,"f",&inner));
        assert(lua_tocfunction(t,-1)==fail_with_pending_close);
        lua_pop(t,1);
        assert(lua_getstack(t,1,&outer) && lua_getinfo(t,"f",&outer));
        assert(lua_tocfunction(t,-1)==unprotected_failure);
        lua_pop(t,1);
        assert(lua_getlocal(t,&outer,1) && lua_isboolean(t,-1));
        assert(lua_toboolean(t,-1)==with_continuation);
        lua_pop(t,1);
        assert(lua_getlocal(t,&outer,2) && lua_istable(t,-1) && !lua_rawequal(t,1,-1));
        lua_pop(t,1);
        assert(!lua_getlocal(t,&outer,3));
        lua_pushinteger(t,321);
        assert(lua_setlocal(t,&outer,1));
        assert(lua_getlocal(t,&outer,1) && lua_tointeger(t,-1)==321);
        lua_pop(t,1);
        assert(lua_gettop(t)==3 && lua_istable(t,1));
        assert(!late_closes);
        assert(lua_closethread(t,L)==(replace_error ? LUA_ERRRUN : LUA_ERRMEM));
        assert(late_closes==2 && lua_gettop(t)==1 && lua_status(t)==LUA_OK);
        assert(!strcmp(lua_tostring(t,1),replace_error ? "replaced" : "not enough memory"));
        lua_pop(L,1);
    }
}

static int after_pause(lua_State *L, int status, lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==6);
    lua_pushliteral(L,"not enough memory");
    return lua_error(L);
}

static int pause_before_error(lua_State *L) {
    return lua_yieldk(L,0,6,after_pause);
}

static int bypassed_handler(lua_State *L) {
    lua_pushliteral(L,"unexpected handler");
    return 1;
}

static int after_protected(lua_State *L, int status, lua_KContext ctx) {
    assert(status==LUA_ERRMEM && ctx==7 && lua_gettop(L)==2);
    assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
    lua_pushinteger(L,status);
    return 1;
}

static int protected_memory(lua_State *L) {
    lua_pushcfunction(L,bypassed_handler);
    lua_pushcfunction(L,pause_before_error);
    return after_protected(L,lua_pcallk(L,0,1,1,7,after_protected),7);
}

static void alternate_callers(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_DBLIBK|LUA_COLIBK,0);
    lua_State *co=lua_newthread(L);
    lua_pushcfunction(co,protected_memory);
    int count;
    assert(lua_resume(co,L,0,&count)==LUA_YIELD && !count);
    assert(lua_resume(co,L,0,&count)==LUA_OK && count==1);
    assert(lua_tointeger(co,1)==LUA_ERRMEM);
    lua_pop(L,1);
    lua_State *t=lua_newthread(L);
    lua_setglobal(L,"t");
    lua_pushinteger(t,80);
    lua_pushcfunction(t,yield_with_slots);
    lua_pushinteger(t,11);
    int n;
    assert(lua_resume(t,L,1,&n)==LUA_YIELD && n==1);
    lua_pop(t,1);
    assert(!luaL_dostring(L,
        "local k,v=debug.getlocal(t,0,1); assert(v==11); "
        "assert(debug.setlocal(t,0,1,333)); return coroutine.resume(t,456)"));
    assert(lua_gettop(L)==4 && lua_toboolean(L,1));
    assert(lua_tointeger(L,2)==80 && lua_tointeger(L,3)==333 && lua_tointeger(L,4)==456);
    assert(!lua_gettop(t));
    lua_settop(L,0);
    lua_pushcfunction(L,yield_with_slots);
    lua_setglobal(L,"start");
    assert(!luaL_dostring(L,"t=coroutine.create(start); return coroutine.resume(t,11)"));
    assert(lua_gettop(L)==2 && lua_toboolean(L,1) && lua_tointeger(L,2)==23);
    assert(lua_getglobal(L,"t")==LUA_TTHREAD);
    t=lua_tothread(L,-1);
    assert(lua_gettop(t)==1 && lua_tointeger(t,1)==11);
    lua_pushinteger(t,333);
    lua_replace(t,1);
    lua_pushinteger(t,456);
    assert(lua_resume(t,L,1,&n)==LUA_OK && n==2);
    assert(lua_tointeger(t,1)==333 && lua_tointeger(t,2)==456);
    lua_close(L);
}

static void failed_threads(lua_State *L, Ledger *ledger) {
    for (int mode=0; mode<3; ++mode) {
        lua_State *t=lua_newthread(L);
        int n=77;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN && n==77);
        assert(lua_status(t)==LUA_OK && lua_gettop(t)==1);
        lua_pop(t,1);
        lua_pushcfunction(t, mode==0 ? denied_in_thread : same_error_text);
        lua_pushboolean(t, mode==2);
        int status=lua_resume(t,L,1,&n);
        ledger->reject=0;
        assert(status==(mode==2 ? LUA_ERRRUN : LUA_ERRMEM));
        assert(lua_status(t)==status && n==3 && lua_gettop(t)==3);
        assert(lua_toboolean(t,1)==(mode==2));
        if (!mode) assert(lua_tointeger(t,2)==123);
        else assert(lua_rawequal(t,2,3));
        assert(!strcmp(lua_tostring(t,3),"not enough memory"));
        lua_Debug failed;
        assert(lua_getstack(t,0,&failed));
        assert(lua_getlocal(t,&failed,2) && lua_rawequal(t,2,-1));
        lua_pop(t,1);
        lua_pushinteger(t,321);
        assert(lua_setlocal(t,&failed,2) && lua_tointeger(t,2)==321);
        assert(lua_getlocal(t,&failed,2) && lua_tointeger(t,-1)==321);
        lua_pop(t,1);
        n=88;
        lua_pushinteger(t,45);
        assert(lua_resume(t,L,1,&n)==LUA_ERRRUN && n==88);
        assert(lua_status(t)==status && lua_gettop(t)==4);
        assert(!strcmp(lua_tostring(t,-1),"cannot resume dead coroutine"));
        assert(lua_closethread(t,L)==status && lua_status(t)==LUA_OK);
        assert(lua_gettop(t)==1);
        assert(!strcmp(lua_tostring(t,1),mode==2
            ? "cannot resume dead coroutine" : "not enough memory"));
        assert(lua_closethread(t,L)==LUA_OK && !lua_gettop(t));
        lua_pop(L,1);
    }
    /* A host can drive and reset the main thread at its base frame. */
    int n=0;
    lua_pushcfunction(L,denied_in_thread);
    assert(lua_resume(L,NULL,0,&n)==LUA_ERRMEM);
    ledger->reject=0;
    assert(n==2 && lua_status(L)==LUA_ERRMEM);
    assert(lua_closethread(L,NULL)==LUA_ERRMEM && lua_status(L)==LUA_OK);
    assert(lua_gettop(L)==1 && !strcmp(lua_tostring(L,1),"not enough memory"));
    lua_pop(L,1);
    lua_pushinteger(L,43);
    lua_pushcfunction(L,return_number);
    assert(lua_resume(L,NULL,0,&n)==LUA_OK && n==2);
    assert(lua_tointeger(L,1)==43 && lua_tointeger(L,2)==99);
    assert(lua_closethread(L,NULL)==LUA_OK && !lua_gettop(L));
}

static int fail_external(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    Ledger *strings = lua_touserdata(L, 1);
    char *s = tracked_alloc(strings, NULL, 0, 101);
    assert(s);
    memset(s, 0, 101);
    ((Ledger *)ud)->reject = 1;
    lua_pushexternalstring(L, s, 100, tracked_alloc, strings);
    return 1;
}

static const char *fail_reader(lua_State *L, void *ud, size_t *len) {
    assert(!lua_isyieldable(L));
    int *step = ud;
    if ((*step)++ == 0) {
        *len = 7;
        return "return ";
    }
    lua_pushliteral(L, "temporary");
    lua_pushliteral(L, "reader failed");
    lua_error(L);
    return NULL;
}

static int resume_owned(lua_State *L, int status, lua_KContext ctx) {
    assert(status == LUA_YIELD && ctx == 19);
    lua_pushinteger(L, ctx);
    return 1;
}

static int suspend_owned(lua_State *L) {
    int step = 0;
    assert(lua_isyieldable(L));
    assert(lua_load(L, fail_reader, &step, "=reader", "t") == LUA_ERRRUN);
    lua_pop(L, 1);
    assert(lua_isyieldable(L));
    return lua_yieldk(L, 0, 19, resume_owned);
}

static void suspend_thread(lua_State *L, lua_State *t) {
    int count = -1;
    lua_pushcfunction(t, suspend_owned);
    assert(lua_resume(t, L, 0, &count) == LUA_YIELD && count == 0);
}

static int revived;
static int revive_userdata(lua_State *L) {
    ++revived;
    lua_pushvalue(L, 1);
    lua_rawsetp(L, LUA_REGISTRYINDEX, &revived);
    return 0;
}

static void allocation_lifetimes(lua_State *L, Ledger *state) {
    Ledger strings = {0};
    char *a = tracked_alloc(&strings, NULL, 0, 4);
    char *b = tracked_alloc(&strings, NULL, 0, 4);
    assert(a && b);
    memcpy(a, "a\0b", 4);
    memcpy(b, a, 4);
    lua_pushexternalstring(L, a, 3, tracked_alloc, &strings);
    lua_pushexternalstring(L, b, 3, tracked_alloc, &strings);
    assert(lua_rawequal(L, 1, 2));
    assert(lua_tostring(L, 1) == a && lua_tostring(L, 2) == b);
    const char *plain = lua_pushlstring(L, a, 3);
    assert(plain != a && plain != b);
    lua_pop(L, 2);
    lua_gc(L, LUA_GCCOLLECT);
    assert(strings.live == 1 && lua_tostring(L, 1) == a);
    size_t baseline = state->userdata;
    unsigned *object = lua_newuserdatauv(L, sizeof(*object), 1);
    *object = 1234;
    lua_pushvalue(L, 1);
    assert(lua_setiuservalue(L, 2, 1));
    lua_newtable(L);
    lua_pushcfunction(L, revive_userdata);
    lua_setfield(L, -2, "__gc");
    lua_setmetatable(L, 2);
    lua_settop(L, 0);
    lua_gc(L, LUA_GCCOLLECT);
    lua_gc(L, LUA_GCCOLLECT);
    assert(revived == 1 && state->userdata == baseline+1 && strings.live == 1);
    lua_rawgetp(L, LUA_REGISTRYINDEX, &revived);
    assert(lua_touserdata(L, 1) == object && *object == 1234);
    assert(lua_getiuservalue(L, 1, 1) == LUA_TSTRING && lua_tostring(L, 2) == a);
    lua_settop(L, 0);
    lua_pushnil(L);
    lua_rawsetp(L, LUA_REGISTRYINDEX, &revived);
    lua_gc(L, LUA_GCCOLLECT);
    assert(revived == 1 && state->userdata == baseline && !strings.live);
    for (int i=0; i<4; ++i) {
        lua_newuserdatauv(L, 32, 0);
        lua_pop(L, 1);
        lua_gc(L, LUA_GCCOLLECT);
        assert(state->userdata == baseline);
    }
}

static int oversized_userdata(lua_State *L) {
    lua_newuserdatauv(L, (size_t)LUA_MAXINTEGER, 1);
    return 1;
}

static int many_user_values(lua_State *L) {
    lua_newuserdatauv(L, 1, 512);
    return 1;
}

static int emergency_finalized;
static int count_emergency_finalizer(lua_State *L) {
    (void)L;
    ++emergency_finalized;
    return 0;
}

/* A retry can reclaim the unreferenced plain object. Emergency GC must
 * leave the other unreachable object pending for normal finalization. */
static void emergency_quota(lua_State *L, Ledger *state) {
    lua_gc(L,LUA_GCCOLLECT);
    lua_gc(L,LUA_GCSTOP);
    size_t before=state->userdata;
    emergency_finalized=0;
    lua_newuserdatauv(L,16,0);
    lua_pop(L,1);
    lua_newuserdatauv(L,17,0);
    lua_newtable(L);
    lua_pushcfunction(L,count_emergency_finalizer);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);
    state->userdata_limit=before+2;
    size_t calls=state->userdata_calls;
    assert(lua_newuserdatauv(L,18,0));
    state->userdata_limit=0;
    assert(state->userdata_calls==calls+2);
    assert(!emergency_finalized && state->userdata==before+2);
    assert(!lua_gc(L,LUA_GCISRUNNING));
    lua_pop(L,1);
    lua_gc(L,LUA_GCRESTART);
    lua_gc(L,LUA_GCCOLLECT);
    assert(emergency_finalized==1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(state->userdata==before);
}

static void emergency_retry(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    emergency_finalized=0;
    lua_gc(L,LUA_GCCOLLECT);
    lua_gc(L,LUA_GCSTOP);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,count_emergency_finalizer);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);
    unsigned *rooted=lua_newuserdatauv(L,sizeof(*rooted),0);
    *rooted=71;
    lua_newuserdatauv(L,41,0);
    lua_pop(L,1);
    state->userdata_limit=state->userdata;
    size_t before=state->userdata_calls;
    lua_newuserdatauv(L,73,0);
    assert(state->userdata_calls==before+2);
    assert(state->userdata==state->userdata_limit);
    state->userdata_limit=0;
    assert(lua_touserdata(L,1)==rooted && *rooted==71);
    assert(!emergency_finalized);
    lua_settop(L,0);
    lua_gc(L,LUA_GCRESTART);
    lua_gc(L,LUA_GCCOLLECT);
    assert(emergency_finalized==1);
}

static void userdata_quota(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    typedef union { LUAI_MAXALIGN; } Alignment;
    for (int slots=0; slots<=2; ++slots) {
        size_t calls=state->userdata_calls;
        size_t len=slots ? 17 : 0;
        state->fail_userdata_once=1;
        void *data=lua_newuserdatauv(L, len, slots);
        assert(data && data==lua_touserdata(L,-1));
        assert(state->userdata_calls==calls+2);
        assert((uintptr_t)data % _Alignof(Alignment)==0);
        if (sizeof(void *)==8 && _Alignof(Alignment)==16) {
            size_t prefix=slots ? 48+16*(size_t)slots : 32;
            assert(state->userdata_bytes==prefix+len);
        }
        assert(lua_rawlen(L,-1)==len);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
    }
    lua_pushcfunction(L,many_user_values);
    state->limit=4096;
    int status=lua_pcall(L,0,1,0);
    state->limit=0;
    assert(status==LUA_ERRMEM);
    lua_pop(L,1);
    lua_pushcfunction(L,oversized_userdata);
    assert(lua_pcall(L,0,1,0)==LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L,-1),"memory allocation error: block too big"));
    lua_pop(L,1);
}

static int resume_slots(lua_State *L, int status, lua_KContext ctx) {
    (void)ctx;
    assert(status == LUA_YIELD && lua_gettop(L) == 2);
    assert(*(unsigned *)lua_touserdata(L, 1) == 59);
    assert(!strcmp(lua_tostring(L, 2), "pinned"));
    return 2;
}

static int yield_slots(lua_State *L) {
    return lua_yieldk(L, 0, 0, resume_slots);
}

static void unreachable_threads(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    lua_gc(L, LUA_GCCOLLECT);
    size_t threads = state->threads, objects = state->userdata;
    for (int suspended=0; suspended<2; ++suspended) {
        lua_State *t = lua_newthread(L);
        if (suspended) lua_pushcfunction(t, yield_slots);
        assert(lua_newuserdatauv(t, 13, 0));
        if (suspended) {
            int n = -1;
            assert(lua_resume(t, L, 1, &n) == LUA_YIELD && n == 0);
        }
        lua_rawsetp(L, LUA_REGISTRYINDEX, state);
        lua_gc(L, LUA_GCCOLLECT);
        assert(state->threads == threads + 1 && state->userdata == objects + 1);
        lua_rawgetp(L, LUA_REGISTRYINDEX, state);
        assert(lua_tothread(L, -1) == t);
        lua_pop(L, 1);
        lua_pushnil(L);
        lua_rawsetp(L, LUA_REGISTRYINDEX, state);
        lua_gc(L, LUA_GCCOLLECT);
        lua_gc(L, LUA_GCCOLLECT);
        assert(state->threads == threads && state->userdata == objects);
    }
}

static void thread_lifetimes(lua_State *L, Ledger *state) {
    Ledger strings = {0};
    size_t baseline = state->userdata;
    for (int cancel=0; cancel<=1; ++cancel) {
        lua_State *t = lua_newthread(L);
        lua_pushcfunction(t, yield_slots);
        unsigned *object = lua_newuserdatauv(t, sizeof(*object), 0);
        *object = 59;
        char *text = tracked_alloc(&strings, NULL, 0, 7);
        assert(text);
        memcpy(text, "pinned", 7);
        lua_pushexternalstring(t, text, 6, tracked_alloc, &strings);
        lua_gc(L, LUA_GCCOLLECT);
        lua_gc(t, LUA_GCCOLLECT);
        assert(strings.live && state->userdata == baseline+1);
        assert(lua_touserdata(t, 2) == object && lua_tostring(t, 3) == text);
        int count = -1;
        assert(lua_resume(t, L, 2, &count) == LUA_YIELD && !count);
        for (int i=0; i<3; ++i) lua_gc(L, LUA_GCCOLLECT);
        assert(strings.live && state->userdata == baseline+1);
        if (!cancel) {
            assert(lua_resume(t, L, 0, &count) == LUA_OK && count == 2);
            lua_xmove(t, L, 2);
            lua_gc(L, LUA_GCCOLLECT);
            assert(lua_touserdata(L, -2) == object && lua_tostring(L, -1) == text);
            lua_pop(L, 2);
        }
        assert(lua_closethread(t, L) == LUA_OK);
        lua_gc(L, LUA_GCCOLLECT);
        assert(!strings.live && state->userdata == baseline);
        lua_pop(L, 1);
    }
}

typedef struct { lua_State *closing, *other; Ledger *ledger; } CloseProbe;

static void *close_other_state(void *ud, void *ptr, size_t old, size_t size) {
    CloseProbe *probe = ud;
    assert(ptr && old == 5 && !size && probe->other);
    void *context = NULL;
    assert(lua_getallocf(probe->closing, &context) == tracked_alloc);
    assert(context == probe->ledger);
    lua_close(probe->other);
    probe->other = NULL;
    free(ptr);
    return NULL;
}

typedef struct { int calls; const void *anchor; } LoadProbe;
static const char *anchored_reader(lua_State *L, void *ud, size_t *len) {
    LoadProbe *probe=ud;
    assert(lua_gettop(L)==2 && lua_tointeger(L,1)==79 && lua_istable(L,2));
    if (!probe->calls) probe->anchor=lua_topointer(L,2);
    else lua_gc(L,LUA_GCCOLLECT);
    assert(probe->anchor && probe->anchor==lua_topointer(L,2));
    switch (++probe->calls) {
    case 1: *len=7; return "return ";
    case 2: *len=2; return "42";
    default: *len=0; return NULL;
    }
}

static void load_anchors(lua_State *L, Ledger *state) {
    LoadProbe probe={0};
    state->reject_tag=LUA_TTABLE;
    assert(lua_load(L,anchored_reader,&probe,"=anchor","t")==LUA_ERRMEM);
    assert(!probe.calls && lua_gettop(L)==2 && !strcmp(lua_tostring(L,-1),"not enough memory"));
    lua_pop(L,1);
    assert(luaL_loadstring(L,"return 42")==LUA_ERRMEM);
    state->reject_tag=0;
    lua_pop(L,1);
    state->reject_tag=LUA_TFUNCTION;
    assert(lua_load(L,anchored_reader,&probe,"=anchor","t")==LUA_ERRMEM);
    state->reject_tag=0;
    assert(probe.calls==1 && lua_gettop(L)==2);
    lua_pop(L,1);
    probe=(LoadProbe){0};
    state->reject_tag=LUA_NUMTYPES+1;
    assert(lua_load(L,anchored_reader,&probe,"=anchor","t")==LUA_ERRMEM);
    state->reject_tag=0;
    assert(probe.calls==1 && lua_gettop(L)==2);
    assert(lua_tointeger(L,1)==79 && !strcmp(lua_tostring(L,-1),"not enough memory"));
    lua_pop(L,1);
    probe=(LoadProbe){0};
    assert(lua_load(L,anchored_reader,&probe,"=anchor","t")==LUA_OK);
    if (sizeof(void *)==8) assert(state->function_bytes==40);
    assert(probe.calls==3 && lua_gettop(L)==2 && lua_isfunction(L,2));
    lua_call(L,0,1);
    assert(lua_tointeger(L,2)==42 && lua_tointeger(L,1)==79);
    lua_pop(L,1);
}

static const char *memory_reader(lua_State *L, void *external, size_t *n) {
    static const char message[]="not enough memory";
    *n=0;
    if (external) lua_pushexternalstring(L,message,sizeof(message)-1,NULL,NULL);
    else lua_pushliteral(L,"not enough memory");
    lua_error(L);
    return NULL;
}

static int push_loaded_name(lua_State *L) {
    lua_pushliteral(L,"quartz_loader_identifier");
    return 1;
}

static void load_identifiers(lua_State *L, Ledger *state) {
    static const char source[]="local quartz_loader_identifier=7; return quartz_loader_identifier";
    ConstructorChunk chunk={0};
    for (int binary=0;binary<=1;binary++) {
        const char *input=binary ? chunk.bytes : source;
        size_t len=binary ? chunk.used : sizeof(source)-1;
        lua_gc(L,LUA_GCCOLLECT);
        state->reject_tag=LUA_TSTRING;
        int status=luaL_loadbufferx(L,input,len,"",binary?"b":"t");
        state->reject_tag=0;
        assert(status==LUA_ERRMEM && lua_gettop(L)==1);
        lua_pop(L,1);
        assert(!luaL_loadbufferx(L,input,len,"",binary?"b":"t"));
        lua_gc(L,LUA_GCCOLLECT);
        lua_pushcfunction(L,push_loaded_name);
        state->reject_tag=LUA_TSTRING;
        status=lua_pcall(L,0,1,0);
        state->reject_tag=0;
        assert(status==LUA_OK && !strcmp(lua_tostring(L,-1),"quartz_loader_identifier"));
        lua_pop(L,1);
        if (!binary) assert(!lua_dump(L,save_constructor,&chunk,0));
        lua_pop(L,1);
    }
}

static void load_literals(lua_State *L, Ledger *state) {
    load_identifiers(L,state);
    static const char source[]=
        "return function() return 'abcdefghijklmnopqrstuvwxyz\\0000123456789ABCDEF' end";
    static const char expected[]="abcdefghijklmnopqrstuvwxyz\0000123456789ABCDEF";
    assert(!lua_gettop(L));
    assert(!luaL_loadbufferx(L,source,sizeof(source)-1,"=literal","t"));
    ConstructorChunk chunk={0};
    assert(!lua_dump(L,save_constructor,&chunk,1));
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    for (int binary=0;binary<=1;binary++) {
        const char *input=binary ? chunk.bytes : source;
        size_t len=binary ? chunk.used : sizeof(source)-1;
        state->reject_tag=LUA_TSTRING;
        int status=luaL_loadbufferx(L,input,len,"=literal",binary?"b":"t");
        state->reject_tag=0;
        assert(status==LUA_ERRMEM && lua_gettop(L)==1);
        assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
        lua_pop(L,1);
        assert(!luaL_loadbufferx(L,input,len,"=literal",binary?"b":"t"));
        lua_call(L,0,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_call(L,0,1);
        state->reject=1;
        size_t n;
        const char *result=lua_tolstring(L,-1,&n);
        assert(result && n==sizeof(expected)-1 && !memcmp(result,expected,n));
        state->reject=0;
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
    }
    assert(lua_load(L,memory_reader,NULL,"=reader","t")==LUA_ERRMEM);
    lua_pop(L,1);
    assert(lua_load(L,memory_reader,state,"=reader","t")==LUA_ERRRUN);
    lua_pop(L,1);
}

typedef struct { const ConstructorChunk *chunk; size_t split; int calls; } PrefixReader;

static const char *prefix_reader(lua_State *L,void *ud,size_t *n) {
    (void)L;
    PrefixReader *r=ud;
    if (++r->calls==1) {
        *n=r->split;
        return r->chunk->bytes;
    }
    if (r->calls==2) {
        *n=r->chunk->used-r->split;
        return r->chunk->bytes+r->split;
    }
    *n=0;
    return NULL;
}

static int guest_binary_reader(lua_State *L) {
    PrefixReader *r=lua_touserdata(L,lua_upvalueindex(1));
    if (r->calls==1) lua_gc(L,LUA_GCCOLLECT);
    size_t n;
    const char *part=prefix_reader(L,r,&n);
    if (!part) return 0;
    lua_pushlstring(L,part,n);
    return 1;
}

static void binary_closure_quota(lua_State *L,Ledger *state) {
    ConstructorChunk chunk={0};
    assert(!luaL_loadstring(L,"return function() return 17 end"));
    lua_call(L,0,1);
    assert(!lua_dump(L,save_constructor,&chunk,0));
    lua_pop(L,1);
    assert(chunk.used>41 && chunk.bytes[40]==0);
    const int tags[]={LUA_TFUNCTION,LUA_NUMTYPES+1};
    for (int fixed=0;fixed<=1;fixed++) {
        const char *mode=fixed ? "B" : "b";
        for (size_t split=40;split<=41;split++) {
            for (size_t i=0;i<sizeof(tags)/sizeof(*tags);i++) {
                PrefixReader r={&chunk,split,0};
                state->reject_tag=tags[i];
                int status=lua_load(L,prefix_reader,&r,"=quota",mode);
                state->reject_tag=0;
                assert(status==LUA_ERRMEM && r.calls==(split==40 ? 2 : 1));
                assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
                if (sizeof(void *)==8) assert(state->function_bytes==32);
                lua_pop(L,1);
            }
            PrefixReader r={&chunk,split,0};
            assert(lua_load(L,prefix_reader,&r,"=quota",mode)==LUA_OK);
            assert(r.calls==2 && lua_pcall(L,0,1,0)==LUA_OK);
            assert(lua_tointeger(L,-1)==17);
            lua_pop(L,1);
        }
    }
    chunk.bytes[1]='?';
    state->reject_tag=LUA_TFUNCTION;
    int status=luaL_loadbufferx(L,chunk.bytes,chunk.used,"=quota","b");
    state->reject_tag=0;
    assert(status==LUA_ERRSYNTAX);
    lua_pop(L,1);
}

static void load_quotas(lua_State *L, Ledger *state) {
    binary_closure_quota(L,state);
    assert(lua_gettop(L)==0);
    lua_pushinteger(L,79);
    load_anchors(L,state);
    const char source[]="return 57";
    const char name[]="=chunk with a long name used only for denial and recovery";
    state->reject=1;
    assert(luaL_loadbufferx(L,source,sizeof(source)-1,name,"t")==LUA_ERRMEM);
    assert(lua_gettop(L)==2 && lua_tointeger(L,1)==79);
    assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
    lua_pop(L,1);
    state->reject=0;
    assert(!luaL_loadbufferx(L,source,sizeof(source)-1,NULL,"t"));
    state->reject=1;
    const void *fn=lua_topointer(L,-1);
    assert(fn && lua_topointer(L,-1)==fn);
    assert(luaL_loadbufferx(L,source,sizeof(source)-1,NULL,"t")==LUA_ERRMEM);
    assert(lua_gettop(L)==3 && lua_topointer(L,-2)==fn);
    state->reject=0;
    lua_pop(L,1);
    lua_call(L,0,1);
    assert(lua_tointeger(L,2)==57 && lua_tointeger(L,1)==79);
    lua_settop(L,0);
    assert(luaL_loadbufferx(L,source,sizeof(source)-1,"","")==LUA_ERRSYNTAX);
    lua_pop(L,1);
    const char message[]="function (";
    assert(luaL_loadbufferx(L,message,sizeof(message)-1,"=framed","t")==LUA_ERRSYNTAX);
    assert(strstr(lua_tostring(L,-1),"framed"));
    lua_pop(L,1);
    assert(luaL_loadstring(L,LUA_SIGNATURE)==LUA_ERRSYNTAX);
    assert(strstr(lua_tostring(L,-1),"binary chunk"));
    lua_pop(L,1);
}

static void library_quotas(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    luaL_requiref(L,LUA_TABLIBNAME,luaopen_table,1);
    lua_getfield(L,1,"create");
    lua_pushinteger(L,4096);
    lua_pushinteger(L,129);
    state->denied=0;
    state->limit=HASH_BYTES;
    int status=lua_pcall(L,2,1,0);
    state->limit=0;
    assert(status==LUA_ERRMEM && state->denied==ARRAY_BYTES);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!state->hashes && !state->arrays);
    for (int pack=0; pack<=1; ++pack) {
        lua_getfield(L,1,pack ? "pack" : "create");
        lua_pushinteger(L,4096);
        lua_pushinteger(L,129);
        assert(lua_pcall(L,2,1,0)==LUA_OK);
        state->reject=1;
        const void *id=lua_topointer(L,2);
        state->reject=0;
        assert(id && lua_topointer(L,2)==id);
        if (pack) {
            assert(lua_rawlen(L,2)==2);
            lua_getfield(L,2,"n");
            assert(lua_tointeger(L,3)==2);
            lua_pop(L,1);
        } else assert(state->hashes==1 && state->arrays==1);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!state->hashes && !state->arrays);
    }
    lua_pop(L,1);
}

static void weak_table_retry(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    lua_gc(L,LUA_GCSTOP);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushliteral(L,"v");
    lua_setfield(L,-2,"__mode");
    lua_setmetatable(L,1);
    lua_createtable(L,4096,129);
    lua_rawseti(L,1,1);
    assert(state->hashes==1 && state->arrays==1);
    state->denied=0;
    state->single_hash=1;
    lua_createtable(L,4096,129);
    state->single_hash=0;
    assert(state->denied==HASH_BYTES);
    assert(state->hashes==1 && state->arrays==1);
    assert(lua_rawgeti(L,1,1)==LUA_TNIL);
    lua_pop(L,1);
    const void *address=lua_topointer(L,2);
    lua_pushinteger(L,52);
    lua_rawseti(L,2,4096);
    lua_gc(L,LUA_GCRESTART);
    lua_gc(L,LUA_GCCOLLECT);
    assert(address && address==lua_topointer(L,2));
    assert(lua_rawgeti(L,2,4096)==LUA_TNUMBER && lua_tointeger(L,-1)==52);
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!state->arrays && !state->hashes);
}

static int make_child(lua_State *L) {
    lua_newthread(L);
    return 1;
}

static void child_pressure(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,luaL_makeseed(NULL));
    assert(L);
    for (int stage=1; stage<=2; ++stage) {
        lua_gc(L,LUA_GCSTOP);
        lua_newuserdatauv(L,17,0);
        lua_pop(L,1);
        assert(state.userdata==1);
        state.denied=0;
        state.child_pressure=stage;
        lua_State *t=lua_newthread(L);
        state.child_pressure=0;
        assert(t && t==lua_tothread(L,-1) && !lua_gettop(t));
        assert(state.denied==1 && !state.userdata && !lua_gc(L,LUA_GCISRUNNING));
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
    }
    lua_close(L);
    assert(!state.live);
}

static void result_stack_slots(void) {
    static const char *const module[]={"string","utf8","table","utf8","utf8"};
    static const char *const method[]={"byte","codepoint","unpack","codepoint","codepoint"};
    for (int mode=0;mode<5;mode++) for (int refuse=0;refuse<2;refuse++) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK|LUA_UTF8LIBK|LUA_TABLIBK,0);
        for (int size=34;size<=100;size+=size==35 ? 65 : 1) {
            lua_State *t=lua_newthread(L);
            lua_getglobal(t,module[mode]);lua_getfield(t,-1,method[mode]);lua_remove(t,-2);
            if (mode==2) lua_newtable(t);
            else {
                char bytes[100];
                for (int i=0;i<100;i++) bytes[i]=mode==3 ? (i%2 ? '\xa0' : '\xc2') : 'x';
                if (mode==4) bytes[0]='\xff';
                lua_pushlstring(t,bytes,sizeof(bytes));
            }
            lua_pushinteger(t,1);lua_pushinteger(t,size);
            state.watch_stack=720;state.resized=0;
            state.limit=refuse ? 720 : 0;state.denied=0;
            int n,status=lua_resume(t,L,3,&n);
            size_t expected=size==34 ? 0 : size==35 ? 1040 : 1760;
            assert(state.resized==expected && state.denied==(refuse ? expected : 0));
            state.limit=state.watch_stack=0;
            int blocked=refuse && expected;
            if (blocked || mode==4) {
                const char *message=!blocked ? "invalid UTF-8 code" :
                    mode==2 ? "too many results to unpack" : "stack overflow (string slice too long)";
                assert(status==LUA_ERRRUN && n==5 && lua_gettop(t)==5);
                assert(lua_type(t,1)==(mode==2 ? LUA_TTABLE : LUA_TSTRING));
                assert(lua_tointeger(t,2)==1 && lua_tointeger(t,3)==size);
                assert(!strcmp(lua_tostring(t,4),message) && lua_rawequal(t,4,5));
            } else {
                assert(status==LUA_OK && n==(mode==3 ? (size+1)/2 : size));
                if (mode==2) assert(lua_isnil(t,n));
                else assert(lua_tointeger(t,n)==(mode==3 ? 160 : 'x'));
            }
            assert(lua_closethread(t,L)==status);
            lua_pop(L,1);
        }
        lua_close(L);assert(!state.live);
    }
}

static void stack_quotas(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    lua_gc(L,LUA_GCCOLLECT);
    size_t threads=state->threads;
    lua_pushcfunction(L,make_child);
    state->reject_initial_stack=1;
    int status=lua_pcall(L,0,1,0);
    state->reject_initial_stack=0;
    assert(status==LUA_ERRMEM);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(state->threads==threads);

    lua_State *t=lua_newthread(L);
    state->fail_growth_once=1;
    assert(!lua_checkstack(t,4096));
    assert(!state->fail_growth_once);
    lua_pushinteger(t,31);
    state->reject=1;
    assert(lua_checkstack(t,1));
    assert(!lua_checkstack(t,4096));
    assert(!lua_checkstack(t,1000000));
    assert(lua_gettop(t)==1 && lua_tointeger(t,1)==31);
    state->reject=0;
    assert(lua_checkstack(t,4096));
    state->reject=1;
    assert(lua_checkstack(t,4095));
    assert(!lua_checkstack(t,8192));
    state->reject=0;
    assert(lua_gettop(t)==1 && lua_tointeger(t,1)==31);
    assert(lua_checkstack(t,8192));
    state->reject=1;
    assert(!lua_closethread(t,L));
    assert(lua_checkstack(t,4096));
    state->reject=0;
    assert(!lua_closethread(t,L));
    state->reject=1;
    assert(lua_checkstack(t,LUA_MINSTACK-1));
    assert(!lua_checkstack(t,LUA_MINSTACK));
    assert(!lua_checkstack(t,8192));
    state->reject=0;
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
}

static int check_snapshot(lua_State *L) {
    const unsigned char *space = lua_getextraspace(L);
    for (size_t i=0; i<LUA_EXTRASPACE; ++i) assert(space[i] == 0x3a);
    return 0;
}

static int redirect_running_wrapper(lua_State *L) {
    lua_getglobal(L,"redirect");
    lua_getglobal(L,"replacement");
    assert(lua_setupvalue(L,-2,1));
    lua_pop(L,1);
    lua_pushnil(L);
    lua_setglobal(L,"replacement");
    lua_gc(L,LUA_GCCOLLECT);
    lua_getglobal(L,"seen");
    assert(lua_rawgeti(L,-1,1)==LUA_TTHREAD && lua_tothread(L,-1)==L);
    assert(lua_rawgeti(L,-2,2)==LUA_TTHREAD && lua_tothread(L,-1)!=L);
    lua_pushinteger(L,11);
    return 1;
}

static void wrapper_roots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_COLIBK,0);
    lua_pushcfunction(L,redirect_running_wrapper);
    lua_setglobal(L,"rebind");
    assert(!luaL_dostring(L,
        "redirect=coroutine.wrap(rebind); "
        "replacement=coroutine.create(function() return 22 end); "
        "seen=setmetatable({[2]=replacement},{__mode='v'})"));
    lua_getglobal(L,"seen");
    lua_getglobal(L,"redirect");
    assert(lua_getupvalue(L,-1,1));
    lua_rawseti(L,-3,1);
    lua_pop(L,2);
    assert(!luaL_dostring(L,"assert(redirect()==11)"));
    lua_gc(L,LUA_GCCOLLECT);
    lua_gc(L,LUA_GCCOLLECT);
    assert(!luaL_dostring(L,"assert(seen[1]==nil and seen[2]); assert(redirect()==22)"));
    lua_close(L);
}

static void lua_thread_handles(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    luaL_requiref(L, LUA_COLIBNAME, luaopen_coroutine, 1);
    lua_gc(L, LUA_GCCOLLECT);
    size_t baseline = state->threads;
    for (int wrap=0; wrap<=1; ++wrap) {
        const char *name = wrap ? "wrap" : "create";
        lua_getfield(L, 1, name);
        lua_pushcfunction(L, check_snapshot);
        state->reject_threads = 1;
        int status = lua_pcall(L, 1, 1, 0);
        state->reject_threads = 0;
        assert(status == LUA_ERRMEM && state->threads == baseline);
        lua_pop(L, 1);

        if (wrap) {
            /* Refuse the C closure after creating its captured thread.
             * A failed publication must not keep the thread alive. */
            lua_getfield(L, 1, name);
            lua_pushcfunction(L, check_snapshot);
            state->function_bytes = 0;
            state->reject_tag = LUA_TFUNCTION;
            status = lua_pcall(L, 1, 1, 0);
            state->reject_tag = 0;
            assert(status == LUA_ERRMEM && lua_gettop(L) == 2);
            assert(!strcmp(lua_tostring(L, -1), "not enough memory"));
            if (sizeof(void *) == 8) assert(state->function_bytes == 32+16);
            lua_pop(L, 1);
            lua_gc(L, LUA_GCCOLLECT);
            lua_gc(L, LUA_GCCOLLECT);
            assert(state->threads == baseline);
        }

        memset(lua_getextraspace(L), 0x3a, LUA_EXTRASPACE);
        lua_getfield(L, 1, name);
        lua_pushcfunction(L, check_snapshot);
        assert(lua_pcall(L, 1, 1, 0) == LUA_OK);
        memset(lua_getextraspace(L), 0x7c, LUA_EXTRASPACE);
        assert(state->threads == baseline+1);
        if (wrap) {
            assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
        } else {
            lua_State *t = lua_tothread(L, -1);
            assert(t && t != L);
            check_snapshot(t);
            lua_pop(L, 1);
        }
        lua_gc(L, LUA_GCCOLLECT);
        lua_gc(L, LUA_GCCOLLECT);
        assert(state->threads == baseline);
    }
    lua_pop(L, 1);
}

/* Lua does not prescribe a native library's hash traversal order. Save
 * the next pair, delete the cursor, and verify that traversal resumes
 * at that same pair. Reviving the existing slot must not grow the table. */
static int native_cursor(lua_State *L) {
    int count = 0;
    lua_pushnil(L);
    while (lua_next(L,1)) {
        ++count;
        assert(count <= 128 && lua_type(L,2)==LUA_TSTRING);
        lua_pushvalue(L,2);
        int more = lua_next(L,1);
        lua_pushvalue(L,2);
        lua_pushnil(L);
        lua_rawset(L,1);
        lua_pushvalue(L,2);
        assert(lua_next(L,1)==more);
        if (more) {
            assert(lua_rawequal(L,4,6) && lua_rawequal(L,5,7));
            lua_pop(L,2);
        }
        lua_pushvalue(L,2);
        lua_pushvalue(L,3);
        lua_rawset(L,1);
        lua_pushvalue(L,2);
        lua_rawget(L,1);
        assert(lua_rawequal(L,3,-1));
        lua_settop(L,2);
    }
    assert(count > 1 && lua_gettop(L)==1);
    return 0;
}

static void native_cursor_quota(void) {
    Ledger state = {0};
    lua_State *L = lua_newstate(tracked_alloc,&state,73);
    assert(L);
    const lua_CFunction openers[] = {
        luaopen_math, luaopen_string, luaopen_utf8, luaopen_table,
        luaopen_debug, luaopen_coroutine, luaopen_io, luaopen_package
    };
    for (size_t i=0; i<sizeof(openers)/sizeof(*openers); ++i) {
        lua_pushcfunction(L,openers[i]);
        lua_call(L,0,1);
        for (int reject=0; reject<=1; ++reject) {
            lua_pushcfunction(L,native_cursor);
            lua_pushvalue(L,1);
            state.reject=reject;
            assert(lua_pcall(L,1,0,0)==LUA_OK);
            state.reject=0;
        }
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
    }
    lua_close(L);
    assert(!state.live);
}

#include "library_test.inc"

static int reset_alias(lua_State *L) {
    lua_State *alias=L;
    lua_closethread(L,alias);
    abort(); /* The close unwinds to the resume boundary. */
}

static void self_stack_counts(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child) {
        for (int grow=0;grow<2;++grow) {
            for (int refuse=0;refuse<2;++refuse) {
                Ledger state={0};
                lua_State *L=lua_newstate(tracked_alloc,&state,1);
                assert(L);
                lua_gc(L,LUA_GCSTOP);
                lua_State *t=child ? lua_newthread(L) : L;
                lua_State *from=child ? L : NULL;
                size_t before=reported_bytes(L);
                if (grow) assert(lua_checkstack(t,400));
                size_t initial=reported_bytes(L);
                state.watch_stack=grow ? (401+5)*16 : 720;
                state.refuse_shrink=refuse;
                lua_pushcfunction(t,reset_alias);
                int n=-1;
                assert(lua_resume(t,from,0,&n)==LUA_OK && n==0);
                assert(lua_status(t)==LUA_OK && !lua_gettop(t));
                assert(state.resized==416);
                assert(reported_bytes(L)==(refuse ? initial : before-304)+64);
                state.refuse_shrink=0;
                assert(lua_closethread(t,from)==LUA_OK);
                assert(reported_bytes(L)==before-304+64);
                lua_close(L);
                assert(!state.live);
            }
        }
    }
}

static int fail_alias_close(lua_State *L) {
    lua_pushinteger(L,79);
    return lua_error(L);
}

static int close_alias_argument(lua_State *L) {
    lua_toclose(L,1);
    return reset_alias(L);
}

static void self_stack_errors(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child) {
        Ledger state={0};
        lua_State *L=lua_newstate(tracked_alloc,&state,1);
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        lua_State *t=child ? lua_newthread(L) : L;
        lua_State *from=child ? L : NULL;
        assert(lua_checkstack(t,400));
        lua_pushcfunction(t,close_alias_argument);
        lua_newtable(t);
        lua_newtable(t);
        lua_pushcfunction(t,fail_alias_close);
        lua_setfield(t,-2,"__close");
        lua_setmetatable(t,-2);
        state.watch_stack=(401+5)*16;
        int n=-1;
        assert(lua_resume(t,from,1,&n)==LUA_ERRRUN);
        assert(state.resized==416);
        assert(lua_status(t)==LUA_ERRRUN && n==2 && lua_gettop(t)==2);
        assert(lua_tointeger(t,1)==79 && lua_tointeger(t,2)==79);
        assert(lua_closethread(t,from)==LUA_ERRRUN);
        assert(lua_status(t)==LUA_OK && lua_gettop(t)==1 && lua_tointeger(t,1)==79);
        assert(lua_closethread(t,from)==LUA_OK && !lua_gettop(t));
        lua_close(L);
        assert(!state.live);
    }
}

static int yield_before_reset(lua_State *L) {
    return lua_yield(L,0);
}

static void library_stack_reset(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int mode=0;mode<4;++mode) {
        for (int refuse=0;refuse<2;++refuse) {
            Ledger state={0};
            lua_State *L=lua_newstate(tracked_alloc,&state,1);
            assert(L);
            luaL_openlibs(L);
            lua_gc(L,LUA_GCSTOP);
            lua_State *t=lua_newthread(L);
            assert(lua_checkstack(t,400));
            if (mode) {
                lua_pushcfunction(t,mode==1 ? yield_before_reset :
                                  mode==2 ? fail_alias_close : reset_alias);
                int n=-1;
                int status=lua_resume(t,L,0,&n);
                assert(status==(mode==1 ? LUA_YIELD : mode==2 ? LUA_ERRRUN : LUA_OK));
            }
            lua_getglobal(L,"coroutine");
            lua_getfield(L,-1,"close");
            lua_pushvalue(L,1);
            state.watch_stack=mode==3 ? 416 : (401+5)*16;
            state.refuse_shrink=refuse;
            assert(lua_pcall(L,1,2,0)==LUA_OK);
            assert(state.resized==416);
            assert(lua_status(t)==LUA_OK && !lua_gettop(t));
            assert(lua_toboolean(L,-2)==(mode!=2));
            if (mode==2) assert(lua_tointeger(L,-1)==79);
            state.reject=1;
            assert(lua_checkstack(t,100)==(refuse && mode!=3));
            state.reject=0;
            lua_close(L);
            assert(!state.live);
        }
    }
}

static int checked_entry(lua_State *L) {
    assert(lua_gettop(L)==17);
    return 0;
}

static int enter_child(lua_State *L) {
    lua_pushcfunction(L,checked_entry);
    for (int i=0;i<17;++i) lua_pushinteger(L,i);
    lua_call(L,17,0);
    return 0;
}

static void nested_stack_counts(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int direct=0;direct<2;++direct) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        size_t before=reported_bytes(L);
        lua_pushcfunction(L,enter_child);
        int n=-1;
        int status=direct ? lua_pcall(L,0,0,0) : lua_resume(L,NULL,0,&n);
        assert(status==LUA_OK && lua_gettop(L)==0);
        /* Two function positions plus the base and 17 arguments leave
         * exactly 20 slots, irrespective of how the parent was entered. */
        assert(reported_bytes(L)==before+2*64+320);
        lua_close(L);
    }
}

static void entry_stack_counts(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int direct=0;direct<2;++direct) {
        for (int refuse=0;refuse<2;++refuse) {
            for (int prefix=0;prefix<2;++prefix) {
                Ledger state={0};
                lua_State *L=lua_newstate(tracked_alloc,&state,1);
                assert(L);
                lua_gc(L,LUA_GCSTOP);
                size_t before=reported_bytes(L);
                if (prefix) lua_pushinteger(L,91);
                lua_pushcfunction(L,checked_entry);
                for (int i=0;i<17;++i) lua_pushinteger(L,i);
                int n=-1;
                state.fail_growth_once=refuse;
                int status=direct ? lua_pcall(L,17,0,0) : lua_resume(L,NULL,17,&n);
                assert(state.fail_growth_once==(refuse && !prefix));
                state.fail_growth_once=0;
                /* Exactly 20 spare slots force the 40 to 60 growth.
                 * On refusal the callback has no CallInfo yet. */
                if (refuse && prefix) {
                    assert(status==LUA_ERRMEM && reported_bytes(L)==before);
                    assert(lua_gettop(L)==(direct ? 2 : 20));
                    assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
                    if (!direct) {
                        assert(n==20 && lua_status(L)==LUA_ERRMEM);
                        assert(lua_tocfunction(L,2)==checked_entry);
                        assert(lua_tointeger(L,19)==16);
                    }
                } else {
                    assert(status==LUA_OK && lua_gettop(L)==prefix);
                    assert(reported_bytes(L)==before+64+(prefix ? 320 : 0));
                }
                if (prefix) assert(lua_tointeger(L,1)==91);
                lua_close(L);
                assert(!state.live);
            }
        }
    }
}

static int counted_entry(lua_State *L) {
    (void)L;
    return 0;
}

static int counted_continuation(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==42);
    lua_pushcfunction(L,counted_entry);
    lua_call(L,0,0);
    return 0;
}

static int park_inner(lua_State *L) {
    return lua_yieldk(L,0,42,counted_continuation);
}

static int park_outer(lua_State *L) {
    lua_pushcfunction(L,park_inner);
    lua_callk(L,0,0,42,counted_continuation);
    abort();
}

static void parked_frame_counts(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child) {
        for (int nested=0;nested<2;++nested) {
            for (int mode=0;mode<3;++mode) {
                lua_State *L=luaL_newstate();
                assert(L);
                lua_gc(L,LUA_GCSTOP);
                lua_State *t=child ? lua_newthread(L) : L;
                lua_State *from=child ? L : NULL;
                size_t paused=reported_bytes(L)+(nested ? 128 : 64);
                lua_pushcfunction(t,nested ? park_outer : park_inner);
                int n=-1;
                assert(lua_resume(t,from,0,&n)==LUA_YIELD && n==0);
                assert(reported_bytes(L)==paused);
                if (mode) lua_gc(L,LUA_GCCOLLECT);
                assert(reported_bytes(L)==paused);
                if (mode==2) {
                    /* Cancelling every parked continuation releases both
                     * records for reuse. The stack regrows from 21 to 31. */
                    assert(lua_closethread(t,from)==LUA_OK);
                    lua_pushcfunction(t,counted_entry);
                }
                assert(lua_resume(t,from,0,&n)==LUA_OK && n==0);
                assert(reported_bytes(L)==(mode==2 ? paused-144 : paused+64));
                lua_close(L);
            }
        }
    }
}

static int pause_without_memory(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    ((Ledger *)ud)->reject=1;
    return lua_yieldk(L,0,42,counted_continuation);
}

static void parked_frame_pressure(void) {
    for (int child=0;child<2;++child) {
        Ledger state={0};
        lua_State *L=lua_newstate(tracked_alloc,&state,1);
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        lua_State *t=child ? lua_newthread(L) : L;
        lua_State *from=child ? L : NULL;
        lua_pushcfunction(t,pause_without_memory);
        int n=-1;
        int status=lua_resume(t,from,0,&n);
        assert(state.reject && status==LUA_YIELD && n==0);
        state.reject=0;
        assert(lua_resume(t,from,0,&n)==LUA_OK && n==0);
        lua_close(L);
        assert(state.live==0);
    }
}

static int fail_after_resume(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==42);
    lua_pushcfunction(L,counted_entry);
    lua_call(L,0,0);
    lua_pushinteger(L,99);
    return lua_error(L);
}

static int pause_before_failure(lua_State *L) {
    return lua_yieldk(L,0,42,fail_after_resume);
}

static int catch_resumed_failure(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_ERRRUN && ctx==INT64_MAX && lua_tointeger(L,-1)==99);
    return lua_yieldk(L,1,42,fail_after_resume);
}

static int protect_resumed_call(lua_State *L) {
    lua_pushcfunction(L,pause_before_failure);
    lua_pcallk(L,0,1,0,INT64_MAX,catch_resumed_failure);
    abort();
}

/* A caught error releases the failed callback. An unprotected error
 * keeps it until reset, even across a full collection. */
static void parked_frame_faults(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child) {
        for (int caught=0;caught<2;++caught) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCSTOP);
            lua_State *t=child ? lua_newthread(L) : L;
            lua_State *from=child ? L : NULL;
            size_t before=reported_bytes(L);
            lua_pushcfunction(t,caught ? protect_resumed_call : pause_before_failure);
            int n=-1;
            assert(lua_resume(t,from,0,&n)==LUA_YIELD && n==0);
            lua_gc(L,LUA_GCCOLLECT);
            assert(reported_bytes(L)==before+(caught ? 128 : 64));
            if (caught) {
                assert(lua_resume(t,from,0,&n)==LUA_YIELD && n==1);
                assert(lua_tointeger(t,-1)==99);
                lua_pop(t,1);
                lua_gc(L,LUA_GCCOLLECT);
                assert(reported_bytes(L)==before+128);
            }
            assert(lua_resume(t,from,0,&n)==LUA_ERRRUN && n==2);
            assert(lua_status(t)==LUA_ERRRUN && lua_tointeger(t,-1)==99);
            lua_gc(L,LUA_GCCOLLECT);
            assert(reported_bytes(L)==before+128);
            assert(lua_closethread(t,from)==LUA_ERRRUN);
            assert(lua_status(t)==LUA_OK && lua_tointeger(t,-1)==99);
            lua_gc(L,LUA_GCCOLLECT);
            assert(reported_bytes(L)==before-304+64);
            lua_close(L);
        }
    }
}

static int pause_without_continuation(lua_State *L) {
    lua_pushinteger(L,198);
    lua_pushinteger(L,23);
    return lua_yield(L,1);
}

static int recover_then_pause(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_ERRRUN && ctx==42 && lua_tointeger(L,-1)==99);
    return pause_without_continuation(L);
}

static int protect_then_pause(lua_State *L) {
    lua_pushcfunction(L,pause_before_failure);
    lua_pcallk(L,0,1,0,42,recover_then_pause);
    abort();
}

static int prepare_two_records(lua_State *L) {
    lua_pushcfunction(L,counted_entry);
    lua_call(L,0,0);
    return 0;
}

static int returning_fault, returning_mode, returning_calls;
static const void *returning_object;

static int returning_close_done(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==42);
    ++returning_calls;
    if (returning_fault) {
        lua_pushinteger(L,99);
        return lua_error(L);
    }
    return 0;
}

static int returning_body(lua_State *L);

static int returning_close(lua_State *L) {
    ++returning_calls;
    if (returning_mode==2 && returning_calls==1) return returning_body(L);
    return lua_yieldk(L,0,42,returning_close_done);
}

static int returning_body(lua_State *L) {
    lua_newtable(L);
    returning_object=lua_topointer(L,-1);
    lua_newtable(L);
    lua_pushcfunction(L,returning_close);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    return 0;
}

static int returning_recover(lua_State *L,int status,lua_KContext ctx) {
    assert(status==(returning_fault ? LUA_ERRRUN : LUA_YIELD) && ctx==42);
    if (returning_fault) assert(lua_tointeger(L,-1)==99);
    ++returning_calls;
    return 0;
}

static int returning_protected(lua_State *L) {
    lua_pushcfunction(L,returning_body);
    lua_pcallk(L,0,0,0,42,returning_recover);
    abort();
}

static int close_immediate(lua_State *L) {
    assert(lua_gettop(L)==1 && lua_topointer(L,1)==returning_object);
    ++returning_calls;
    if (returning_fault) {
        lua_pushinteger(L,44);
        return lua_error(L);
    }
    return 0;
}

static int return_immediate(lua_State *L) {
    lua_newtable(L);
    returning_object=lua_topointer(L,-1);
    lua_newtable(L);
    lua_pushcfunction(L,close_immediate);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    lua_pushinteger(L,42);
    return 1;
}

static int reset_kind, reset_visits;
static size_t reset_before;

static int reset_close_record(lua_State *L) {
    ++reset_visits;
    assert(lua_topointer(L,1)==returning_object);
    if (reset_kind==0) {
        assert(lua_gettop(L)==2 && lua_tointeger(L,2)==42);
    } else {
        assert(lua_gettop(L)==1);
    }
    /* The interrupted call's own record is already reusable. */
    assert(reported_bytes(L)==reset_before+184);
    return 0;
}

static int never_resume_reset(lua_State *L,int status,lua_KContext ctx) {
    (void)L;
    (void)status;
    (void)ctx;
    abort();
}

static int stop_for_reset(lua_State *L) {
    lua_newtable(L);
    returning_object=lua_topointer(L,-1);
    lua_newtable(L);
    lua_pushcfunction(L,reset_close_record);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    if (reset_kind==0) {
        lua_pushinteger(L,42);
        return lua_error(L);
    }
    if (reset_kind==1) return lua_yield(L,0);
    return lua_yieldk(L,0,11,never_resume_reset);
}

static void reset_before_close_records(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child)
    for (reset_kind=0;reset_kind<3;++reset_kind) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        lua_State *t=child ? lua_newthread(L) : L;
        lua_State *from=child ? L : NULL;
        reset_before=reported_bytes(L);
        reset_visits=0;
        int n=-1;
        lua_pushcfunction(t,stop_for_reset);
        int status=lua_resume(t,from,0,&n);
        assert(status==(reset_kind ? LUA_YIELD : LUA_ERRRUN));
        assert(n==(reset_kind ? 0 : 3) && !reset_visits);
        assert(reported_bytes(L)==reset_before+184);
        assert(lua_closethread(t,from)==(reset_kind ? LUA_OK : LUA_ERRRUN));
        assert(lua_status(t)==LUA_OK && reset_visits==1);
        if (!reset_kind) assert(lua_tointeger(t,-1)==42);
        assert(reported_bytes(L)==reset_before-120);
        lua_close(L);
    }
}

static int bridge_depth, bridge_caught;
static size_t bridge_base, bridge_bytes;

static int bridge_fail(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==1);
    lua_pushinteger(L,99);
    return lua_error(L);
}

static int bridge_leaf(lua_State *L) {
    lua_pushinteger(L,11);
    return lua_yieldk(L,0,1,bridge_fail);
}

static int bridge_call(lua_State *L) {
    lua_pushinteger(L,22);
    --bridge_depth;
    lua_pushcfunction(L,bridge_depth ? bridge_call : bridge_leaf);
    lua_callk(L,0,0,1,never_resume_reset);
    abort();
}

static int bridge_recover(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_ERRRUN && ctx==1);
    assert(lua_gettop(L)==1 && lua_tointeger(L,1)==99);
    bridge_bytes=reported_bytes(L)-bridge_base;
    ++bridge_caught;
    return lua_yield(L,0);
}

static int bridge_outer(lua_State *L) {
    lua_pushcfunction(L,bridge_call);
    lua_pcallk(L,0,0,0,1,bridge_recover);
    abort();
}

static int peer_chain, peer_protected, peer_steps;

static int recurse_peer(lua_State *L) {
    ++peer_steps;
    lua_pushcfunction(L,recurse_peer);
    lua_call(L,0,0);
    abort();
}

static void check_peer_limit(lua_State *L,int expected) {
    peer_steps=0;
    lua_pushcfunction(L,recurse_peer);
    assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
    assert(peer_steps==expected);
    assert(lua_isstring(L,-1));
    lua_pop(L,1);
}

static int resume_peer_limit(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==42);
    check_peer_limit(L,198);
    return 0;
}

static int start_peer_limit(lua_State *L) {
    check_peer_limit(L,196);
    return lua_yieldk(L,0,42,resume_peer_limit);
}

static int peer_limit_return(lua_State *L,int status,lua_KContext ctx) {
    (void)L;
    assert(status==LUA_YIELD && ctx==42);
    return 0;
}

static int peer_limit_layer(lua_State *L) {
    --peer_chain;
    lua_pushcfunction(L,peer_chain ? peer_limit_layer : start_peer_limit);
    if (peer_protected) lua_pcallk(L,0,0,0,42,peer_limit_return);
    else lua_callk(L,0,0,42,peer_limit_return);
    abort();
}

/* A yieldable pcallk error unwinds every active C caller, even if the
 * callee did not suspend. The outer continuation receives LUA_YIELD. */
static int recovery_outer, recovery_pause, recovery_calls;

static int recovery_error(lua_State *L) {
    lua_pushinteger(L,41);
    return lua_error(L);
}

static int recovery_after(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==42);
    assert(lua_gettop(L)==2 && lua_tointeger(L,1)==10 && lua_tointeger(L,2)==41);
    ++recovery_calls;
    lua_pushinteger(L,42);
    return 1;
}

static int recovery_inner(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_ERRRUN && ctx==41);
    assert(lua_gettop(L)==2 && lua_tointeger(L,1)==10 && lua_tointeger(L,2)==41);
    ++recovery_calls;
    if (recovery_pause) return lua_yieldk(L,0,42,recovery_after);
    lua_pushinteger(L,42);
    return 1;
}

static int recovery_start(lua_State *L) {
    lua_pushinteger(L,10);
    lua_pushcfunction(L,recovery_error);
    lua_pcallk(L,0,1,0,41,recovery_inner);
    abort();
}

static int recovery_done(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==43);
    assert(lua_gettop(L)==2 && lua_tointeger(L,1)==20 && lua_tointeger(L,2)==42);
    ++recovery_calls;
    lua_pushinteger(L,43);
    return 1;
}

static int recovery_chain(lua_State *L) {
    lua_pushinteger(L,20);
    lua_pushcfunction(L,recovery_start);
    if (recovery_outer) lua_pcallk(L,0,1,0,43,recovery_done);
    else lua_callk(L,0,1,43,recovery_done);
    abort();
}

static void immediate_recovery(void) {
    for (recovery_outer=0;recovery_outer<2;++recovery_outer) {
        for (recovery_pause=0;recovery_pause<2;++recovery_pause) {
            lua_State *L=luaL_newstate();
            assert(L);
            int n=-1;
            recovery_calls=0;
            lua_pushcfunction(L,recovery_chain);
            if (recovery_pause) {
                assert(lua_resume(L,NULL,0,&n)==LUA_YIELD && n==0);
                assert(recovery_calls==1);
            }
            assert(lua_resume(L,NULL,0,&n)==LUA_OK && n==1);
            assert(recovery_calls==2+recovery_pause && lua_tointeger(L,-1)==43);
            assert(lua_closethread(L,NULL)==LUA_OK && !lua_gettop(L));
            lua_close(L);
        }
    }
}

static void check_peer_continuations(lua_State *L,int protect) {
    peer_protected=protect;
    lua_State *t=protect ? lua_newthread(L) : L;
    lua_State *from=protect ? L : NULL;
    peer_chain=2;
    lua_pushcfunction(t,peer_limit_layer);
    int n=-1;
    assert(lua_resume(t,from,0,&n)==LUA_YIELD && n==0);
    assert(lua_resume(t,from,0,&n)==LUA_OK && n==0);
}

static int recurse_mixed_peer(lua_State *L) {
    ++peer_steps;
    lua_getglobal(L,"mixed_lua");
    lua_call(L,0,0);
    return 0;
}

static void check_mixed_peer_limit(lua_State *L) {
    int top=lua_gettop(L);
    luaL_openselectedlibs(L,LUA_GLIBK | LUA_STRLIBK | LUA_TABLIBK | LUA_MATHLIBK,0);
    lua_pushcfunction(L,recurse_mixed_peer);
    lua_setglobal(L,"mixed_peer");

    peer_steps=0;
    assert(luaL_dostring(L,"function mixed_lua() mixed_peer() end")==LUA_OK);
    lua_getglobal(L,"mixed_lua");
    assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
    assert(peer_steps==199 && lua_gettop(L)==top+1);
    assert(!strcmp(lua_tostring(L,-1),"C stack overflow"));
    lua_pop(L,1);

    /* A __call redirect is still an ordinary call. Even a chain of
       receivers reaches the same C callback without a native charge. */
    for (int chain=1;chain<=2;++chain) {
        assert(luaL_dostring(L,chain==1 ?
            "local t=setmetatable({},{__call=mixed_peer}); function mixed_lua() t() end" :
            "local a=setmetatable({},{__call=mixed_peer});"
            "local t=setmetatable({},{__call=a}); function mixed_lua() t() end")==LUA_OK);
        peer_steps=0;
        lua_getglobal(L,"mixed_lua");
        assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
        assert(peer_steps==199 && lua_gettop(L)==top+1);
        assert(!strcmp(lua_tostring(L,-1),"C stack overflow"));
        lua_pop(L,1);
    }

    /* A native conversion calls its metamethod via lua_call. It and
       the reentrant host callback spend one native level apiece. */
    const char *conversions[] = {
        "local t=setmetatable({},{__tostring=mixed_peer});"
        "function mixed_lua() tostring(t) end",
        "local t=setmetatable({},{__tostring=mixed_peer});"
        "function mixed_lua() return tostring(t) end",
        "local t=setmetatable({},{__tostring=mixed_peer});"
        "function mixed_lua() print(t) end",
    };
    for (size_t i=0;i<sizeof(conversions)/sizeof(conversions[0]);++i) {
        assert(luaL_dostring(L,conversions[i])==LUA_OK);
        peer_steps=0;
        lua_getglobal(L,"mixed_lua");
        assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
        assert(peer_steps==99 && lua_gettop(L)==top+1);
        assert(!strcmp(lua_tostring(L,-1),"C stack overflow"));
        lua_pop(L,1);
    }

    assert(luaL_dostring(L,
        "local t=setmetatable({},{__tostring=mixed_peer});"
        "function mixed_lua() pcall(tostring,t) end")==LUA_OK);
    peer_steps=0;
    lua_getglobal(L,"mixed_lua");
    assert(lua_pcall(L,0,0,0)==LUA_OK);
    assert(peer_steps==66 && lua_gettop(L)==top);

    peer_steps=0;
    assert(luaL_dostring(L,"function mixed_lua() pcall(mixed_peer) end")==LUA_OK);
    lua_getglobal(L,"mixed_lua");
    assert(lua_pcall(L,0,0,0)==LUA_OK);
    assert(peer_steps==99 && lua_gettop(L)==top);

    const char *library_calls[] = {
        "function mixed_lua() string.gsub('a','.',mixed_peer) end",
        "function mixed_lua() table.sort({2,1},mixed_peer) end",
        "local t=setmetatable({},{__lt=mixed_peer});"
        "function mixed_lua() math.min(t,t) end",
        "local t=setmetatable({},{__index=mixed_peer});"
        "local step=ipairs(t); function mixed_lua() step(t,0) end",
    };
    for (size_t i=0;i<sizeof(library_calls)/sizeof(library_calls[0]);++i) {
        assert(luaL_dostring(L,library_calls[i])==LUA_OK);
        peer_steps=0;
        lua_getglobal(L,"mixed_lua");
        assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
        assert(peer_steps==99 && lua_gettop(L)==top+1);
        assert(!strcmp(lua_tostring(L,-1),"C stack overflow"));
        lua_pop(L,1);
    }

    /* Each reentry crosses the C callback, the library and Lua pcall.
       Only the innermost protection catches the resulting overflow. */
    const char *protected_library_calls[] = {
        "function mixed_lua() check_mixed_result(pcall(string.gsub,'a','.',mixed_peer)) end",
        "function mixed_lua() check_mixed_result(pcall(table.sort,{2,1},mixed_peer)) end",
        "local t=setmetatable({},{__lt=mixed_peer});"
        "function mixed_lua() check_mixed_result(pcall(math.min,t,t)) end",
        "local t=setmetatable({},{__index=mixed_peer});"
        "local step=ipairs(t); function mixed_lua() check_mixed_result(pcall(step,t,0)) end",
        "local t=setmetatable({},{__pairs=mixed_peer});"
        "function mixed_lua() check_mixed_result(pcall(pairs,t)) end",
    };
    assert(luaL_dostring(L,
        "function check_mixed_result(ok,err) "
        "if not ok then assert(err=='C stack overflow',err); mixed_errors=mixed_errors+1 end end"
    )==LUA_OK);
    for (size_t i=0;i<sizeof(protected_library_calls)/sizeof(protected_library_calls[0]);++i) {
        assert(luaL_dostring(L,protected_library_calls[i])==LUA_OK);
        lua_pushinteger(L,0);
        lua_setglobal(L,"mixed_errors");
        peer_steps=0;
        lua_getglobal(L,"mixed_lua");
        assert(lua_pcall(L,0,0,0)==LUA_OK);
        assert(peer_steps==66 && lua_gettop(L)==top);
        lua_getglobal(L,"mixed_errors");
        assert(lua_tointeger(L,-1)==1);
        lua_pop(L,1);
    }

    const char *closure_libraries[] = {
        "string.gsub('a','.',mixed_closure)",
        "string.gsub('a','.',indexed)",
        "table.sort({2,1},mixed_closure)",
        "table.sort({ordered,ordered})",
        "table.sort(sized)",
        "table.concat(indexed,'',1,1)",
        "table.insert(sized,1)",
        "table.move(indexed,1,1,1,{})",
        "table.move({1},1,1,1,assignable)",
        "table.remove(sized)",
        "table.unpack(indexed,1,1)",
        "math.min(ordered,ordered)",
        "math.max(ordered,ordered)",
        "step(indexed,0)",
        "pairs(paired)",
    };
    const char *closure_setup=
        "mixed_entries,mixed_closed,mixed_error_closes,mixed_live,mixed_order,mixed_caught=0,0,0,0,true,-1;"
        "local close_mt={__close=function(self,err)"
        " mixed_order=mixed_order and self.id==mixed_live;"
        " mixed_live=mixed_live-1; mixed_closed=mixed_closed+1;"
        " if err then mixed_error_closes=mixed_error_closes+1 end end};"
        "function mixed_closure()"
        " mixed_entries=mixed_entries+1; mixed_live=mixed_live+1;"
        " local guard <close> = setmetatable({id=mixed_entries},close_mt);"
        " mixed_peer(); return 0 end;"
        "local ordered=setmetatable({},{__lt=mixed_closure});"
        "local indexed=setmetatable({},{__index=mixed_closure});"
        "local sized=setmetatable({},{__len=mixed_closure});"
        "local assignable=setmetatable({},{__newindex=mixed_closure});"
        "local step=ipairs(indexed);"
        "local paired=setmetatable({},{__pairs=mixed_closure});";
    for (int protected=0;protected<2;++protected) {
        for (size_t i=0;i<sizeof(closure_libraries)/sizeof(closure_libraries[0]);++i) {
            char chunk[2048];
            int len=snprintf(chunk,sizeof(chunk),"%s function mixed_lua() %s%s%s end",
                closure_setup,
                protected ? "local ok,err=pcall(function() " : "",
                closure_libraries[i],
                protected ? " end); if not ok then assert(err=='C stack overflow',err);"
                    " assert(mixed_caught==-1); mixed_caught=mixed_live end" : "");
            assert(len>0 && (size_t)len<sizeof(chunk));
            assert(luaL_dostring(L,chunk)==LUA_OK);
            peer_steps=0;
            lua_getglobal(L,"mixed_lua");
            int expected=protected ? 66 : 99;
            int status=lua_pcall(L,0,0,0);
            if (protected) {
                assert(status==LUA_OK);
            } else {
                assert(status==LUA_ERRRUN);
                assert(!strcmp(lua_tostring(L,-1),"C stack overflow"));
                lua_pop(L,1);
            }
            assert(peer_steps==expected);
            const struct { const char *name; int expected; } counters[]={
                {"mixed_entries",expected},
                {"mixed_closed",expected},
                {"mixed_error_closes",protected ? 0 : expected},
                {"mixed_live",0},
                {"mixed_caught",protected ? expected : -1},
            };
            for (size_t j=0;j<sizeof(counters)/sizeof(counters[0]);++j) {
                lua_getglobal(L,counters[j].name);
                assert(lua_isinteger(L,-1) && lua_tointeger(L,-1)==counters[j].expected);
                lua_pop(L,1);
            }
            lua_getglobal(L,"mixed_order");
            assert(lua_isboolean(L,-1) && lua_toboolean(L,-1));
            lua_pop(L,1);
            assert(lua_gettop(L)==top);
        }
    }
}

static lua_CFunction probe_callback, probe_direct;

static const char *depth_reader(lua_State *L,void *ud,size_t *len) {
    (void)ud;
    int top=lua_gettop(L);
    probe_callback(L);
    lua_settop(L,top);
    *len=0;
    return NULL;
}

static int depth_writer(lua_State *L,const void *p,size_t len,void *ud) {
    (void)p;(void)len;(void)ud;
    int top=lua_gettop(L);
    int stop=probe_callback(L);
    lua_settop(L,top);
    return stop;
}

static void depth_warn(void *ud,const char *message,int more) {
    lua_State *L=ud;
    if (more || strcmp(message,"test")) return;
    int top=lua_gettop(L);
    probe_callback(L);
    lua_settop(L,top);
}

static void depth_hook(lua_State *L,lua_Debug *ar) {
    (void)ar;
    int top=lua_gettop(L);
    probe_direct(L);
    lua_settop(L,top);
}

static int depth_host(lua_State *L) {
    const char *op=luaL_checkstring(L,1);
    if (!strcmp(op,"get")) lua_getfield(L,2,"x");
    else if (!strcmp(op,"set")) {
        lua_pushinteger(L,1);
        lua_setfield(L,2,"x");
    } else if (!strcmp(op,"arith")) lua_arith(L,LUA_OPADD);
    else if (!strcmp(op,"compare")) lua_compare(L,2,2,LUA_OPLT);
    else if (!strcmp(op,"len")) lua_len(L,2);
    else if (!strcmp(op,"concat")) lua_concat(L,2);
    else if (!strcmp(op,"close")) {
        lua_toclose(L,2);
        lua_closeslot(L,2);
    } else if (!strcmp(op,"reader")) {
        if (lua_load(L,depth_reader,NULL,"=depth-reader","t")!=LUA_OK) return lua_error(L);
    } else if (!strcmp(op,"writer")) lua_dump(L,depth_writer,NULL,0);
    else if (!strcmp(op,"hook")) {
        lua_sethook(L,depth_hook,LUA_MASKCALL,0);
        lua_call(L,0,0);
    } else abort();
    return 0;
}

/* Each repeating row calls mixed_peer, which reenters Lua through
 * lua_call. Hooks and finalizers suppress nested dispatch of their own
 * kind, so they enter the direct C recursion instead. */
#define MIXED_OBJECT(event) "local t=setmetatable({},{" event "=mixed_peer}); "
static const struct { const char *name, *setup, *body; } callback_depth_cases[] = {
    {"call", "", "mixed_peer()"},
    {"call-metamethod", MIXED_OBJECT("__call"), "t()"},
    {"get-metamethod", MIXED_OBJECT("__index"), "local x=t.x"},
    {"set-metamethod", MIXED_OBJECT("__newindex"), "t.x=1"},
    {"arithmetic-metamethod", MIXED_OBJECT("__add"), "local x=t+t"},
    {"unary-metamethod", MIXED_OBJECT("__unm"), "local x=-t"},
    {"bitwise-metamethod", MIXED_OBJECT("__band"), "local x=t&t"},
    {"length-metamethod", MIXED_OBJECT("__len"), "local x=#t"},
    {"concat-metamethod", MIXED_OBJECT("__concat"), "local x=t..t"},
    {"equal-metamethod", "local m={__eq=mixed_peer}; "
        "local t,u=setmetatable({},m),setmetatable({},m); ", "local x=t==u"},
    {"less-metamethod", MIXED_OBJECT("__lt"), "local x=t<t"},
    {"less-equal-metamethod", MIXED_OBJECT("__le"), "local x=t<=t"},
    {"close-metamethod", MIXED_OBJECT("__close"), "local x <close> = t"},
    {"for-iterator", "", "for x in mixed_peer,nil,nil do end"},
    {"pairs", MIXED_OBJECT("__pairs"), "pairs(t)"},
    {"ipairs", MIXED_OBJECT("__index") "local step=ipairs(t); ", "step(t,0)"},
    {"tostring", MIXED_OBJECT("__tostring"), "tostring(t)"},
    {"print", MIXED_OBJECT("__tostring"), "print(t)"},
    {"format", MIXED_OBJECT("__tostring"), "string.format('%s',t)"},
    {"sort", "", "table.sort({2,1},mixed_peer)"},
    {"sort-order", MIXED_OBJECT("__lt"), "table.sort({t,t})"},
    {"sort-length", MIXED_OBJECT("__len"), "table.sort(t)"},
    {"sort-read", MIXED_OBJECT("__index") "getmetatable(t).__len=function() return 2 end; ",
        "table.sort(t)"},
    {"sequence-length", MIXED_OBJECT("__len"), "table.insert(t,1)"},
    {"sequence-read", MIXED_OBJECT("__index"), "table.unpack(t,1,1)"},
    {"sequence-write", MIXED_OBJECT("__newindex"), "table.move({1},1,1,1,t)"},
    {"sequence-concat", MIXED_OBJECT("__index"), "table.concat(t,'',1,1)"},
    {"gsub", "", "string.gsub('a','.',mixed_peer)"},
    {"gsub-index", MIXED_OBJECT("__index"), "string.gsub('a','.',t)"},
    {"min", MIXED_OBJECT("__lt"), "math.min(t,t)"},
    {"max", MIXED_OBJECT("__lt"), "math.max(t,t)"},
    {"load-reader", "", "local f,e=load(mixed_peer); if not f then error(e,0) end"},
    {"pcall-target", "", "local ok,e=pcall(mixed_peer); if not ok then error(e,0) end"},
    {"require-searcher", "package.searchers={mixed_peer}; ", "require('nested')"},
    {"require-loader", "package.searchers={function() return mixed_peer end}; ",
        "require('nested')"},
    {"api-get", MIXED_OBJECT("__index"), "depth_host('get',t)"},
    {"api-set", MIXED_OBJECT("__newindex"), "depth_host('set',t)"},
    {"api-arithmetic", MIXED_OBJECT("__add"), "depth_host('arith',t,t)"},
    {"api-compare", MIXED_OBJECT("__lt"), "depth_host('compare',t)"},
    {"api-length", MIXED_OBJECT("__len"), "depth_host('len',t)"},
    {"api-concat", MIXED_OBJECT("__concat"), "depth_host('concat',t,t)"},
    {"api-close-slot", MIXED_OBJECT("__close"), "depth_host('close',t)"},
    {"api-reader", "", "depth_host('reader')"},
    {"api-writer", "local function dump() end; ", "depth_host('writer',dump)"},
    {"warning", "", "warn('test')"},
    {"api-hook", "local function trigger() end; ", "depth_host('hook',trigger)"},
    {"lua-hook", "local function trigger() end; ",
        "debug.sethook(depth_direct,'c'); trigger()"},
    {"finalizer", "local msg; local mt={__gc=function() "
        "local ok,e=pcall(depth_direct); if not ok then msg=e end end}; ",
        "local x=setmetatable({},mt); x=nil; collectgarbage(); if msg then error(msg,0) end"},
};
#undef MIXED_OBJECT

static void setup_callback_probes(lua_State *L,lua_CFunction callback,lua_CFunction direct) {
    luaL_openlibs(L);
    probe_callback=callback;
    probe_direct=direct;
    lua_register(L,"mixed_peer",callback);
    lua_register(L,"depth_direct",direct);
    lua_register(L,"depth_host",depth_host);
    lua_setwarnf(L,depth_warn,L);
    lua_gc(L,LUA_GCSTOP);
}

static void push_callback_probe(lua_State *L,size_t row,int binary) {
    char chunk[512];
    int n=snprintf(chunk,sizeof(chunk),"%s function mixed_lua() %s end",
        callback_depth_cases[row].setup,callback_depth_cases[row].body);
    assert(n>0 && (size_t)n<sizeof(chunk));
    assert(luaL_loadbuffer(L,chunk,(size_t)n,"=callback-depth")==LUA_OK);
    if (binary) {
        ConstructorChunk code={0};
        assert(!lua_dump(L,save_constructor,&code,0));
        lua_pop(L,1);
        assert(!luaL_loadbufferx(L,code.bytes,code.used,"=callback-depth","b"));
    }
    lua_call(L,0,0);
    lua_getglobal(L,"mixed_lua");
}

static void check_callback_depths(lua_State *L,const char *only) {
    int top=lua_gettop(L);
    setup_callback_probes(L,recurse_mixed_peer,recurse_peer);
    for (size_t i=0;i<sizeof(callback_depth_cases)/sizeof(callback_depth_cases[0]);++i) {
        const char *name=callback_depth_cases[i].name;
        if (only && strcmp(only,name)) continue;
        push_callback_probe(L,i,0);
        peer_steps=0;
        fprintf(stderr,"callback depth: %s\n",name);
        int status=lua_pcall(L,0,0,0);
        lua_sethook(L,NULL,0,0);
        const char *error=status==LUA_OK ? "(none)" : lua_tostring(L,-1);
        printf("%s: %d %d %s\n",name,status,peer_steps,error ? error : "(non-string)");
        fflush(stdout);
        lua_settop(L,top);
    }
    lua_setwarnf(L,NULL,NULL);
    lua_gc(L,LUA_GCRESTART);
}

typedef struct {
    Ledger ledger;
    const char *name;
    size_t attempts, fail, denied, old, size;
    uintptr_t address;
    int active, retry;
    int calls, finalizers[32], finalized;
} CallbackAlloc;

static void *callback_alloc(void *ud,void *ptr,size_t old,size_t size) {
    CallbackAlloc *a=ud;
    if (a->active && size) {
        if (++a->attempts==a->fail) {
            a->address=(uintptr_t)ptr;
            a->old=old;
            a->size=size;
            a->retry=1;
            ++a->denied;
            return NULL;
        }
        /* The emergency collection can free other blocks before retry. */
        if (a->retry) {
            a->retry=0;
            if (a->address==(uintptr_t)ptr && a->old==old && a->size==size) {
                ++a->denied;
                return NULL;
            }
        }
    }
    return tracked_alloc(&a->ledger,ptr,old,size);
}

static CallbackAlloc *callback_alloc_state(lua_State *L) {
    void *ud;
    assert(lua_getallocf(L,&ud)==callback_alloc);
    return ud;
}

static int callback_alloc_finalize(lua_State *L) {
    CallbackAlloc *a=callback_alloc_state(L);
    assert(a->finalized<(int)(sizeof(a->finalizers)/sizeof(a->finalizers[0])));
    a->finalizers[a->finalized++]=*(int *)lua_touserdata(L,1);
    return 0;
}

static void callback_alloc_object(lua_State *L,int id) {
    int *slot=lua_newuserdatauv(L,sizeof(*slot),0);
    *slot=id;
    luaL_setmetatable(L,"callback-alloc-finalizer");
}

static void print_callback_slots(lua_State *L) {
    putchar('[');
    for (int i=1;i<=lua_gettop(L);++i) {
        if (i>1) putchar(',');
        int type=lua_type(L,i);
        if (lua_isinteger(L,i)) printf("%lld",(long long)lua_tointeger(L,i));
        else if (type==LUA_TBOOLEAN) printf("%s",lua_toboolean(L,i) ? "true" : "false");
        else if (type==LUA_TSTRING) printf("'%s'",lua_tostring(L,i));
        else printf("%s",lua_typename(L,type));
    }
    putchar(']');
}

static void print_callback_finalizers(const CallbackAlloc *a) {
    putchar('[');
    for (int i=0;i<a->finalized;++i) printf("%s%d",i ? "," : "",a->finalizers[i]);
    putchar(']');
}

static int allocate_in_callback(lua_State *L) {
    CallbackAlloc *a=callback_alloc_state(L);
    printf(" enter");
    print_callback_slots(L);
    ++a->calls;
    callback_alloc_object(L,10+a->calls);
    lua_pushliteral(L,"callback allocation requiring a fresh long string");
    lua_createtable(L,2,1);
    lua_gc(L,LUA_GCCOLLECT);
    printf(" leave");
    print_callback_slots(L);
    print_callback_finalizers(a);
    if (!strcmp(a->name,"load-reader")) {
        if (a->calls==1) lua_pushliteral(L,"return 2");
        else lua_pushnil(L);
    } else if (!strcmp(a->name,"for-iterator") && a->calls>1) lua_pushnil(L);
    else if (!strcmp(a->name,"tostring") || !strcmp(a->name,"print") ||
        !strcmp(a->name,"format") || !strcmp(a->name,"sequence-concat")) lua_pushliteral(L,"ok");
    else lua_pushinteger(L,2);
    return 1;
}

static size_t run_callback_alloc_case(size_t row,int binary,size_t fail,int collect) {
    CallbackAlloc a={.name=callback_depth_cases[row].name,.fail=fail};
    lua_State *L=lua_newstate(callback_alloc,&a,42);
    assert(L);
    setup_callback_probes(L,allocate_in_callback,allocate_in_callback);
    assert(luaL_newmetatable(L,"callback-alloc-finalizer"));
    lua_pushcfunction(L,callback_alloc_finalize);
    lua_setfield(L,-2,"__gc");
    lua_pop(L,1);
    lua_pushinteger(L,101);
    callback_alloc_object(L,1);
    callback_alloc_object(L,2);
    callback_alloc_object(L,3);
    lua_pop(L,2);
    push_callback_probe(L,row,binary);
    if (collect) lua_gc(L,LUA_GCCOLLECT);
    printf("%s%s %s #%zu:",a.name,collect ? "-after-gc" : "",binary ? "binary" : "source",fail);
    a.active=1;
    int status=lua_pcall(L,0,LUA_MULTRET,0);
    a.active=0;
    lua_sethook(L,NULL,0,0);
    assert(lua_tointeger(L,1)==101 && lua_isuserdata(L,2));
    printf(" status=%d requests=%zu denied=%zu (%zu,%zu) slots=",status,a.attempts,a.denied,a.old,a.size);
    print_callback_slots(L);
    print_callback_finalizers(&a);
    lua_settop(L,2);
    lua_gc(L,LUA_GCCOLLECT);
    print_callback_finalizers(&a);
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
    print_callback_finalizers(&a);
    lua_gc(L,LUA_GCCOLLECT);
    print_callback_finalizers(&a);
    lua_close(L);
    print_callback_finalizers(&a);
    putchar('\n');
    assert(!a.ledger.live && (!fail || a.denied));
    return a.attempts;
}

static int refuse_in_finalizer(lua_State *L) {
    CallbackAlloc *a=callback_alloc_state(L);
    ++a->finalized;
    a->fail=a->attempts+1;
    lua_newuserdatauv(L,1,0);
    return 0;
}

/* An emergency collection in one finalizer postpones the others to the
 * next collection. Closing the state still runs all of them. */
static void check_interrupted_finalizers(int closing) {
    CallbackAlloc a={0};
    lua_State *L=lua_newstate(callback_alloc,&a,42);
    assert(L && luaL_newmetatable(L,"interrupted"));
    lua_pushcfunction(L,refuse_in_finalizer);
    lua_setfield(L,-2,"__gc");
    for (int i=0;i<3;++i) {
        lua_newuserdatauv(L,1,0);
        luaL_setmetatable(L,"interrupted");
    }
    lua_settop(L,0);
    a.active=1;
    for (int i=1;!closing && i<=3;++i) {
        lua_gc(L,LUA_GCCOLLECT);
        assert(a.finalized==i);
    }
    lua_close(L);
    assert(a.finalized==3 && !a.ledger.live);
}

/* The client data holds the number of records still granted. */
static void *refuse_records(void *ud,void *ptr,size_t old,size_t size) {
    int *granted=ud;
    if (!ptr && size==64 && (!granted || (*granted)--<=0)) return NULL;
    return luaL_alloc(ud,ptr,old,size);
}

static int install_refusal(lua_State *L) {
    lua_setallocf(L,refuse_records,NULL);
    return 0;
}

/* Calls below the deepest earlier one reuse its records, even if the
 * client replaced the allocator after they were acquired. */
static void check_replaced_allocator(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    lua_gc(L,LUA_GCSTOP);
    lua_register(L,"install",install_refusal);
    assert(!luaL_loadstring(L,"local function f(n) if n>0 then return (f(n-1)) end "
        "install(); return math.abs(-7) end return (f(5))"));
    assert(lua_pcall(L,0,1,0)==LUA_OK && lua_tointeger(L,-1)==7);
    lua_close(L);
}

/* Each Lua function acquires its record on entry, even if nothing else
 * in the recursion makes a request. A state that always used this
 * allocator also repeats the call with the records left after the error.
 * A guest pcall does not trim them yet, so its row stays at one call. */
static void print_lua_recursion(void) {
    static const struct { const char *name, *chunk; } cases[]={
        {"plain","function f(n) depth=n if n>0 then return (f(n-1)) end end"},
        {"tail","function f(n) depth=n if n>0 then return f(n-1) end end"},
        {"metamethod","local t; t=setmetatable({},{__index=function(_,n)"
            " depth=n if n>0 then return t[n-1] end end}); function f(n) return t[n] end"},
        {"coroutine","local function g(n) depth=n if n>0 then return (g(n-1)) end end;"
            "local resume,co=coroutine.resume,coroutine.create(g);"
            "function f(n) local ok,e=resume(co,n) if not ok then error(e,0) end end"},
        {"protected","local pcall,error=pcall,error; function f(n) depth=n if n>0 then"
            " local ok,e=pcall(f,n-1) if not ok then"
            " if caught<0 then caught=n end error(e,0) end end end"},
        {"wrapped","local wraps={}; for i=1,9 do wraps[i]=coroutine.wrap(function(n) f(n) end) end;"
            "function f(n) depth=n if n>0 then wraps[n](n-1) end end"},
        {"substitution","local gsub=string.gsub; function f(n) depth=n if n>0 then"
            " gsub('a','a',function() f(n-1) end) end end"},
        {"paired","local m={}; local t=setmetatable({},m); local pairs=pairs;"
            "local k; m.__pairs=function() f(k-1) end;"
            "function f(n) depth=n k=n if n>0 then pairs(t) end end"},
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(cases[0]);++i)
    for (int replaced=0;replaced<2;++replaced)
    for (int records=0;records<=11;++records) {
        int granted=1000;
        lua_State *L=replaced ? luaL_newstate() : lua_newstate(refuse_records,&granted,42);
        assert(L);
        luaL_openlibs(L);
        lua_gc(L,LUA_GCSTOP);
        lua_pushinteger(L,-1);
        lua_setglobal(L,"depth");
        lua_pushinteger(L,-1);
        lua_setglobal(L,"caught");
        assert(!luaL_dostring(L,cases[i].chunk));
        granted=records;
        if (replaced) lua_setallocf(L,refuse_records,&granted);
        printf("%s recursion %d with %d records:",cases[i].name,replaced,records);
        for (int call=0;call<2-(replaced || !strcmp(cases[i].name,"protected"));++call) {
            lua_settop(L,0);
            lua_getglobal(L,"f");
            lua_pushinteger(L,9);
            int status=lua_pcall(L,1,0,0);
            printf(" status=%d %s",status,status ? lua_tostring(L,-1) : "");
            lua_getglobal(L,"depth");
            printf(" depth=%lld",(long long)lua_tointeger(L,-1));
            lua_getglobal(L,"caught");
            printf(" caught=%lld",(long long)lua_tointeger(L,-1));
        }
        putchar('\n');
        lua_close(L);
    }
}

static void check_callback_alloc_row(size_t row,int collect) {
    for (int binary=0;binary<2;++binary) {
        size_t requests=run_callback_alloc_case(row,binary,0,collect);
        assert(requests>0 && requests<256);
        for (size_t fail=1;fail<=requests;++fail)
            run_callback_alloc_case(row,binary,fail,collect);
    }
}

static void check_callback_allocations(const char *only) {
    check_interrupted_finalizers(0);
    check_interrupted_finalizers(1);
    check_replaced_allocator();
    print_lua_recursion();
    for (size_t row=0;row<sizeof(callback_depth_cases)/sizeof(callback_depth_cases[0]);++row) {
        const char *name=callback_depth_cases[row].name;
        if (!only || !strcmp(only,name)) check_callback_alloc_row(row,0);
        if (!strcmp(name,"api-hook") && (!only || !strcmp(only,"api-hook-after-gc")))
            check_callback_alloc_row(row,1);
    }
}

static void native_depth_limits(void) {
    for (int protect=0;protect<2;++protect) {
        lua_State *L=luaL_newstate();
        assert(L);
        check_peer_limit(L,199);
        check_mixed_peer_limit(L);
        check_peer_continuations(L,protect);
        lua_close(L);
    }
}

static void interrupted_call_chain(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child)
    for (int caught=0;caught<2;++caught)
    for (int depth=1;depth<=3;++depth) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        lua_State *t=child ? lua_newthread(L) : L;
        lua_State *from=child ? L : NULL;
        bridge_base=reported_bytes(L);
        bridge_depth=depth;
        bridge_caught=0;
        lua_pushcfunction(t,caught ? bridge_outer : bridge_call);
        int n=-1;
        assert(lua_resume(t,from,0,&n)==LUA_YIELD && !n);
        lua_gc(L,LUA_GCCOLLECT);
        size_t suspended=bridge_base+64*(size_t)(depth+1+caught);
        assert(reported_bytes(L)==suspended);
        int status=lua_resume(t,from,0,&n);
        lua_gc(L,LUA_GCCOLLECT);
        assert(bridge_caught==caught);
        if (caught) {
            assert(status==LUA_YIELD && !n && lua_tointeger(t,1)==99);
            assert(bridge_bytes==(depth==1 ? 128u : 192u));
            assert(reported_bytes(L)==bridge_base+128);
            assert(lua_resume(t,from,0,&n)==LUA_OK && !n);
            lua_gc(L,LUA_GCCOLLECT);
            assert(reported_bytes(L)==bridge_base+64);
        } else {
            assert(status==LUA_ERRRUN && n==3 && lua_gettop(t)==3);
            assert(lua_tointeger(t,1)==11 && lua_tointeger(t,2)==99 && lua_tointeger(t,3)==99);
            assert(reported_bytes(L)==suspended);
            for (int level=1;level<=depth;++level) {
                lua_Debug ar;
                assert(lua_getstack(t,level,&ar) && lua_getlocal(t,&ar,1));
                assert(lua_tointeger(t,-1)==22);
                lua_pop(t,1);
            }
            assert(lua_closethread(t,from)==LUA_ERRRUN);
            assert(lua_status(t)==LUA_OK && lua_tointeger(t,-1)==99);
            lua_gc(L,LUA_GCCOLLECT);
            assert(reported_bytes(L)==bridge_base-304+(depth==1 ? 64 : 128));
        }
        lua_close(L);
    }
}

static void implicit_close_errors(void) {
    /* A protected caller receives only the error. The other entries
     * leave the closer's own object and both copies of the error. */
    for (int mode=0;mode<4;++mode)
    for (returning_fault=0;returning_fault<2;++returning_fault) {
        lua_State *L=luaL_newstate();
        assert(L);
        returning_calls=0;
        if (mode>=2) {
            const char *script=mode==2 ? "local f=...; local x=f(); return x"
                                       : "local f=...; return f()";
            assert(luaL_loadstring(L,script)==LUA_OK);
        }
        lua_pushcfunction(L,return_immediate);
        int n=-1;
        int status=mode ? lua_resume(L,NULL,mode>=2,&n) : lua_pcall(L,0,1,0);
        assert(returning_calls==1);
        if (!returning_fault) {
            assert(status==LUA_OK && lua_gettop(L)==1 && lua_tointeger(L,1)==42);
            if (mode) assert(n==1);
        } else if (!mode) {
            assert(status==LUA_ERRRUN && lua_gettop(L)==1 && lua_tointeger(L,1)==44);
        } else {
            assert(status==LUA_ERRRUN && n==3 && lua_gettop(L)==3);
            assert(lua_topointer(L,1)==returning_object);
            assert(lua_tointeger(L,2)==44 && lua_tointeger(L,3)==44);
            assert(lua_closethread(L,NULL)==LUA_ERRRUN);
            assert(lua_status(L)==LUA_OK && lua_tointeger(L,-1)==44);
        }
        lua_close(L);
    }
}

static void implicit_return_records(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    /* Each returning callback and the final yielding closer own a record.
     * The nested case retains a second table and metatable as well. */
    static const size_t paused[]={248,312,496};
    for (int child=0;child<2;++child)
    for (returning_mode=0;returning_mode<3;++returning_mode)
    for (returning_fault=0;returning_fault<2;++returning_fault) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        lua_State *t=child ? lua_newthread(L) : L;
        lua_State *from=child ? L : NULL;
        size_t before=reported_bytes(L);
        for (int round=0;round<3;++round) {
            returning_calls=0;
            int n=-1;
            lua_pushcfunction(t,returning_mode ? returning_protected : returning_body);
            assert(lua_resume(t,from,0,&n)==LUA_YIELD && n==0);
            assert(returning_calls==1+(returning_mode==2));
            lua_gc(L,LUA_GCCOLLECT);
            assert(reported_bytes(L)==before+paused[returning_mode]);
            int status=lua_resume(t,from,0,&n);
            assert(returning_calls==2+returning_mode);
            lua_gc(L,LUA_GCCOLLECT);
            if (!returning_mode && returning_fault) {
                assert(status==LUA_ERRRUN && n==3 && lua_gettop(t)==3);
                assert(lua_topointer(t,1)==returning_object);
                assert(lua_tointeger(t,2)==99 && lua_tointeger(t,3)==99);
                assert(reported_bytes(L)==before+paused[0]);
                assert(lua_closethread(t,from)==LUA_ERRRUN);
                assert(lua_status(t)==LUA_OK && lua_tointeger(t,-1)==99);
                lua_gc(L,LUA_GCCOLLECT);
                assert(reported_bytes(L)==before-304+64);
                break;
            }
            assert(status==LUA_OK && !n && !lua_gettop(t));
            size_t kept=returning_mode>returning_fault ? 128 : 64;
            assert(reported_bytes(L)==before+kept);
        }
        lua_close(L);
    }
}

static void bare_yield_records(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child) {
        for (int caught=0;caught<2;++caught) {
            for (int reset=0;reset<2;++reset) {
                lua_State *L=luaL_newstate();
                assert(L);
                lua_gc(L,LUA_GCSTOP);
                lua_State *t=child ? lua_newthread(L) : L;
                lua_State *from=child ? L : NULL;
                size_t before=reported_bytes(L);
                lua_pushcfunction(t,prepare_two_records);
                lua_call(t,0,0);
                assert(reported_bytes(L)==before+128);
                lua_pushcfunction(t,caught ? protect_then_pause : pause_without_continuation);
                int n=-1;
                if (caught) assert(lua_resume(t,from,0,&n)==LUA_YIELD && n==0);
                assert(lua_resume(t,from,0,&n)==LUA_YIELD && n==1);
                assert(lua_tointeger(t,-1)==23);
                lua_gc(L,LUA_GCCOLLECT);
                assert(reported_bytes(L)==before+128);
                if (reset) {
                    assert(lua_closethread(t,from)==LUA_OK);
                    before-=304;
                } else {
                    /* A plain return forwards only the new arguments. */
                    lua_settop(t,0);
                    lua_pushinteger(t,100);
                    lua_pushinteger(t,200);
                    assert(lua_resume(t,from,2,&n)==LUA_OK && n==2);
                    assert(lua_tointeger(t,-2)==100 && lua_tointeger(t,-1)==200);
                }
                lua_gc(L,LUA_GCCOLLECT);
                assert(reported_bytes(L)==before+64);
                lua_close(L);
            }
        }
    }
}

static int recovery_depth, recovery_fault, recovery_count;
static size_t recovery_bytes;

static int prime_records(lua_State *L) {
    if (--recovery_depth>0) {
        lua_pushcfunction(L,prime_records);
        lua_call(L,0,0);
    }
    return 0;
}

static int recovery_leaf(lua_State *L) {
    if (!recovery_fault) return 0;
    lua_pushinteger(L,99);
    return lua_error(L);
}

static int inspect_recovery(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_ERRRUN && ctx==42 && lua_tointeger(L,-1)==99);
    ++recovery_count;
    recovery_bytes=reported_bytes(L);
    return 0;
}

static int continuation_recovery(lua_State *L) {
    lua_pushcfunction(L,recovery_leaf);
    int status=lua_pcallk(L,0,0,0,42,inspect_recovery);
    assert(status==LUA_OK && !recovery_fault);
    recovery_bytes=reported_bytes(L);
    return 0;
}

/* A direct protected call recovers at depth zero. After a nonlocal
 * transfer the recovery callback itself occupies the first record. */
static void protected_record_counts(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child) {
        for (int via_k=0;via_k<2;++via_k) {
            for (recovery_fault=0;recovery_fault<2;++recovery_fault) {
                for (int n=2;n<=6;++n) {
                    lua_State *L=luaL_newstate();
                    assert(L);
                    lua_gc(L,LUA_GCSTOP);
                    lua_State *t=child ? lua_newthread(L) : L;
                    size_t before=reported_bytes(L);
                    recovery_depth=n;
                    recovery_count=0;
                    lua_pushcfunction(t,prime_records);
                    lua_call(t,0,0);
                    assert(reported_bytes(L)==before+64*n);
                    if (via_k) {
                        int produced=-1;
                        lua_pushcfunction(t,continuation_recovery);
                        assert(lua_resume(t,child ? L : NULL,0,&produced)==LUA_OK);
                        assert(!produced && recovery_count==recovery_fault);
                    } else {
                        lua_pushcfunction(t,recovery_leaf);
                        int status=lua_pcall(t,0,0,0);
                        assert(status==(recovery_fault ? LUA_ERRRUN : LUA_OK));
                        recovery_bytes=reported_bytes(L);
                    }
                    size_t kept=recovery_fault ? via_k+(n-via_k+1)/2 : n;
                    assert(recovery_bytes==before+64*kept);
                    assert(reported_bytes(L)==recovery_bytes);
                    lua_gc(L,LUA_GCCOLLECT);
                    assert(reported_bytes(L)==before+64*((kept+1)/2));
                    lua_close(L);
                }
            }
        }
    }
}

/* A direct main-thread resume or reset creates a state record, but
 * neither allocates a second thread header or initial stack. */
static void main_thread_counts(void) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    for (int child=0;child<2;++child) {
        for (int call=0;call<2;++call) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCSTOP);
            size_t start=reported_bytes(L);
            lua_State *t=child ? lua_newthread(L) : L;
            lua_State *from=child ? L : NULL;
            size_t total=start+(child ? 936 : 0);
            if (call) {
                lua_pushcfunction(t,counted_entry);
                int n=-1;
                assert(lua_resume(t,from,0,&n)==LUA_OK && n==0);
                total+=64; /* cached CallInfo */
            }
            assert(reported_bytes(L)==total);
            assert(lua_closethread(t,from)==LUA_OK);
            total-=304; /* 40 to 21 stack slots */
            assert(reported_bytes(t)==total);
            assert(lua_closethread(t,from)==LUA_OK);
            assert(reported_bytes(L)==total);
            lua_pushcfunction(t,counted_entry);
            int n=-1;
            assert(lua_resume(t,from,0,&n)==LUA_OK && n==0);
            /* The reset left 21 slots. Reentry now needs 22 and grows
             * to 31. Reuse a cached CallInfo, if present. */
            assert(reported_bytes(L)==total+160+(call ? 0 : 64));
            lua_close(L);
        }
    }
}

static int first_registry_ref(lua_State *L) {
    lua_pushinteger(L,81);
    lua_pushinteger(L,luaL_ref(L,LUA_REGISTRYINDEX));
    return 1;
}

static void startup_quota(void) {
    Ledger state={0};
    for (int i=0; i<3; ++i) {
        state.reject_tag=i==0 ? LUA_TTABLE : i==1 ? LUA_TSTRING : 0;
        state.deny_part=i==2 ? LUA_RIDX_LAST*9+4 : 0;
        assert(!lua_newstate(tracked_alloc,&state,1) && !state.live);
    }
    state.deny_part=0;
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    state.reject=1;
    if (sizeof(void *)==8 && LUA_EXTRASPACE==8) {
        assert(state.strings==50);
        assert(reported_bytes(L)==5001);
    }
    const void *registry=lua_topointer(L,LUA_REGISTRYINDEX);
    lua_pushglobaltable(L);
    const void *globals=lua_topointer(L,1);
    const char *msg=lua_pushliteral(L,"not enough memory");
    assert(registry && globals && registry!=globals && msg);
    assert(lua_topointer(L,2)!=msg);
    static const char *const names[]={
#include "fixed.inc"
    };
    const char *held[49];
    size_t calls=state.string_calls;
    for (int pass=0;pass<2;++pass) {
        for (size_t i=0;i<49;++i) {
            const char *data=lua_pushlstring(L,names[i],strlen(names[i]));
            assert(data && !strcmp(data,names[i]));
            if (pass) assert(held[i]==data);
            else held[i]=data;
            lua_pop(L,1);
        }
        assert(state.string_calls==calls);
        if (sizeof(void *)==8 && LUA_EXTRASPACE==8)
            assert(reported_bytes(L)==5001);
        state.reject=0;
        lua_gc(L,LUA_GCCOLLECT);
        state.reject=1;
    }
    state.reject=0;
    lua_settop(L,0);
    /* No library has been opened yet. The adapter's private templates
     * must not turn a transient name into a permanent guest string. */
    static const char *const transient[]={"print","string","__tostring","FILE*","package"};
    for (size_t j=0;j<sizeof(transient)/sizeof(*transient);++j) {
        size_t before=reported_bytes(L);
        size_t live=state.strings;
        const char *word=transient[j];
        assert(!strcmp(lua_pushlstring(L,word,strlen(word)),word));
        assert(state.strings==live+1);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(state.strings==live && reported_bytes(L)==before);
    }
    for (int retry=0; retry<=1; ++retry) {
        lua_pushcfunction(L,first_registry_ref);
        state.denied=0;
        state.deny_part=retry ? 0 : 40;
        int status=lua_pcall(L,0,1,0);
        state.deny_part=0;
        if (retry) assert(status==LUA_OK && lua_tointeger(L,1)==4);
        else assert(status==LUA_ERRMEM && state.denied==40 && lua_tostring(L,1)==msg);
        lua_pop(L,1);
    }
    lua_gc(L,LUA_GCCOLLECT);
    assert(lua_topointer(L,LUA_REGISTRYINDEX)==registry);
    lua_pushglobaltable(L);
    assert(lua_topointer(L,1)==globals);
    lua_close(L);
    assert(!state.live);
}

/* A single CONCAT has one long output and no allocated suffixes. */
static void grouped_concat_quota(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L && !luaL_loadstring(L,"local a,b,c,d=...; return a..b..c..d"));
    ConstructorChunk chunk={0};
    assert(!lua_dump(L,save_constructor,&chunk,1));
    assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=group","b"));
    lua_pushcfunction(L,concatenate);
    static const char part[]="0123456789abcdefghij\0klmnopqrstuvwxyzABCDEFGHIJ";
    size_t width=sizeof(part)-1;
    lua_pushlstring(L,part,width);
    for (int index=1;index<=3;index++) {
        lua_pushvalue(L,index);
        for (int i=0;i<4;i++) lua_pushvalue(L,4);
        size_t before=state.string_calls;
        assert(!lua_pcall(L,4,1,0));
        size_t n=0;
        const char *out=lua_tolstring(L,5,&n);
        assert(out && n==4*width && state.string_calls==before+1);
        for (int i=0;i<4;i++) assert(!memcmp(out+i*width,part,width));
        lua_pop(L,1);

        /* Intern each numeric conversion exactly once, then allocate
         * only the complete long string. Reusing both conversions
         * requires only the long allocation on a second pass. */
        char middle[64];
        int size=snprintf(middle,sizeof(middle),"%d%.2f",-87654320-index,17.25+index);
        assert(size>0 && (size_t)size<sizeof(middle));
        lua_gc(L,LUA_GCSTOP);
        for (int pass=0;pass<2;pass++) {
            lua_pushvalue(L,index);
            lua_pushvalue(L,4);
            lua_pushinteger(L,-87654320-index);
            lua_pushnumber(L,17.25+index);
            lua_pushvalue(L,4);
            before=state.string_calls;
            assert(!lua_pcall(L,4,1,0));
            out=lua_tolstring(L,5,&n);
            assert(out && n==2*width+(size_t)size);
            assert(!memcmp(out,part,width) && !memcmp(out+width,middle,(size_t)size));
            assert(!memcmp(out+width+size,part,width));
            assert(state.string_calls==before+(pass ? 1 : 3));
            lua_pop(L,1);
        }
        lua_gc(L,LUA_GCRESTART);
    }
    lua_close(L);
    assert(!state.live);
}

static void guest_concat_quota(void) {
    static const char data[]="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L && !luaL_loadstring(L,"local a,b=...; return a..b"));
    ConstructorChunk chunk={0};
    assert(!lua_dump(L,save_constructor,&chunk,1));
    assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=concat","b"));
    const char *original=lua_pushexternalstring(L,data,sizeof(data)-1,NULL,NULL);
    for (int index=1;index<=2;index++) {
        for (int mode=0;mode<4;mode++) {
            int alias=mode<2;
            for (int trial=0;trial<2;trial++) {
                lua_pushvalue(L,index);
                if (mode==1) lua_pushliteral(L,"");
                lua_pushvalue(L,3);
                if (!mode) lua_pushliteral(L,"");
                if (mode==2) lua_pushexternalstring(L,"",0,NULL,NULL);
                if (mode==3) lua_pushliteral(L,"!");
                state.reject_tag=trial ? 0 : LUA_TSTRING;
                int status=lua_pcall(L,2,1,0);
                state.reject_tag=0;
                if (!alias && !trial) assert(status==LUA_ERRMEM);
                else {
                    assert(status==LUA_OK);
                    state.reject=1;
                    size_t len;
                    const char *out=lua_tolstring(L,4,&len);
                    assert(out && (out==original)==alias);
                    assert(len==sizeof(data)-1+(mode==3) && !memcmp(out,data,sizeof(data)-1));
                    if (mode==3) assert(out[len-1]=='!');
                    state.reject=0;
                }
                lua_pop(L,1);
                assert(lua_tostring(L,3)==original);
            }
        }
    }
    lua_close(L);
    assert(!state.live);
}

static void pattern_quota(lua_State *L,Ledger *state) {
    static const char source[]="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ xy";
    lua_gc(L,LUA_GCCOLLECT);
    size_t baseline=state->userdata;
    assert(!luaL_loadstring(L,"local s=...; return string.gmatch(s,'()(%a+)')"));
    const char *text=lua_pushexternalstring(L,source,sizeof(source)-1,NULL,NULL);
    for (int i=0;i<=2;i++) {
        lua_pushvalue(L,1);
        lua_pushvalue(L,2);
        state->reject_tag=i==0 ? LUA_TUSERDATA : i==1 ? LUA_TFUNCTION : 0;
        int status=lua_pcall(L,1,1,0);
        state->reject_tag=0;
        if (i<2) {
            assert(status==LUA_ERRMEM);
            lua_pop(L,1);
            lua_gc(L,LUA_GCCOLLECT);
            assert(state->userdata==baseline);
        } else assert(status==LUA_OK);
    }
    assert(lua_iscfunction(L,3));
    lua_CFunction next=lua_tocfunction(L,3);
    assert(next && state->userdata==baseline+1);
    assert(lua_getupvalue(L,3,1) && lua_tostring(L,4)==text);
    assert(lua_getupvalue(L,3,2) && !strcmp(lua_tostring(L,5),"()(%a+)"));
    assert(lua_getupvalue(L,3,3) && lua_type(L,6)==LUA_TUSERDATA);
    assert(lua_rawlen(L,6)==576 && lua_touserdata(L,6));
    lua_pushcclosure(L,next,3);
    /* Both closures own the same cursor. A refused first capture
     * advances it before unwinding the protected call. */
    lua_pushvalue(L,3);
    state->reject_tag=LUA_TSTRING;
    int status=lua_pcall(L,0,2,0);
    state->reject_tag=0;
    assert(status==LUA_ERRMEM);
    lua_pop(L,1);
    lua_pushvalue(L,4);
    assert(!lua_pcall(L,0,2,0));
    state->reject=1;
    assert(lua_tointeger(L,5)==54 && !strcmp(lua_tostring(L,6),"xy"));
    state->reject=0;
    lua_pop(L,2);
    lua_call(L,0,LUA_MULTRET);
    assert(lua_gettop(L)==3);
    lua_call(L,0,LUA_MULTRET);
    assert(lua_gettop(L)==2);
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
    assert(state->userdata==baseline);
}

static void check_pointer_format(lua_State *L,int index) {
    const void *address=lua_topointer(L,index);
    char raw[64],expected[160];
    if (address) snprintf(raw,sizeof(raw),"%p",address);
    else strcpy(raw,"(null)");
    snprintf(expected,sizeof(expected),"[%24s][%-24s]",raw,raw);
    lua_getglobal(L,"string");
    lua_getfield(L,-1,"format");
    lua_pushliteral(L,"[%24p][%-24p]");
    lua_pushvalue(L,index);
    lua_pushvalue(L,index);
    lua_call(L,3,1);
    assert(!strcmp(lua_tostring(L,-1),expected));
    lua_pop(L,2);
}

static void long_display_quota(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    char name[2*LUAL_BUFFERSIZE];
    memset(name,'Q',sizeof(name));
    lua_newtable(L);
    lua_newtable(L);
    lua_pushlstring(L,name,sizeof(name));
    lua_setfield(L,-2,"__name");
    lua_setmetatable(L,1);
    char suffix[64];
    int n=snprintf(suffix,sizeof(suffix),": %p",lua_topointer(L,1));
    assert(n>0 && (size_t)n<sizeof(suffix));
    lua_pushcfunction(L,buffer_to_text);
    lua_pushvalue(L,1);
    state->reject_tag=LUA_TUSERDATA;
    int status=lua_pcall(L,1,1,0);
    state->reject_tag=0;
    assert(status==LUA_OK && lua_gettop(L)==2);
    size_t len;
    const char *text=lua_tolstring(L,2,&len);
    assert(text && len==sizeof(name)+(size_t)n && !memcmp(text,name,sizeof(name)));
    assert(!strcmp(text+sizeof(name),suffix));
    lua_settop(L,0);
}

static void display_identity(lua_State *L) {
    static int key;
    assert(!lua_gettop(L) && lua_checkstack(L,40));
    lua_newtable(L);
    lua_newtable(L);
    lua_pushliteral(L,"Record");
    lua_setfield(L,-2,"__name");
    lua_setmetatable(L,1);
    lua_newuserdatauv(L,3,0);
    lua_pushlightuserdata(L,&key);
    lua_pushlightuserdata(L,NULL);
    lua_pushthread(L);
    lua_newthread(L);
    lua_pushcfunction(L,alloc_callback);
    lua_pushinteger(L,7);
    lua_pushcclosure(L,alloc_callback,1);
    lua_pushlightuserdata(L,lua_upvalueid(L,-1,1));
    lua_getglobal(L,"type");
    assert(!luaL_loadstring(L,"return 42"));
    int top=lua_gettop(L);
    for (int i=1;i<=top;i++) {
        lua_getglobal(L,"tostring");
        lua_pushvalue(L,i);
        lua_call(L,1,1);
        const char *guest=lua_tostring(L,-1);
        const char *client=luaL_tolstring(L,i,NULL);
        assert(guest && client && !strcmp(guest,client));
        if (i==1) assert(!strncmp(guest,"Record: ",8));
        lua_pop(L,2);
        check_pointer_format(L,i);
    }
    lua_settop(L,0);
    static const char bytes[]="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    lua_pushliteral(L,"");
    lua_pushliteral(L,"not enough memory");
    lua_pushliteral(L,"short");
    lua_pushlstring(L,bytes,sizeof(bytes)-1);
    lua_pushexternalstring(L,bytes,sizeof(bytes)-1,NULL,NULL);
    lua_pushexternalstring(L,bytes,sizeof(bytes)-1,NULL,NULL);
    lua_pushboolean(L,1);
    lua_pushnil(L);
    lua_pushinteger(L,37);
    for (int i=1;i<=lua_gettop(L);i++) check_pointer_format(L,i);
    lua_settop(L,0);
}

static void borrowed_text(lua_State *L,Ledger *state) {
    static const char bytes[]="preserve a borrowed external string through conversion";
    const char *original=lua_pushexternalstring(L,bytes,sizeof(bytes)-1,NULL,NULL);
    static const char *const scripts[]={
        "local v=...; return tostring(v)",
        "local v=...; return tostring(setmetatable({}, {__tostring=function() return v end}))",
        "local v=...; return string.gsub(v,'Z','none')",
        "local v=...; return string.gsub(v,'e',function() return false end)"
    };
    for (size_t i=0;i<sizeof(scripts)/sizeof(*scripts);i++) {
        assert(!luaL_loadstring(L,scripts[i]));
        lua_pushvalue(L,1);
        assert(lua_pcall(L,1,1,0)==LUA_OK);
        state->reject=1;
        assert(lua_tostring(L,2)==original);
        state->reject=0;
        lua_pop(L,1);
    }
    lua_pop(L,1);
    assert(!luaL_loadstring(L,"return tostring(setmetatable({}, {__tostring=function() return 37 end}))"));
    assert(!lua_pcall(L,0,1,0));
    assert(lua_type(L,1)==LUA_TSTRING && !strcmp(lua_tostring(L,1),"37"));
    lua_pop(L,1);
}

static int collect_line_table(lua_State *L) {
    lua_Debug ar;
    assert(lua_getinfo(L,">L",&ar));
    return 1;
}

static void native_table_quotas(lua_State *L, Ledger *state) {
    const char *scripts[]={
        "return os.date('!*t',0)",
        "return debug.getinfo(print,'u\\0?')",
        "return 42"
    };
    for (int i=0;i<3;i++) {
        assert(!luaL_loadstring(L,scripts[i]));
        for (int trial=0;trial<2;trial++) {
            if (i==2) lua_pushcfunction(L,collect_line_table);
            lua_pushvalue(L,1);
            state->reject_tag=trial?0:LUA_TTABLE;
            int status=lua_pcall(L,i==2,1,0);
            state->reject_tag=0;
            if (!trial) assert(status==LUA_ERRMEM);
            else {
                assert(status==LUA_OK && lua_istable(L,-1));
                state->reject=1;
                const void *p=lua_topointer(L,-1);
                assert(p && p==lua_topointer(L,-1));
                state->reject=0;
                if (i==0) {
                    lua_getfield(L,-1,"year");
                    assert(lua_tointeger(L,-1)==1970);
                } else if (i==1) {
                    lua_getfield(L,-1,"isvararg");
                    assert(lua_toboolean(L,-1));
                } else {
                    lua_rawgeti(L,-1,1);
                    assert(lua_toboolean(L,-1));
                }
                lua_pop(L,1);
            }
            lua_pop(L,1);
        }
        lua_pop(L,1);
    }
    /* A C function has no active lines. The metadata query itself
     * must not allocate a Lua table. */
    lua_pushcfunction(L,collect_line_table);
    lua_pushcfunction(L,alloc_callback);
    state->reject_tag=LUA_TTABLE;
    assert(lua_pcall(L,1,1,0)==LUA_OK && lua_isnil(L,-1));
    state->reject_tag=0;
    lua_pop(L,1);
}

static void guest_load_quotas(lua_State *L, Ledger *state) {
    assert(!lua_gettop(L));
    static const char *scripts[]={
        "return load('return 42')",
        "return load(...)"
    };
    assert(!luaL_loadstring(L,"return function() return 42 end"));
    lua_call(L,0,1);
    ConstructorChunk chunk={0};
    assert(!lua_dump(L,save_constructor,&chunk,0));
    lua_pop(L,1);
    assert(chunk.used>41 && chunk.bytes[40]==0);
    for (int binary=0;binary<=1;binary++) {
        assert(!luaL_loadstring(L,scripts[binary]));
        for (int trial=0;trial<3;trial++) {
            lua_pushvalue(L,1);
            if (binary) lua_pushlstring(L,chunk.bytes,chunk.used);
            state->reject_tag=trial==0 ? LUA_TTABLE : trial==1 ? LUA_TFUNCTION : 0;
            int status=lua_pcall(L,binary,2,0);
            state->reject_tag=0;
            assert(status==LUA_OK);
            if (trial<2) {
                assert(lua_isnil(L,2) && !strcmp(lua_tostring(L,3),"not enough memory"));
                lua_pop(L,2);
            } else {
                assert(lua_isfunction(L,2) && lua_isnil(L,3));
                lua_pop(L,1);
                state->reject=1;
                assert(lua_topointer(L,-1));
                state->reject=0;
                lua_call(L,0,1);
                assert(lua_tointeger(L,-1)==42);
                lua_pop(L,1);
            }
        }
        lua_pop(L,1);
    }
    assert(!luaL_loadstring(L,"return load(..., '=guest-binary-reader', 'b')"));
    for (size_t split=40;split<=41;split++) {
        PrefixReader r={&chunk,split,0};
        lua_pushlightuserdata(L,&r);
        lua_pushcclosure(L,guest_binary_reader,1);
        const int tags[]={LUA_TFUNCTION,LUA_NUMTYPES+1};
        for (size_t i=0;i<sizeof(tags)/sizeof(*tags);i++) {
            lua_pushvalue(L,1);
            lua_pushvalue(L,2);
            state->reject_tag=tags[i];
            assert(lua_pcall(L,1,2,0)==LUA_OK);
            state->reject_tag=0;
            assert(r.calls==(split==40 ? 2 : 1));
            assert(lua_isnil(L,-2) && !strcmp(lua_tostring(L,-1),"not enough memory"));
            if (sizeof(void *)==8) assert(state->function_bytes==32);
            lua_pop(L,2);
            r.calls=0;
        }
        lua_pushvalue(L,1);
        lua_pushvalue(L,2);
        assert(lua_pcall(L,1,2,0)==LUA_OK);
        assert(r.calls==2 && lua_isfunction(L,-2) && lua_isnil(L,-1));
        lua_pop(L,1);
        assert(lua_pcall(L,0,1,0)==LUA_OK && lua_tointeger(L,-1)==42);
        lua_pop(L,2);
    }
    lua_pop(L,1);
}

typedef struct {
    Ledger ledger;
    int mode,active,denied,boxes,payloads,shrinks,headers,frees;
    void *retained;
} ResultLedger;

static void *result_allocator(void *ud,void *p,size_t old,size_t size) {
    ResultLedger *state=ud;
    if (p && p==state->retained && !size) {
        assert(old==1536);
        state->retained=NULL;
    }
    int reject=0;
    if (state->active) {
        if (!p && old==LUA_TUSERDATA && size==48) {
            ++state->boxes;
            reject=state->mode==1;
        } else if (!p && !old && size==1536) {
            ++state->payloads;
            reject=state->mode==2;
        } else if (p && old==1536 && size==1026) {
            ++state->shrinks;
            reject=state->mode==3;
            if (reject) state->retained=p;
        } else if (!p && old==LUA_TSTRING && size==48) {
            ++state->headers;
            reject=state->mode==4;
        } else if (p && old==1026 && !size) ++state->frees;
    }
    if (reject) {
        ++state->denied;
        return NULL;
    }
    return tracked_alloc(&state->ledger,p,old,size);
}

static void large_string_results(void) {
    static const char *const calls[]={
        "return string.rep('x',1025)","return string.lower(...)",
        "return string.upper(...)","return string.reverse(...)"
    };
    for (int mode=0;mode<8;mode++) {
        ResultLedger state={0};
        lua_State *L=lua_newstate(result_allocator,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        luaL_Buffer warm;
        luaL_buffinitsize(L,&warm,2048);
        luaL_pushresult(&warm);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        int transform=mode>4;
        assert(!luaL_loadstring(L,calls[transform?mode-4:0]));
        if (transform) {
            char text[1025];
            memset(text,mode==5?'X':'x',sizeof(text));
            lua_pushlstring(L,text,sizeof(text));
        }
        state.mode=mode;
        state.active=1;
        int status=lua_pcall(L,transform,1,0);
        assert(!state.retained);
        if (!mode || transform) {
            assert(status==LUA_OK && !state.denied);
            assert(state.boxes==1 && state.payloads==1 && state.shrinks==1 && state.headers==1);
            size_t len;
            const char *text=lua_tolstring(L,1,&len);
            assert(text && len==1025 && text[1025]==0 && text[0]==(mode==6?'X':'x'));
            lua_gc(L,LUA_GCCOLLECT);
            assert(!state.frees && lua_tostring(L,1)==text);
        } else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(L,1),"not enough memory"));
            assert(state.denied==(mode==1 || mode==4 ? 2 : 1));
        }
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(state.frees==(!mode || mode>=4));
        state.active=0;
        lua_close(L);
        assert(!state.ledger.live);
    }
}

static void interrupted_large_results(void) {
    static const int counts[]={1,3,5,5,4,1};
    for (int mode=0;mode<6;mode++) {
        ResultLedger state={0};
        lua_State *L=lua_newstate(result_allocator,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==LUA_TNIL);
        lua_pop(L,1);
        assert(!luaL_loadstring(t,mode==5?"return string.rep('x',1024)":
                                        "return string.rep('x',1025)"));
        int n;
        state.mode=mode;
        state.active=1;
        int status=lua_resume(t,L,0,&n);
        state.active=0;
        int type=lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*");
        assert(type==(mode==1 || mode==5 ? LUA_TNIL : LUA_TTABLE));
        assert(n==counts[mode] && lua_gettop(t)==n);
        if (n==1) {
            assert(status==LUA_OK && lua_rawlen(t,1)==(mode==5?1024u:1025u));
        } else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(t,n),"not enough memory"));
            assert(!strcmp(lua_tostring(t,1),"x") && lua_tointeger(t,2)==1025);
            if (mode!=1) {
                assert(lua_type(t,3)==LUA_TUSERDATA && lua_rawlen(t,3)==16);
                assert(lua_getmetatable(t,3));
                lua_xmove(t,L,1);
                assert(lua_rawequal(L,-1,-2));
                if (n==5) assert(lua_rawequal(t,4,5));
            }
        }
        if (mode==3) {
            assert(state.retained);
            lua_gc(L,LUA_GCCOLLECT);
            assert(state.retained);
        }
        assert(lua_closethread(t,L)==status);
        assert(!state.retained);
        lua_close(L);
        assert(!state.ledger.live);
    }
}

static void oversized_repetition(void) {
    static const struct { const char *source; int slots; } cases[]={
        {"return string.rep('xx',0x7fffffffffffffff)",4},
        {"return string.rep('x',0x7fffffffffffffff)",5},
        {"return string.rep('',0x7fffffffffffffff,'xx')",5},
        {"return string.rep('',0x7fffffffffffffff,'')",1},
        {"return string.rep('ab',0x4000000000000000)",4},
        {"string.rep('ab',0x7fffffffffffffff)",4}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            assert(!luaL_loadbuffer(t,cases[i].source,strlen(cases[i].source),"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (cases[i].slots==1) {
                assert(status==LUA_OK && n==1 && !state.denied && !strcmp(lua_tostring(t,1),""));
            } else {
                assert(status==(deny?LUA_ERRMEM:LUA_ERRRUN) && n==cases[i].slots-deny);
                assert(!strcmp(lua_tostring(t,n),deny?"not enough memory":"w:1: resulting string too large"));
                if (deny) assert(state.denied==2);
                else assert(lua_rawequal(t,n-1,n));
                if (i==1) assert(lua_type(t,3)==LUA_TLIGHTUSERDATA);
                if (i==2) assert(!strcmp(lua_tostring(t,3),"xx"));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void concat_field_slots(void) {
    static const struct { const char *source,*result; int count,refused; } cases[]={
        {"local warm='a73124b';return table.concat({'a','b'},73124)","a73124b",1,3},
        {"local warm='a73124';return table.concat({'a',73124})","a73124",1,4},
        {"return table.concat({true})","invalid value (boolean) at index 1 in table for 'concat'",5,4},
        {"table.concat({1},73124,nil,false)","bad argument #4 to 'concat' (number expected, got boolean)",7,5},
        {"table.concat({},false)","bad argument #2 to 'concat' (string expected, got boolean)",5,3},
        {"table.concat({},73124,0.5)","bad argument #3 to 'concat' (number has no integer representation)",5,4},
        {"table.concat({},nil,1,1)","invalid value (nil) at index 1 in table for 'concat'",8,7},
        {"return table.concat({'x','y'})","xy",1,3},
        {"table.concat(false)","bad argument #1 to 'concat' (table expected, got boolean)",4,2},
        {"table.concat()","bad argument #1 to 'concat' (table expected, got no value)",3,1}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_TABLIBK,0);
            lua_State *t=lua_newthread(L);
            assert(!luaL_loadbuffer(t,cases[i].source,strlen(cases[i].source),"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                if (i==0 || i==3 || i==5) assert(lua_isinteger(t,2));
                if (i==1) assert(lua_type(t,2)==LUA_TLIGHTUSERDATA && lua_tointeger(t,3)==73124);
            } else if (cases[i].count==1) {
                assert(status==LUA_OK && n==1 && !strcmp(lua_tostring(t,1),cases[i].result));
            } else {
                char text[128];
                snprintf(text,sizeof(text),"w:1: %s",cases[i].result);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),text));
                if (i==3 || i==5) assert(lua_type(t,2)==LUA_TSTRING);
            }
            if (i==2 || i==6) assert(lua_type(t,i==2?2:5)==LUA_TLIGHTUSERDATA);
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void table_constructor_slots(void) {
    static const struct { const char *call,*reason; int args,slots; } cases[]={
        {"create()","1 to 'create' (number expected, got no value)",0,3},
        {"create(false)","1 to 'create' (number expected, got boolean)",1,4},
        {"create(-1)","1 to 'create' (out of range)",1,3},
        {"create(0x80000000,1)","1 to 'create' (out of range)",2,4},
        {"create(-1,0.5)","2 to 'create' (number has no integer representation)",2,4},
        {"create(1,false)","2 to 'create' (number expected, got boolean)",2,5},
        {"create(0,0x80000000)","2 to 'create' (out of range)",2,4},
        {"create(0.125,1)","1 to 'create' (number has no integer representation)",2,4},
        {"create(nil,nil)","1 to 'create' (number expected, got nil)",2,5},
        {"create(1,-1)","2 to 'create' (out of range)",2,4},
        {"create(-1,false)","2 to 'create' (number expected, got boolean)",2,5},
        {"create(1,2,3)",NULL,3,0},{"pack(1,2,3)",NULL,3,0},
        {"pack()",NULL,0,0},{"create(1,nil)",NULL,2,0}
    };
    for (int deny=0;deny<=1;deny++) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_TABLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[80];
            int size=snprintf(source,sizeof(source),"table.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=cases[i].reason?LUA_TSTRING:LUA_TTABLE;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (deny) {
                assert(status==LUA_ERRMEM && n==cases[i].args+1);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                if (!cases[i].reason && n==4)
                    assert(lua_tointeger(t,1)==1 && lua_tointeger(t,2)==2 && lua_tointeger(t,3)==3);
            } else if (cases[i].reason) {
                char message[128];
                snprintf(message,sizeof(message),"w:1: bad argument #%s",cases[i].reason);
                assert(status==LUA_ERRRUN && n==cases[i].slots);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            } else assert(status==LUA_OK && !n);
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void sequence_error_slots(void) {
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"insert({})","wrong number of arguments to 'insert'",3,2},
        {"insert({},1,2,3)","wrong number of arguments to 'insert'",6,5},
        {"insert({},nil,2)","bad argument #2 to 'insert' (number expected, got nil)",6,4},
        {"insert({},0,2)","bad argument #2 to 'insert' (position out of bounds)",5,4},
        {"insert({},2,2)","bad argument #2 to 'insert' (position out of bounds)",5,4},
        {"remove({},2)","bad argument #2 to 'remove' (position out of bounds)",4,3},
        {"remove({},false)","bad argument #2 to 'remove' (number expected, got boolean)",5,3},
        {"remove({},0.5)","bad argument #2 to 'remove' (number has no integer representation)",4,3},
        {"sort({1,2},true)","bad argument #2 to 'sort' (function expected, got boolean)",5,3},
        {"sort({},true)",NULL,0,0},
        {"sort(setmetatable({},{__len=function() return 0x7fffffff end}),false)",
         "bad argument #1 to 'sort' (array too big)",4,3},
        {"insert(setmetatable({},{__len=function() return false end}),1)",
         "object length is not an integer",5,4}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_TABLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[128];
            int size=snprintf(source,sizeof(source),"table.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!cases[i].message) assert(status==LUA_OK && !n && !state.denied);
            else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            if (i==11) assert(lua_isboolean(t,3) && !lua_toboolean(t,3));
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void range_error_slots(void) {
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"unpack()","bad argument #1 to 'unpack' (table expected, got no value)",3,1},
        {"unpack(false,0,1)","bad argument #1 to 'unpack' (table expected, got boolean)",6,4},
        {"unpack({},true)","bad argument #2 to 'unpack' (number expected, got boolean)",5,3},
        {"unpack({},1,nil)",NULL,0,0},
        {"unpack({},'1',1.5)","bad argument #3 to 'unpack' (number has no integer representation)",5,4},
        {"unpack({},1,1000001)","too many results to unpack",5,4},
        {"move()","bad argument #2 to 'move' (number expected, got no value)",3,1},
        {"move(false,1,2,3)","bad argument #1 to 'move' (table expected, got boolean)",7,5},
        {"move({},0.5,2,3)","bad argument #2 to 'move' (number has no integer representation)",6,5},
        {"move({},1,2,3,false)","bad argument #5 to 'move' (table expected, got boolean)",8,6},
        {"move({},0,0x7fffffffffffffff,0)","bad argument #3 to 'move' (too many elements to move)",6,5},
        {"move({},1,2,0x7fffffffffffffff)","bad argument #4 to 'move' (destination wrap around)",6,5}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_TABLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[96];
            int size=snprintf(source,sizeof(source),"table.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!cases[i].message) assert(status==LUA_OK && !n && !state.denied);
            else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            if (i==4) assert(lua_type(t,2)==LUA_TSTRING);
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void math_error_slots(void) {
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"abs()","bad argument #1 to 'abs' (number expected, got no value)",3,1},
        {"abs(false)","bad argument #1 to 'abs' (number expected, got boolean)",4,2},
        {"type()","bad argument #1 to 'type' (value expected)",2,1},
        {"tointeger()","bad argument #1 to 'tointeger' (value expected)",2,1},
        {"min()","bad argument #1 to 'min' (value expected)",2,1},
        {"max()","bad argument #1 to 'max' (value expected)",2,1},
        {"fmod(1,0)","bad argument #2 to 'fmod' (zero)",4,3},
        {"fmod(1)","bad argument #2 to 'fmod' (number expected, got no value)",4,2},
        {"ult(1.5,2)","bad argument #1 to 'ult' (number has no integer representation)",4,3},
        {"ult(1,2.5)","bad argument #2 to 'ult' (number has no integer representation)",4,3},
        {"log(true,false)","bad argument #1 to 'log' (number expected, got boolean)",5,3},
        {"log(1,false)","bad argument #2 to 'log' (number expected, got boolean)",5,3},
        {"atan(1,false)","bad argument #2 to 'atan' (number expected, got boolean)",5,3},
        {"ldexp(2,1.5)","bad argument #2 to 'ldexp' (number has no integer representation)",4,3}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_MATHLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[96];
            int size=snprintf(source,sizeof(source),"math.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void extreme_comparisons(void) {
    static const struct {const char *call,*message;} cases[]={
        {"math.min({},1)","attempt to compare number with table"},
        {"math.max({},1)","attempt to compare table with number"},
        {"math.min(false,true)","attempt to compare two boolean values"},
        {"math.max(nil,1)","attempt to compare nil with number"},
        {"math.max(1,setmetatable({},{__lt=function() error(42) end}))",NULL}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_MATHLIBK,0);
            lua_State *t=lua_newthread(L);
            assert(!luaL_loadstring(t,cases[i].call));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!cases[i].message) {
                assert(status==LUA_ERRRUN && !state.denied && n==2);
                assert(lua_tointeger(t,1)==42 && lua_rawequal(t,1,2));
            } else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==3);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                assert(status==LUA_ERRRUN && !state.denied && n==4);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),cases[i].message));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_MATHLIBK,0);
    assert(!luaL_dostring(L,
        "local calls=0; local mt={__lt=function(a,b) "
        "  collectgarbage(); calls=calls+1; return a.n<b.n, {} end}; "
        "local function t(n) return setmetatable({n=n},mt) end; "
        "local a,b,c,d=t(2),t(1),t(1),t(3); "
        "assert(math.min(a,b,c,d)==b and math.max(a,b,c,d)==d and calls==6)"));
    lua_close(L);
}

static void random_error_slots(void) {
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"random(false)","bad argument #1 to 'random' (number expected, got boolean)",4,2},
        {"random(1.5)","bad argument #1 to 'random' (number has no integer representation)",3,2},
        {"random(1,nil)","bad argument #2 to 'random' (number expected, got nil)",5,3},
        {"random(2,1)","bad argument #1 to 'random' (interval is empty)",4,3},
        {"random(1,2,3)","wrong number of arguments",5,4},
        {"randomseed(false)","bad argument #1 to 'randomseed' (number expected, got boolean)",4,2},
        {"randomseed(1,2.5)","bad argument #2 to 'randomseed' (number has no integer representation)",4,3}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_MATHLIBK,0);
            assert(!luaL_dostring(L,"math.randomseed(42)"));
            lua_State *t=lua_newthread(L);
            char source[96];
            int size=snprintf(source,sizeof(source),"math.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            assert(!luaL_dostring(L,
                i<5 ? "assert(math.random(0)==8333941968102511665)"
                    : "assert(math.random()==0.9308121780395682)"));
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void utf8_error_slots(void) {
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"len()","bad argument #1 to 'len' (string expected, got no value)",3,1},
        {"len(2186547)",NULL,0,2},
        {"len(2186547,true)","bad argument #2 to 'len' (number expected, got boolean)",5,3},
        {"len('abc',0,1.5)","bad argument #3 to 'len' (number has no integer representation)",5,4},
        {"len('abc',0)","bad argument #2 to 'len' (initial position out of bounds)",4,3},
        {"len('abc',1,4)","bad argument #3 to 'len' (final position out of bounds)",5,4},
        {"offset(2186547,1)",NULL,0,3},
        {"offset('abc')","bad argument #2 to 'offset' (number expected, got no value)",4,2},
        {"offset('abc',1,0)","bad argument #3 to 'offset' (position out of bounds)",5,4},
        {"offset('\\188',0)","initial position is a continuation byte",5,4},
        {"offset('\\188',1)","initial position is a continuation byte",4,3},
        {"codes(2186547)",NULL,0,2},
        {"codes('\\188')","bad argument #1 to 'codes' (invalid UTF-8 code)",3,2},
        {"codepoint(2186547,1)",NULL,0,3},
        {"codepoint('abc',0)","bad argument #2 to 'codepoint' (out of bounds)",4,3},
        {"codepoint('abc',4)","bad argument #3 to 'codepoint' (out of bounds)",4,3},
        {"codepoint('A\\255',1,2)","invalid UTF-8 code",6,5},
        {"len('A\\255')",NULL,0,0}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_UTF8LIBK,0);
            lua_State *t=lua_newthread(L);
            char source[96];
            int size=snprintf(source,sizeof(source),"utf8.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!cases[i].message && !(deny && cases[i].refused)) {
                assert(status==LUA_OK && !n && !state.denied);
            } else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            if (i==2) assert(lua_type(t,1)==(deny ? LUA_TNUMBER : LUA_TSTRING));
            if (i==9) assert(lua_tointeger(t,3)==1);
            if (i==16) assert(lua_tointeger(t,4)==65);
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void dump_error_slots(void) {
    const char *cases[]={
        "string.dump()","string.dump(print)","string.dump(false,true)",
        "string.dump(function() return 'a','a','b' end)",
        "string.dump(function() return 'a','a','b' end,true,42)"
    };
    for (int deny=0;deny<=2;++deny) {
        for (int i=0;i<5;++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            assert(!luaL_loadbuffer(t,cases[i],strlen(cases[i]),"=w"));
            state.reject_tag=deny==1 ? LUA_TSTRING : deny==2 ? LUA_TTABLE : 0;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (i<3 && deny!=1) {
                assert(status==LUA_ERRRUN && !state.denied && n==i+2);
                assert(lua_rawequal(t,n-1,n));
                assert(!strcmp(lua_tostring(t,n),"w:1: bad argument #1 to 'dump' (Lua function expected)"));
            } else if (!deny) {
                assert(status==LUA_OK && !n);
            } else {
                assert(status==LUA_ERRMEM);
                if (deny==1) assert(state.denied==2);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                if (i<3) assert(n==i+1);
                else {
                    int copy=i==3 ? 2 : 4;
                    assert(n==copy+(deny==1 ? 3 : 1));
                    assert(lua_rawequal(t,1,copy));
                    if (deny==1) {
                        assert(lua_istable(t,copy+1) && lua_islightuserdata(t,copy+2));
                        lua_gc(L,LUA_GCCOLLECT);
                        lua_getfield(t,copy+1,"a");
                        lua_getfield(t,copy+1,"b");
                        lua_getfield(t,copy+1,"=w");
                        assert(lua_tointeger(t,-3)==1 && lua_tointeger(t,-2)==2);
                        assert(i==3 ? lua_tointeger(t,-1)==3 : lua_isnil(t,-1));
                    }
                }
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void position_replacements(void) {
    static const struct {const char *args; int normal,denied,position;} cases[]={
        {"'a','()','%1'",0,6,1},
        {"'abcd','()(','%1'",0,6,1},
        {"'abcd','()(','%2'",6,5,0},
        {"'abcd','()(','%1%2'",6,6,1},
        {"'abcdefghijklmnop','abcdefghijkl()','%1'",0,6,13},
        {"'abcd','()','%%1'",0,5,0},
        {"'abcd','()','%0'",0,0,0},
        {"'abcd','()','%1',0",0,0,0},
        {"'abcd','()','%1',1",0,7,1},
        {"'abcd','()','%1',1,'1'",0,7,0},
        {"'abcd','()','%1%2',1,'1'",8,7,0}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"string.gsub(%s)",cases[i].args);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            assert(n==(deny ? cases[i].denied : cases[i].normal));
            if (!n) assert(status==LUA_OK && !state.denied);
            else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                if (cases[i].position) {
                    assert(lua_isinteger(t,n-1) && lua_tointeger(t,n-1)==cases[i].position);
                    assert(lua_islightuserdata(t,n-2));
                } else assert(lua_islightuserdata(t,n-1));
            } else {
                assert(status==LUA_ERRRUN && lua_rawequal(t,n-1,n));
                assert(lua_islightuserdata(t,n-2));
                assert(!strcmp(lua_tostring(t,n),i==10 ? "w:1: invalid capture index %2" :
                    "w:1: unfinished capture"));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void partial_replacements(void) {
    position_replacements();
    static const struct {const char *args; int normal,denied;} cases[]={
        {"'a','[',123",6,5},
        {"'a','a',27918166",0,5},
        {"'abcd','(ab)(',function() end",8,6},
        {"'abcd','(ab)(',{}",0,5},
        {"'abcd','(',function() end",7,6},
        {"'abcd','(',{}",6,5},
        {"'abcd','()(',function() end",8,7},
        {"'abcd','()(',{}",0,0}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"string.gsub(%s)",cases[i].args);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            assert(n==(deny ? cases[i].denied : cases[i].normal));
            if (!n) assert(status==LUA_OK && !state.denied);
            else {
                assert(lua_islightuserdata(t,4));
                if (i<2) assert(lua_isinteger(t,3));
                if (lua_isfunction(t,3)) assert(lua_rawequal(t,3,5));
                if (i==6) assert(lua_tointeger(t,6)==1);
                if (deny) {
                    assert(status==LUA_ERRMEM && state.denied==2);
                    assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                } else {
                    assert(status==LUA_ERRRUN && lua_rawequal(t,n-1,n));
                    assert(!strcmp(lua_tostring(t,n),i ? "w:1: unfinished capture" :
                        "w:1: malformed pattern (missing ']')"));
                    if (i==2) assert(!strcmp(lua_tostring(t,6),"ab"));
                }
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void sequence_reservation_slots(void) {
    static const struct {const char *call; size_t part; int count;} cases[]={
        {"create(4,9)",16*24+8,4},
        {"create(4,9)",4*9+4,4},
        {"pack(11,nil,33,44)",24,6},
        {"pack(11,nil,33,44)",4*9+4,6},
        {"pack()",24,2},
        {"pack(11,nil,33,44)",0,3},
        {"pack()",0,3},
        {"pack(11,nil,33,'n')",0,0}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_TABLIBK,0);
        lua_State *t=lua_newthread(L);
        char source[80];
        int size=snprintf(source,sizeof(source),"table.%s",cases[i].call);
        assert(size>0 && (size_t)size<sizeof(source));
        assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
        if (cases[i].part) state.deny_part=cases[i].part;
        else state.reject_tag=LUA_TSTRING;
        int n,status=lua_resume(t,L,0,&n);
        state.reject_tag=state.deny_part=0;
        assert(n==cases[i].count);
        if (!n) assert(status==LUA_OK && !state.denied);
        else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(t,n),"not enough memory"));
            if (cases[i].part) {
                assert(state.denied==cases[i].part && lua_istable(t,n-1));
                lua_pushnil(t);assert(!lua_next(t,n-1));
                if (n==6) assert(lua_isnil(t,2) && lua_tointeger(t,4)==44);
                lua_pushinteger(t,73);lua_rawseti(t,n-1,1);
                assert(lua_rawgeti(t,n-1,1)==LUA_TNUMBER && lua_tointeger(t,-1)==73);
            } else {
                assert(state.denied==2 && lua_istable(t,1));
                assert(lua_isinteger(t,2) && lua_tointeger(t,2)==(i==5 ? 4 : 0));
                assert(lua_getfield(t,1,"n")==LUA_TNIL);
                if (i==5) {
                    assert(lua_rawgeti(t,1,1)==LUA_TNUMBER && lua_tointeger(t,-1)==11);
                    assert(lua_rawgeti(t,1,2)==LUA_TNIL);
                    assert(lua_rawgeti(t,1,3)==LUA_TNUMBER && lua_tointeger(t,-1)==33);
                    assert(lua_rawgeti(t,1,4)==LUA_TNUMBER && lua_tointeger(t,-1)==44);
                }
            }
        }
        lua_close(L);
        assert(!state.live);
    }
}

static int preformat_calls,preformat_mode;

static int preformat_tostring(lua_State *L) {
    ++preformat_calls;
    if (preformat_mode==3) {lua_pushinteger(L,73);return lua_error(L);}
    if (preformat_mode==7) {
        lua_gc(L,LUA_GCCOLLECT);
        lua_getglobal(L,"string");lua_getfield(L,-1,"format");lua_remove(L,-2);
        char fill[1025];memset(fill,'Z',sizeof(fill));
        lua_pushlstring(L,fill,sizeof(fill));lua_call(L,1,1);
    } else lua_pushliteral(L,"Z");
    return 1;
}

static void preformat_slots(void) {
    for (int mode=0;mode<8;++mode) {
        for (int fail=0;fail<4;++fail) {
            if (fail==3 && mode!=2 && mode!=5 && mode!=6) continue;
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            lua_getglobal(t,"string");lua_getfield(t,-1,"format");lua_remove(t,-2);
            char fill[1537];memset(fill,'X',sizeof(fill));
            if (mode!=5 && mode!=6) {
                fill[905]='%';fill[906]=mode==1 ? 'Z' : mode==4 ? 'd' : 's';
            }
            lua_pushlstring(t,fill,mode==5 ? 1536 : mode==6 ? 1537 : 907);
            if (mode) {
                lua_newtable(t);lua_newtable(t);lua_pushcfunction(t,preformat_tostring);
                lua_setfield(t,-2,"__tostring");lua_setmetatable(t,-2);
            }
            preformat_calls=0;preformat_mode=mode;
            state.reject_tag=fail==1 ? LUA_TUSERDATA : 0;
            state.deny_part=fail==2 ? 1536 : 0;
            state.watch_stack=1536;
            state.refuse_shrink=fail==3;
            state.limit=fail==3 ? 1536 : 0;
            int n,top=mode ? 2 : 1;
            int status=lua_resume(t,L,top,&n);
            state.reject_tag=state.deny_part=state.refuse_shrink=state.limit=0;
            int calls=(mode==2 || mode==3 || mode==7) && fail!=1 && fail!=2;
            assert(preformat_calls==calls);
            if (fail) {
                assert(status==LUA_ERRMEM && n==top+(fail==1 ? 1 : 3));
                if (fail!=1) assert(lua_type(t,top+1)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else if (mode==0 || mode==1 || mode==4) {
                assert(status==LUA_ERRRUN && n==(mode==4 ? 7 : 5));
                assert(lua_type(t,top+1)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
                assert(strstr(lua_tostring(t,n),mode==0 ? "no value" :
                    mode==1 ? "invalid conversion" : "number expected"));
            } else if (mode==3) {
                assert(status==LUA_ERRRUN && lua_tointeger(t,n)==73);
            } else {
                assert(status==LUA_OK && n==1);
                size_t len=mode==2 ? 906 : mode==7 ? 1930 : mode==5 ? 1536 : 1537;
                assert(lua_rawlen(t,1)==len);
                if (mode==5) assert(state.resized==1537);
                if (mode==6) assert(state.resized==2304);
            }
            assert(lua_closethread(t,L)==status);
            lua_close(L);
            assert(!state.live);
        }
    }
    /* A Lua callback runs inside the same exchange. Recover from an
     * inner invalid conversion and use both active boxes again. */
    Ledger state={0};
    lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
    assert(!luaL_dostring(L,
        "local p=string.rep('x',905);local f=p..'%s';"
        "local t=setmetatable({},{__tostring=function() "
        "collectgarbage(); assert(not pcall(string.format,p..'%Z',1)); "
        "return string.format(f,'y') end});"
        "assert(string.format(f,t)==p..p..'y');"
        "assert(not pcall(string.format,p..'%d',false));"
        "assert(string.format(f,'z')==p..'z')"));
    lua_close(L);
    assert(!state.live);
}

static void quote_buffer_slots(void) {
    for (int mode=0;mode<4;mode++) for (int refuse=0;refuse<2;refuse++) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"string");lua_getfield(t,-1,"format");lua_remove(t,-2);
        char text[1600];
        if (mode<2) {
            lua_pushliteral(t,"%q");
            memset(text,mode==0 ? 'X' : '"',sizeof(text));
            lua_pushlstring(t,text,mode==0 ? sizeof(text) : sizeof(text)/2);
        } else {
            memset(text,'X',607);
            strcpy(text+607,mode==2 ? "%123f" : "%123456789012345678901f");
            lua_pushstring(t,text);lua_pushinteger(t,4);
        }
        state.watch_stack=1536;
        state.limit=refuse ? 1536 : 0;
        if (mode>=2 && refuse) state.deny_part=1536;
        int n,status=lua_resume(t,L,2,&n);
        state.limit=state.deny_part=0;
        if (mode<2) assert(state.resized==2304);
        if (mode==3) {
            assert(status==LUA_ERRRUN && n==5 && lua_islightuserdata(t,3));
            assert(!state.denied && strstr(lua_tostring(t,n),"too long"));
        } else if (refuse) {
            assert(status==LUA_ERRMEM && n==5 && lua_type(t,3)==LUA_TUSERDATA);
            assert(state.denied==(mode==2 ? 1536 : 2304));
            assert(lua_rawequal(t,4,5) && !strcmp(lua_tostring(t,5),"not enough memory"));
        } else if (mode==2) {
            assert(status==LUA_ERRRUN && n==5 && lua_type(t,3)==LUA_TUSERDATA);
            assert(strstr(lua_tostring(t,n),"invalid conversion specification"));
        } else assert(status==LUA_OK && n==1 && lua_rawlen(t,1)==1602);
        assert(lua_closethread(t,L)==status);
        lua_close(L);assert(!state.live);
    }
}

static void format_buffer_slots(void) {
    quote_buffer_slots();
    preformat_slots();
    static const struct {size_t prefix;const char *item;size_t output;int box,operand;} cases[]={
        {904,"%d",1,0,0},{905,"%d",1,1,0},
        {606,"%f",8,0,0},{607,"%f",8,1,0},
        {900,"%s",130,1,1},{900,"%9s",130,1,1},
        {900,"%.9s",9,0,0},{905,"%s",130,1,0},{905,"%%",1,0,0}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        for (int fail=0;fail<4;++fail) {
            if (!cases[i].box && fail) continue;
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            lua_getglobal(t,"string");lua_getfield(t,-1,"format");lua_remove(t,-2);
            char fill[920];memset(fill,'X',sizeof(fill));
            strcpy(fill+cases[i].prefix,cases[i].item);
            lua_pushstring(t,fill);
            if (i<2) lua_pushinteger(t,1);
            else if (i<4) lua_pushnumber(t,1.5);
            else lua_pushlstring(t,fill,130);
            assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==LUA_TNIL);
            lua_pop(L,1);
            state.reject_tag=fail==1 ? LUA_TUSERDATA : 0;
            state.deny_part=fail==2 ? 1536 : 0;
            state.watch_stack=1536;
            state.refuse_shrink=fail==3;
            int n,status=lua_resume(t,L,2,&n);
            state.reject_tag=state.deny_part=state.refuse_shrink=0;
            int promoted=cases[i].box && fail!=1;
            assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==(promoted ? LUA_TTABLE : LUA_TNIL));
            if (fail) {
                int operand=cases[i].operand && fail!=3;
                assert(n==3+2*promoted+operand && status==LUA_ERRMEM);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                if (operand) assert(lua_tostring(t,2)==lua_tostring(t,3+promoted));
                if (promoted) assert(lua_type(t,3)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
                assert(lua_closethread(t,L)==LUA_ERRMEM);
            } else {
                assert(status==LUA_OK && n==1);
                size_t len=cases[i].prefix+cases[i].output;
                assert(lua_rawlen(t,1)==len && state.resized==(promoted ? len+1 : 0));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void date_buffer_slots(void) {
    format_buffer_slots();
    for (int mode=0;mode<7;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_OSLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"os");lua_getfield(t,-1,"date");lua_remove(t,-2);
        char fill[1026];memset(fill,'X',sizeof(fill));
        size_t prefix=mode==0 ? 774 : mode==5 ? 1023 : 775;
        fill[0]='!';
        if (mode!=6) {fill[prefix+1]='%';fill[prefix+2]='Y';}
        lua_pushlstring(t,fill,prefix+(mode==6 ? 1 : 3));
        lua_pushinteger(t,0);
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==LUA_TNIL);
        lua_pop(L,1);
        state.reject_tag=mode==2 ? LUA_TUSERDATA : 0;
        state.deny_part=mode==3 ? 1536 : 0;
        state.watch_stack=1536;
        state.refuse_shrink=mode==4;
        int n,status=lua_resume(t,L,2,&n);
        state.reject_tag=state.deny_part=state.refuse_shrink=0;
        int promoted=mode!=0 && mode!=2 && mode!=6;
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==(promoted ? LUA_TTABLE : LUA_TNIL));
        if (mode>=2 && mode<=4) {
            assert(n==(mode==2 ? 3 : 5) && status==LUA_ERRMEM);
            assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            if (promoted) assert(lua_type(t,3)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
            assert(lua_closethread(t,L)==LUA_ERRMEM);
        } else {
            assert(status==LUA_OK && n==1);
            size_t len=prefix+(mode==6 ? 0 : 4);
            assert(lua_rawlen(t,1)==len && state.resized==(promoted ? len+1 : 0));
            if (mode!=6) assert(!strcmp(lua_tostring(t,1)+prefix,"1970"));
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void date_table_slots(void) {
    date_buffer_slots();
    sequence_reservation_slots();
    static const char *calls[]={
        "os.date('!*t',0)",
        "os.date('!*t',0,'year')",
        "os.date('!*t',0,'year','month','day','hour','min','sec')",
        "os.date('!*t',0,'year','month','day','hour','min','sec','yday','wday')",
        "os.date('!*t',0,'year','month','day','hour','min','sec','yday','wday','isdst')",
        "os.time({year=1970,month=1,day=1,hour=0,min=0,sec=0,isdst=false},47)"
    };
    static const int inputs[]={2,3,8,10,11,0};
    for (int mode=0;mode<9;++mode) {
        int i=mode<6 ? mode : mode==8 ? 5 : 0;
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_OSLIBK,0);
        lua_State *t=lua_newthread(L);
        assert(!luaL_loadbuffer(t,calls[i],strlen(calls[i]),"=w"));
        if (mode<6) state.reject_tag=LUA_TSTRING;
        else if (mode==6) state.reject_tag=LUA_TTABLE;
        else state.deny_part=16*24+8;
        int n,status=lua_resume(t,L,0,&n);
        state.reject_tag=state.deny_part=0;
        if (mode==4) assert(status==LUA_OK && !n && !state.denied);
        else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(t,n),"not enough memory"));
            if (mode<6) {
                assert(state.denied==2 && n==inputs[i]+3 && lua_istable(t,n-2));
                if (mode==3) assert(lua_isboolean(t,n-1) && !lua_toboolean(t,n-1));
                else assert(lua_tointeger(t,n-1)==(mode==0 ? 1970 : 1));
            } else if (mode==6) assert(n==3);
            else if (mode==7) {
                assert(n==4 && lua_istable(t,3));
                lua_pushnil(t);assert(!lua_next(t,3));
                lua_pushinteger(t,19);lua_setfield(t,3,"ok");
                assert(lua_getfield(t,3,"ok")==LUA_TNUMBER && lua_tointeger(t,-1)==19);
            } else {
                assert(n==5 && lua_istable(t,1) && lua_rawequal(t,1,4));
                assert(lua_isinteger(t,2) && !strcmp(lua_tostring(t,3),"wday"));
            }
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void time_field_slots(void) {
    date_table_slots();
    static const struct {const char *args,*message;int field,denied;} cases[]={
        {"{},47","field 'year' missing in date table",LUA_TNIL,2},
        {"{year=true},47","field 'year' is not an integer",LUA_TBOOLEAN,3},
        {"{year=1970}","field 'month' missing in date table",LUA_TNIL,2},
        {"{year=1970,month=1,day='bad'}","field 'day' is not an integer",LUA_TSTRING,3},
        {"{year=9223372036854775807}","field 'year' is out-of-bound",LUA_TNUMBER,3},
        {"{year=1970,month=1,day=1,hour=false}","field 'hour' is not an integer",LUA_TBOOLEAN,3},
        {"{year=1970,month=1,day=1}",NULL,LUA_TNONE,2},
        {"{year=1970,month=1,day=1,hour=0,min=0,sec=0,isdst=false,yday=1,wday=1}",NULL,LUA_TNONE,0}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_OSLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"os.time(%s)",cases[i].args);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!n) {
                assert(status==LUA_OK && !state.denied);
                assert(deny ? !cases[i].denied : !cases[i].message);
            } else {
                assert(lua_istable(t,1));
                if (deny) {
                    assert(n==cases[i].denied && status==LUA_ERRMEM && state.denied==2);
                    assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                    if (n==3) assert(lua_type(t,2)==cases[i].field);
                } else {
                    assert(n==4 && status==LUA_ERRRUN && lua_rawequal(t,3,4));
                    assert(lua_type(t,2)==cases[i].field);
                    char message[128];
                    snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                    assert(!strcmp(lua_tostring(t,4),message));
                }
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void date_format_slots(void) {
    time_field_slots();
    static const struct {const char *call,*description;} cases[]={
        {"date('!*t',9223372036854775807)",NULL},
        {"date('!%Q',0)","invalid conversion specifier '%Q'"},
        {"date('!%Eqtest',0)","invalid conversion specifier '%Eqtest'"},
        {"date('!%OQ',0)","invalid conversion specifier '%OQ'"},
        {"date('!%Y%',0)","invalid conversion specifier '%'"},
        {"date('!%E',0)","invalid conversion specifier '%E'"},
        {"date('!%s',0)","invalid conversion specifier '%s'"},
        {"date('!%Q\\0later',0)","invalid conversion specifier '%Q'"},
        {"date('!%\\255x',0)","invalid conversion specifier '%\377x'"}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_OSLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"os.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (i) assert(lua_islightuserdata(t,3));
            if (deny) {
                assert(n==(i ? 4 : 3) && status==LUA_ERRMEM && state.denied==2);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                assert(n==(i ? 6 : 4) && status==LUA_ERRRUN && lua_rawequal(t,n-1,n));
                if (i) {
                    char message[144];
                    snprintf(message,sizeof(message),"w:1: bad argument #1 to 'date' (%s)",cases[i].description);
                    assert(!strcmp(lua_tostring(t,4),cases[i].description));
                    assert(!strcmp(lua_tostring(t,n),message));
                } else assert(!strcmp(lua_tostring(t,n),"w:1: date result cannot be represented in this installation"));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void calendar_error_slots(void) {
    date_format_slots();
    static const struct {const char *call,*message; int normal,denied;} cases[]={
        {"time(false)","bad argument #1 to 'time' (table expected, got boolean)",4,2},
        {"difftime()","bad argument #1 to 'difftime' (number expected, got no value)",3,1},
        {"difftime('1')","bad argument #2 to 'difftime' (number expected, got no value)",4,2},
        {"difftime(1.5,0)","bad argument #1 to 'difftime' (number has no integer representation)",4,3},
        {"difftime('2',false)","bad argument #2 to 'difftime' (number expected, got boolean)",5,3},
        {"date(false,true)","bad argument #1 to 'date' (string expected, got boolean)",5,3},
        {"date(73124,1.5)","bad argument #2 to 'date' (number has no integer representation)",4,3},
        {"date('!%Y',false)","bad argument #2 to 'date' (number expected, got boolean)",5,3},
        {"date(73124,0)",NULL,0,3},
        {"setlocale(false,false)","bad argument #1 to 'setlocale' (string expected, got boolean)",5,3},
        {"setlocale(nil,true)","bad argument #2 to 'setlocale' (string expected, got boolean)",5,3},
        {"setlocale('C','foo')","bad argument #2 to 'setlocale' (invalid option 'foo')",5,3},
        {"setlocale(73124,32467)","bad argument #2 to 'setlocale' (invalid option '32467')",5,3},
        {"setlocale(73124)",NULL,0,2},
        {"setlocale('C','time')",NULL,0,0},
        {"date('!%Y',0)",NULL,0,4}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_OSLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"os.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            assert(n==(deny ? cases[i].denied : cases[i].normal));
            if (!n) assert(status==LUA_OK && !state.denied);
            else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                if (i==15) assert(lua_islightuserdata(t,3));
            } else {
                char message[144];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && lua_rawequal(t,n-1,n));
                assert(!strcmp(lua_tostring(t,n),message));
            }
            if (i==6 || i==12) assert(lua_type(t,1)==(deny ? LUA_TNUMBER : LUA_TSTRING));
            if (i==12) assert(lua_type(t,2)==(deny ? LUA_TNUMBER : LUA_TSTRING));
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void iterator_error_slots(void) {
    static const struct {const char *pattern; int normal,denied;} cases[]={
        {"(",3,2},{"(ab)(",4,2},{"()(",4,3},{"[",3,2},{"()(..)",0,3},{"(.)(.)",0,2}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_getglobal(L,"string");lua_getfield(L,-1,"gmatch");lua_remove(L,-2);
            lua_pushliteral(L,"abcd");lua_pushstring(L,cases[i].pattern);
            lua_call(L,2,1);lua_setglobal(L,"iter");
            lua_State *t=lua_newthread(L);
            assert(!luaL_loadbuffer(t,"iter(42)",8,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            assert(n==(deny ? cases[i].denied : cases[i].normal));
            if (!n) assert(status==LUA_OK && !state.denied);
            else {
                assert(lua_tointeger(t,1)==42);
                if (i==2 || i==4) assert(lua_tointeger(t,2)==1);
                if (deny) {
                    assert(status==LUA_ERRMEM && state.denied==2);
                    assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                } else {
                    assert(status==LUA_ERRRUN && lua_rawequal(t,n-1,n));
                    assert(!strcmp(lua_tostring(t,n),i==3 ? "w:1: malformed pattern (missing ']')" :
                        "w:1: unfinished capture"));
                    if (i==1) assert(!strcmp(lua_tostring(t,2),"ab"));
                }
            }
            if (i==1 || i==4) {
                lua_getglobal(L,"iter");
                assert(!lua_pcall(L,0,LUA_MULTRET,0));
                if (i==1) assert(lua_gettop(L)==1);
                else assert(lua_gettop(L)==3 && lua_tointeger(L,2)==3 && !strcmp(lua_tostring(L,3),"cd"));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void capture_error_slots(void) {
    calendar_error_slots();
    iterator_error_slots();
    partial_replacements();
    static const struct {const char *call; int normal,refused;} cases[]={
        {"gsub('abcd','(..)(..)',function() end)",0,6},
        {"gsub('abcd','(..)(..)',{})",0,5},
        {"gsub('abcd','()(..)',function() end)",0,7},
        {"match('abcd','(..)(..)')",0,3},
        {"find('abcd','(..)(..)')",0,5},
        {"match('abcd','()(.)(.)')",0,4},
        {"find('abcd','(')",6,5},
        {"find('abcd','(ab)(')",7,5},
        {"match('abcd','(ab)(')",5,3}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"string.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (deny) {
                assert(status==LUA_ERRMEM && n==cases[i].refused && state.denied==2);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
                if (i<3) assert(lua_islightuserdata(t,4));
                if (i==0 || i==2) assert(lua_rawequal(t,3,5));
                if (i==2) assert(lua_tointeger(t,6)==1);
                if (i==5) assert(lua_tointeger(t,3)==1);
            } else {
                assert(n==cases[i].normal && status==(n ? LUA_ERRRUN : LUA_OK));
                if (n) {
                    assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),"w:1: unfinished capture"));
                    if (i>=7) assert(!strcmp(lua_tostring(t,n-2),"ab"));
                }
            }
            if (cases[i].call[0]=='f' && n) {
                assert(lua_tointeger(t,3)==1 && lua_isinteger(t,4));
                assert(lua_tointeger(t,4)==(i==4 ? 4 : i==6 ? 0 : 2));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void pattern_error_slots(void) {
    static const struct {const char *call,*message; int extra;} cases[]={
        {"gsub('a','a','%')","invalid use of '%' in replacement string",0},
        {"gsub('a','a','%2')","invalid capture index %2",0},
        {"gsub('a','a',{a=true})","invalid replacement value (a boolean)",LUA_TBOOLEAN},
        {"gsub('a','a',function() return {} end)","invalid replacement value (a table)",LUA_TTABLE},
        {"gsub('a','a',function() return coroutine.running() end)","invalid replacement value (a thread)",LUA_TTHREAD},
        {"gsub('a','a',function() return type end)","invalid replacement value (a function)",LUA_TFUNCTION},
        {"gsub('a','a',{a=obj})","invalid replacement value (a userdata)",LUA_TUSERDATA},
        {"gsub('a','[','')","malformed pattern (missing ']')",0},
        {"gsub('a','%','')","malformed pattern (ends with '%')",0},
        {"gsub('a','[',{})","malformed pattern (missing ']')",0},
        {"match('a','(')","unfinished capture",0},
        {"find('a','[')","malformed pattern (missing ']')",0}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK|LUA_COLIBK,0);
            lua_newuserdatauv(L,1,0);lua_setglobal(L,"obj");
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"string.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n,status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            int buffered=cases[i].call[0]=='g';
            int prefix=buffered ? 4+(cases[i].extra!=0) : 2;
            assert(n==prefix+2-deny);
            if (buffered) assert(lua_islightuserdata(t,4));
            if (cases[i].extra) assert(lua_type(t,5)==cases[i].extra);
            if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && lua_rawequal(t,n-1,n));
                assert(!strcmp(lua_tostring(t,n),message));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void format_error_slots(void) {
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"format(2186547)",NULL,0,2},
        {"format()","bad argument #1 to 'format' (string expected, got no value)",3,1},
        {"format('%d',2186547)",NULL,0,4},
        {"format('%s',2186547)",NULL,0,4},
        {"format('%05d',false)","bad argument #2 to 'format' (number expected, got boolean)",6,4},
        {"format('%d')","bad argument #2 to 'format' (no value)",4,3},
        {"format('%s',false)",NULL,0,0},
        {"format('%d%d',1,2.5)","bad argument #3 to 'format' (number has no integer representation)",6,5},
        {"format('%d%f',1,false)","bad argument #3 to 'format' (number expected, got boolean)",7,5},
        {"format('%q',{})","bad argument #2 to 'format' (value has no literal form)",5,4},
        {"format('%.3s','a\\0b')","bad argument #2 to 'format' (string contains zeros)",6,5},
        {"format('%z',0)","invalid conversion '%z' to 'format'",5,4},
        {"format('%100d',1)","invalid conversion specification: '%100d'",5,4},
        {"format('%3q',1)","specifier '%q' cannot have modifiers",5,4},
        {"format('%')","bad argument #2 to 'format' (no value)",4,3},
        {"format('%d%s',1,setmetatable({},{__tostring=function() return false end}))","'__tostring' must return a string",7,6}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[160];
            int size=snprintf(source,sizeof(source),"string.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!cases[i].message && !(deny && cases[i].refused)) {
                assert(status==LUA_OK && !n && !state.denied);
            } else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            if (deny && i==0) assert(lua_type(t,1)==LUA_TNUMBER);
            if (deny && (i==2 || i==3)) assert(lua_islightuserdata(t,3));
            if (i==10 && !deny) assert(lua_rawequal(t,2,4));
            if (i==10 && deny) assert(lua_getmetatable(t,2) && lua_rawequal(t,-1,4));
            if (i==15) assert(lua_isboolean(t,5));
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void pack_error_slots(void) {
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"pack()","bad argument #1 to 'pack' (string expected, got no value)",3,1},
        {"pack('B')","bad argument #2 to 'pack' (number expected, got nil)",6,4},
        {"pack('b',128)","bad argument #2 to 'pack' (integer overflow)",6,5},
        {"pack('B',-1)","bad argument #2 to 'pack' (unsigned overflow)",6,5},
        {"pack('f',true)","bad argument #2 to 'pack' (number expected, got boolean)",7,5},
        {"pack('j',1.2)","bad argument #2 to 'pack' (number has no integer representation)",6,5},
        {"pack('z',2186547)",NULL,0,5},
        {"pack('c7',2186547)",NULL,0,5},
        {"pack('s1',2186547)",NULL,0,5},
        {"pack('c2',2186547)","bad argument #2 to 'pack' (string longer than given size)",6,5},
        {"pack('xxzc2',2186547,'abc')","bad argument #3 to 'pack' (string longer than given size)",7,6},
        {"pack('c2',false)","bad argument #2 to 'pack' (string expected, got boolean)",7,5},
        {"pack('z','a\\0b')","bad argument #2 to 'pack' (string contains zeros)",6,5},
        {"pack('c')","missing size for format option 'c'",5,4},
        {"pack('!3i3',1)","bad argument #1 to 'pack' (format asks for alignment not power of 2)",6,5},
        {"pack('X')","bad argument #1 to 'pack' (invalid next option for option 'X')",5,4},
        {"pack('i0')","integral size (0) out of limits [1,16]",5,4},
        {"packsize('z')","bad argument #1 to 'packsize' (variable-length format)",3,2},
        {"packsize(2186547)","invalid format option '2'",3,2},
        {"packsize('!3i3')","bad argument #1 to 'packsize' (format asks for alignment not power of 2)",3,2},
        {"packsize('I17')","integral size (17) out of limits [1,16]",3,2},
        {"packsize()","bad argument #1 to 'packsize' (string expected, got no value)",3,1}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[96];
            int size=snprintf(source,sizeof(source),"string.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!cases[i].message && !(deny && cases[i].refused)) {
                assert(status==LUA_OK && !n && !state.denied);
            } else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            if (i==9 || i==10) {
                assert(lua_type(t,2)==(deny ? LUA_TNUMBER : LUA_TSTRING));
                int marker=i==9 ? 4 : 5;
                assert(lua_isnil(t,marker-1) && lua_islightuserdata(t,marker));
            }
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void unpack_stack_slots(void) {
    static const char *const option[]={"","B","x","Xh"," ","<","!4","z","s1","I4","Q"};
    for (size_t i=0;i<sizeof(option)/sizeof(*option);i++) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"string");lua_getfield(t,-1,"unpack");lua_remove(t,-2);
        char format[40],data[35];
        memset(format,'B',34);strcpy(format+34,option[i]);memset(data,'A',sizeof(data));
        lua_pushstring(t,format);lua_pushlstring(t,data,sizeof(data));
        state.watch_stack=720;state.limit=720;
        int n,status=lua_resume(t,L,2,&n);
        state.limit=0;
        int reserve=i>=1 && i<=9;
        assert(state.resized==(reserve ? 1040 : 0) && state.denied==state.resized);
        if (!i) {
            assert(status==LUA_OK && n==35 && lua_tointeger(t,35)==35);
        } else {
            assert(status==LUA_ERRRUN && n==(i==9 ? 40 : 38) && lua_gettop(t)==n);
            for (int j=3;j<=36;j++) assert(lua_tointeger(t,j)=='A');
            assert(lua_rawequal(t,n-1,n));
            const char *message=lua_tostring(t,n);
            if (i==9) {
                assert(lua_isfunction(t,37) && lua_istable(t,38));
                assert(!strcmp(message,"stack overflow (not enough stack)"));
            } else if (reserve) assert(!strcmp(message,"stack overflow (too many results)"));
            else assert(strstr(message,"invalid format option"));
        }
        assert(lua_closethread(t,L)==status);
        lua_close(L);assert(!state.live);
    }
}

static void unpack_error_slots(void) {
    unpack_stack_slots();
    static const struct {const char *call,*message; int count,refused;} cases[]={
        {"unpack()","bad argument #1 to 'unpack' (string expected, got no value)",3,1},
        {"unpack('i')","bad argument #2 to 'unpack' (string expected, got no value)",4,2},
        {"unpack('B',2186547)",NULL,0,3},
        {"unpack('B',2186547,true)","bad argument #3 to 'unpack' (number expected, got boolean)",6,4},
        {"unpack('B','abc',5)","bad argument #3 to 'unpack' (initial position out of string)",5,4},
        {"unpack('z','abc')","bad argument #2 to 'unpack' (unfinished string for format 'z')",4,3},
        {"unpack('c2c2','abc')","bad argument #2 to 'unpack' (data string too short)",5,3},
        {"unpack('Bc2c2','abcd')","bad argument #2 to 'unpack' (data string too short)",6,4},
        {"unpack('BBs1','abcd')","bad argument #2 to 'unpack' (data string too short)",6,5},
        {"unpack('BBz','abcd')","bad argument #2 to 'unpack' (unfinished string for format 'z')",6,5},
        {"unpack('BBX','abcd')","bad argument #1 to 'unpack' (invalid next option for option 'X')",6,5},
        {"unpack('BB?', 'abcd')","invalid format option '?'",6,5},
        {"unpack('BBc1','abcd')",NULL,0,5},
        {"unpack('c2c2','abcd')",NULL,0,3}
    };
    for (int deny=0;deny<=1;++deny) {
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
            Ledger state={0};
            lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
            assert(L);
            luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
            lua_State *t=lua_newthread(L);
            char source[96];
            int size=snprintf(source,sizeof(source),"string.%s",cases[i].call);
            assert(size>0 && (size_t)size<sizeof(source));
            assert(!luaL_loadbuffer(t,source,(size_t)size,"=w"));
            if (deny) state.reject_tag=LUA_TSTRING;
            int n;
            int status=lua_resume(t,L,0,&n);
            state.reject_tag=0;
            if (!cases[i].message && !(deny && cases[i].refused)) {
                assert(status==LUA_OK && !n && !state.denied);
            } else if (deny) {
                assert(status==LUA_ERRMEM && state.denied==2 && n==cases[i].refused);
                assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            } else {
                char message[128];
                snprintf(message,sizeof(message),"w:1: %s",cases[i].message);
                assert(status==LUA_ERRRUN && n==cases[i].count);
                assert(lua_rawequal(t,n-1,n) && !strcmp(lua_tostring(t,n),message));
            }
            if (i==3) assert(lua_type(t,2)==(deny ? LUA_TNUMBER : LUA_TSTRING));
            if (i==7) assert(lua_tointeger(t,3)==97);
            if (i==7 && !deny) assert(!strcmp(lua_tostring(t,4),"bc"));
            if (i>=8 && i<=11) assert(lua_tointeger(t,3)==97 && lua_tointeger(t,4)==98);
            lua_close(L);
            assert(!state.live);
        }
    }
}

static void sequence_growth_slots(void) {
    for (int mode=0;mode<7;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_TABLIBK,0);
        lua_State *t=lua_newthread(L);
        /* Reserve the activation before refusing table growth. */
        lua_getglobal(t,"type");lua_pushnil(t);lua_call(t,1,0);
        lua_getglobal(t,"table");
        lua_getfield(t,-1,mode<3 || mode==6 ? "insert" : "move");
        lua_remove(t,-2);
        lua_createtable(t,mode>=2 && mode<6,0);
        if (mode>=2 && mode<6) {
            lua_pushinteger(t,17);
            lua_rawseti(t,-2,1);
        }
        if (mode==6) {
            lua_newtable(t);
            lua_newtable(t);
            lua_pushvalue(t,-1);lua_xmove(t,L,1);
            lua_setfield(t,-2,"__newindex");
            lua_setmetatable(t,-2);
            lua_pushinteger(t,42);
        } else if (mode<3) {
            if (mode) lua_pushinteger(t,1);
            lua_pushinteger(t,42);
        } else {
            lua_pushinteger(t,1);
            lua_pushinteger(t,1);
            lua_pushinteger(t,mode==3 ? 2 : mode==4 ? 1 : 2048);
            if (mode>=4) lua_newtable(t);
        }
        int nargs=lua_gettop(t)-1,n;
        state.reject=1;
        int status=lua_resume(t,L,nargs,&n);
        state.reject=0;
        int copied=mode>=2 && mode<6;
        assert(status==LUA_ERRMEM && n==nargs+copied+2);
        assert(!strcmp(lua_tostring(t,n),"not enough memory"));
        lua_gc(L,LUA_GCCOLLECT);
        if (copied) assert(lua_tointeger(t,n-2)==17 && lua_rawlen(t,1)==1);
        if (mode==6) {
            lua_pushvalue(t,n-1);lua_xmove(t,L,1);
            assert(lua_rawequal(L,-1,-2));
        } else {
            assert(lua_rawequal(t,n-1,mode==4 || mode==5 ? 5 : 1));
        }
        int index=mode==2 || mode==3 ? 2 : mode==5 ? 2048 : 1;
        assert(lua_rawgeti(t,n-1,index)==LUA_TNIL);
        lua_close(L);
        assert(!state.live);
    }
}

static int denied_write(lua_State *L) {
    int mode=(int)lua_tointeger(L,lua_upvalueindex(1));
    void *ud=NULL;
    lua_getallocf(L,&ud);
    Ledger *state=ud;
    lua_newtable(L);
    if (mode==0 || mode==1) lua_pushinteger(L,1);
    if (mode==2 || mode==3) {
        lua_pushstring(L,"field_name");
        lua_pop(L,1);
    }
    if (mode==6 || mode==7) lua_pushnil(L);
    if (mode==8) lua_pushnumber(L,NAN);
    if (mode==9) {
        lua_newtable(L);
        lua_newtable(L);
        lua_setfield(L,-2,"__newindex");
        lua_setmetatable(L,1);
    }
    lua_pushinteger(L,42);
    state->reject=mode<=5 || mode==9;
    switch (mode) {
    case 0: case 6: case 8: lua_settable(L,1); break;
    case 1: case 7: lua_rawset(L,1); break;
    case 2: lua_setfield(L,1,"field_name"); break;
    case 3: lua_setglobal(L,"field_name"); break;
    case 4: case 9: lua_seti(L,1,1); break;
    case 5: lua_rawseti(L,1,1); break;
    }
    abort();
}

static void setter_failure_slots(void) {
    static const int expected[]={5,4,5,5,4,3,6,5,6,4};
    for (int mode=0;mode<10;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        lua_State *t=lua_newthread(L);
        lua_pushinteger(t,mode);
        lua_pushcclosure(t,denied_write,1);
        int n,status=lua_resume(t,L,0,&n);
        state.reject=0;
        assert(n==expected[mode] && n==lua_gettop(t));
        if (mode>=6 && mode<=8) {
            assert(status==LUA_ERRRUN && lua_rawequal(t,n-1,n));
            assert(!strcmp(lua_tostring(t,n),mode==8 ? "table index is NaN" : "table index is nil"));
        } else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(t,n),"not enough memory"));
        }
        int last=n-(status==LUA_ERRMEM ? 1 : 2);
        if (mode==1 || mode==5 || mode==7) {
            assert(lua_tointeger(t,last)==42);
        } else if (mode==3) {
            lua_pushglobaltable(t);
            assert(lua_rawequal(t,last,-1));
        } else if (mode==9) {
            assert(lua_getmetatable(t,1));
            lua_getfield(t,-1,"__newindex");
            assert(lua_rawequal(t,last,-1));
        } else assert(lua_rawequal(t,last,1));
        lua_close(L);
        assert(!state.live);
    }
}

static void pack_option_errors(void) {
    static const struct {const char *call,*body;} cases[]={
        {"packsize('Xc')","missing size for format option 'c'"},
        {"packsize('X!0')","integral size (0) out of limits [1,16]"},
        {"packsize('X\\0')","bad argument #1 to 'packsize' (invalid next option for option 'X')"},
        {"packsize('i2147483648')","integral size (-2147483648) out of limits [1,16]"},
        {"packsize('c999999999999999999999')","invalid format option '9'"},
        {"packsize('B\\255')","invalid format option '\377'"},
        {"pack('X\\128')","invalid format option '\200'"},
        {"unpack('B\\255','x')","invalid format option '\377'"}
    };
    Ledger state={0};
    lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        char source[96],expected[132];
        int len=snprintf(source,sizeof(source),"string.%s",cases[i].call);
        assert(len>0 && (size_t)len<sizeof(source));
        snprintf(expected,sizeof(expected),"w:1: %s",cases[i].body);
        assert(!luaL_loadbuffer(L,source,(size_t)len,"=w"));
        assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L,-1),expected));
        lua_pop(L,1);
    }
    lua_close(L);
    assert(!state.live);
}

static void format_validation_order(void) {
    static const struct {const char *form,*detail; int result;} cases[]={
        {"%+u","bad argument #2 to 'format' (number expected, got table)",0},
        {"%100f","bad argument #2 to 'format' (number expected, got table)",0},
        {"%100a","invalid conversion specification: '%100a'",0},
        {"%#c","invalid conversion specification: '%#c'",0},
        {"%100s","invalid conversion specification: '%100s'",1},
        {"%+s","bad argument #2 to 'format' (string contains zeros)",2},
        {"%000000000000000000000s","invalid format (too long)",0}
    };
    Ledger state={0};
    lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
    assert(!luaL_dostring(L,
        "obj=setmetatable({},{__tostring=function() calls=calls+1; return text end})"));
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_pushinteger(L,0);lua_setglobal(L,"calls");
        if (cases[i].result==2) lua_pushlstring(L,"N\0L",3);
        else lua_pushliteral(L,"value");
        lua_setglobal(L,"text");
        lua_State *t=lua_newthread(L);
        char source[96],expected[128];
        int len=snprintf(source,sizeof(source),"string.format('%s',obj)",cases[i].form);
        assert(len>0 && (size_t)len<sizeof(source));
        snprintf(expected,sizeof(expected),"w:1: %s",cases[i].detail);
        assert(!luaL_loadbuffer(t,source,(size_t)len,"=w"));
        int n;
        assert(lua_resume(t,L,0,&n)==LUA_ERRRUN);
        assert(!strcmp(lua_tostring(t,n),expected));
        lua_getglobal(L,"calls");
        assert(lua_tointeger(L,-1)==!!cases[i].result);
        if (cases[i].result) {
            assert(n==6 && lua_islightuserdata(t,3));
            lua_getglobal(t,"text");
            assert(lua_rawequal(t,4,-1));
        }
        lua_pop(L,2);
    }
    lua_close(L);
    assert(!state.live);
}

static void utf8_promotion(void) {
    for (int mode=0;mode<6;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_UTF8LIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"utf8");lua_getfield(t,-1,"char");lua_remove(t,-2);
        int count=mode==5 ? 170 : 171;
        assert(lua_checkstack(t,count+12));
        for (int i=0;i<count;++i) lua_pushinteger(t,0x7fffffff);
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==LUA_TNIL);
        lua_pop(L,1);
        state.reject_tag=mode==1 ? LUA_TUSERDATA : mode==4 ? LUA_TSTRING : 0;
        state.deny_part=mode==2 ? 1536 : 0;
        state.watch_stack=1536;
        state.refuse_shrink=mode==3;
        int n,status=lua_resume(t,L,count,&n);
        state.reject_tag=state.deny_part=state.refuse_shrink=0;
        int promoted=mode==0 || mode==2 || mode==3;
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==(promoted ? LUA_TTABLE : LUA_TNIL));
        if (mode==0 || mode==5) {
            assert(status==LUA_OK && n==1 && lua_rawlen(t,1)==(size_t)count*6);
            assert(state.resized==(mode==0 ? 1027u : 0u));
        } else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(t,n),"not enough memory"));
            assert(n==count+(mode==2 ? 4 : mode==3 ? 3 : 2));
            if (mode==1 || mode==2) {
                int pos=count+1+promoted;
                assert(lua_type(t,pos)==LUA_TSTRING && lua_rawlen(t,pos)==6);
            }
            if (mode==2 || mode==3) {
                assert(lua_type(t,count+1)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
            }
            if (mode==4) assert(lua_islightuserdata(t,count+1));
            assert(lua_closethread(t,L)==LUA_ERRMEM);
        }
        lua_close(L);
        assert(!state.live);
    }
}

static int substitution_number(lua_State *L) {
    void *ud=NULL;
    lua_getallocf(L,&ud);
    Ledger *state=ud;
    state->reject_tag=LUA_TSTRING;
    lua_pushinteger(L,15409218);
    return 1;
}
static void substitution_capture_pressure(void) {
    for (int mode=0;mode<6;mode++) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openlibs(L);
        assert(!luaL_dostring(L,
            "string.rep('P',1100);collectgarbage();collectgarbage();local mt=assert(debug.getregistry()['_UBOX*']);"
            "local old,gc=mt.__close,mt.__gc;closed=0;freed=0;"
            "mt.__close=function(b,e) closed=closed+1;old(b,e) end;"
            "mt.__gc=function(b) freed=freed+1;gc(b) end"));
        int kind=mode/2,guarded=mode%2;
        lua_State *t=guarded ? L : lua_newthread(L);
        lua_getglobal(t,"string");lua_getfield(t,-1,"gsub");lua_remove(t,-2);
        char data[1090];memset(data,'X',1025);memset(data+1025,'a',65);
        lua_pushlstring(t,data,sizeof(data));
        lua_pushliteral(t,"a+");
        if (kind==1) lua_newtable(t);
        else lua_pushcfunction(t,substitution_number);
        if (kind!=2) state.reject_tag=LUA_TSTRING;
        int n=0,status=guarded ? lua_pcall(t,3,2,0) : lua_resume(t,L,3,&n);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM && state.denied);
        assert(!strcmp(lua_tostring(t,-1),"not enough memory"));
        lua_getglobal(L,"closed");
        assert(lua_tointeger(L,-1)==guarded);
        lua_pop(L,1);
        if (guarded) assert(lua_gettop(L)==1);
        else {
            assert(n==(kind==1 ? 5 : 6) && lua_gettop(t)==n);
            assert(lua_type(t,4)==LUA_TUSERDATA);
            assert(lua_getmetatable(t,4));
            luaL_getmetatable(t,"_UBOX*");
            assert(lua_rawequal(t,-2,-1));
            lua_pop(t,2);
            if (!kind) assert(lua_rawequal(t,3,5));
            if (kind==2) assert(lua_tointeger(t,5)==15409218);
            assert(lua_closethread(t,L)==LUA_ERRMEM);
        }
        lua_gc(L,LUA_GCCOLLECT);
        lua_gc(L,LUA_GCCOLLECT);
        lua_getglobal(L,"closed");
        lua_getglobal(L,"freed");
        assert(lua_tointeger(L,-2)==1 && lua_tointeger(L,-1)==1);
        lua_close(L);
        assert(!state.live);
    }
}

static void unchanged_gsub_buffer(void) {
    for (int mode=0;mode<8;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"string");lua_getfield(t,-1,"gsub");lua_remove(t,-2);
        char fill[1025];memset(fill,'X',sizeof(fill));fill[1024]='a';
        lua_pushlstring(t,fill,sizeof(fill));
        const char *source=lua_tostring(t,-1);
        lua_pushstring(t,mode==4 ? "^a" : mode==6 ? "X" : mode==7 ? "z" : "a");
        if (mode==7) lua_pushliteral(t,"42");
        else lua_newtable(t);
        if (mode==5 || mode==6) lua_pushinteger(t,mode==5 ? 0 : 1);
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==LUA_TNIL);
        lua_pop(L,1);
        state.reject_tag=mode==1 ? LUA_TUSERDATA : 0;
        state.deny_part=mode==2 ? 1536 : 0;
        state.watch_stack=1536;
        state.refuse_shrink=mode==3;
        int n,status=lua_resume(t,L,mode==5 || mode==6 ? 4 : 3,&n);
        state.reject_tag=state.deny_part=state.refuse_shrink=0;
        int promoted=mode==0 || mode==2 || mode==3 || mode==7;
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==(promoted ? LUA_TTABLE : LUA_TNIL));
        assert(!state.resized);
        if (mode==1 || mode==2) {
            assert(status==LUA_ERRMEM && n==(mode==1 ? 4 : 6));
            assert(!strcmp(lua_tostring(t,n),"not enough memory"));
            if (promoted) assert(lua_type(t,4)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
            assert(lua_closethread(t,L)==LUA_ERRMEM);
        } else {
            assert(status==LUA_OK && n==2 && lua_tostring(t,1)==source);
            assert(lua_tointeger(t,2)==(mode==4 || mode==5 || mode==7 ? 0 : 1));
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void gsub_promotion(void) {
    substitution_capture_pressure();
    unchanged_gsub_buffer();
    for (int mode=0;mode<12;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"string");lua_getfield(t,-1,"gsub");lua_remove(t,-2);
        int kind=mode/4,fail=mode%4;
        char fill[1025];memset(fill,'X',sizeof(fill));fill[1024]='a';
        lua_pushlstring(t,fill,sizeof(fill));
        lua_pushstring(t,kind==2 ? "()a" : "a");
        if (!kind) lua_pushliteral(t,"42");
        else if (kind==2) lua_pushliteral(t,"%1");
        else {
            lua_newtable(t);
            lua_pushinteger(t,42);lua_setfield(t,-2,"a");
        }
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==LUA_TNIL);
        lua_pop(L,1);
        state.reject_tag=fail==1 ? LUA_TUSERDATA : 0;
        state.deny_part=fail==2 ? 1536 : 0;
        state.watch_stack=1536;
        state.refuse_shrink=fail==3;
        int n,status=lua_resume(t,L,3,&n);
        state.reject_tag=state.deny_part=state.refuse_shrink=0;
        int promoted=fail!=1;
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==(promoted ? LUA_TTABLE : LUA_TNIL));
        if (!fail) {
            assert(status==LUA_OK && n==2 && lua_tointeger(t,2)==1);
            assert(lua_rawlen(t,1)==(kind==2 ? 1028u : 1026u));
            assert(state.resized==lua_rawlen(t,1)+1);
        } else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(t,n),"not enough memory"));
            int operand=kind && fail!=3;
            assert(n==4+2*promoted+operand);
            if (operand) {
                int slot=4+promoted;
                assert(lua_type(t,slot)==LUA_TSTRING);
                assert(!strcmp(lua_tostring(t,slot),kind==2 ? "1025" : "42"));
            }
            if (promoted) assert(lua_type(t,4)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
            assert(lua_closethread(t,L)==LUA_ERRMEM);
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void concat_promotion(void) {
    gsub_promotion();
    for (int mode=0;mode<9;++mode) {
        Ledger state={0};
        lua_State *L=lua_newstate(diagnostic_alloc,&state,1);
        assert(L);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_TABLIBK,0);
        lua_State *t=lua_newthread(L);
        lua_getglobal(t,"table");lua_getfield(t,-1,"concat");lua_remove(t,-2);
        char fill[1024];memset(fill,'X',sizeof(fill));
        int count=mode>=4 ? 2 : 1;
        lua_newtable(t);
        lua_pushlstring(t,fill,mode==8 ? 1022 : 1024);lua_seti(t,-2,1);
        lua_pushinteger(t,count==2 ? 1 : 42);lua_seti(t,-2,2);
        if (count==2) lua_pushliteral(t,"!");
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==LUA_TNIL);
        lua_pop(L,1);
        int fail=mode%4;
        state.reject_tag=fail==1 ? LUA_TUSERDATA : 0;
        state.deny_part=fail==2 ? 1536 : 0;
        state.watch_stack=1536;
        state.refuse_shrink=fail==3;
        int n,status=lua_resume(t,L,count,&n);
        state.reject_tag=state.deny_part=state.refuse_shrink=0;
        int promoted=mode!=8 && fail!=1;
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_UBOX*")==(promoted ? LUA_TTABLE : LUA_TNIL));
        if (!fail) {
            assert(status==LUA_OK && n==1 && lua_rawlen(t,1)==(mode==8 ? 1024u : 1026u));
            assert(state.resized==(mode==8 ? 0u : 1027u));
        } else {
            assert(status==LUA_ERRMEM && !strcmp(lua_tostring(t,n),"not enough memory"));
            int field=count==1 && fail!=3;
            assert(n==count+2*promoted+field+1 && lua_istable(t,1));
            if (count==2) assert(!strcmp(lua_tostring(t,2),"!"));
            if (field) {
                int slot=count+1+promoted;
                assert(lua_type(t,slot)==LUA_TSTRING && !strcmp(lua_tostring(t,slot),"42"));
            }
            if (promoted) {
                assert(lua_type(t,count+1)==LUA_TUSERDATA && lua_rawequal(t,n-1,n));
            }
            assert(lua_closethread(t,L)==LUA_ERRMEM);
        }
        lua_close(L);
        assert(!state.live);
    }
}

static void native_string_quota(void) {
    concat_promotion();
    utf8_promotion();
    format_validation_order();
    pack_option_errors();
    setter_failure_slots();
    sequence_growth_slots();
    unpack_error_slots();
    pack_error_slots();
    capture_error_slots();
    pattern_error_slots();
    format_error_slots();
    dump_error_slots();
    utf8_error_slots();
    random_error_slots();
    extreme_comparisons();
    math_error_slots();
    range_error_slots();
    sequence_error_slots();
    table_constructor_slots();
    concat_field_slots();
    oversized_repetition();
    interrupted_large_results();
    large_string_results();
    grouped_concat_quota();
    guest_concat_quota();
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_STRLIBK|LUA_TABLIBK|LUA_DBLIBK|
                              LUA_OSLIBK|LUA_LOADLIBK,0);
    guest_load_quotas(L,&state);
    native_table_quotas(L,&state);
    display_identity(L);
    long_display_quota(L,&state);
    pattern_quota(L,&state);
    borrowed_text(L,&state);
    static const struct { int result; size_t len; const char *source; } scripts[]={
        {1,128,"return string.rep('a',128)"},
        {1,42,"return string.reverse('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF')"},
        {1,41,"return string.sub('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF',2)"},
        {1,42,"return table.concat({'abcdefghijklmnopqrstuv','wxyz0123456789ABCDEF'})"},
        {1,42,"local s='abcdefghijklmnopqrstuvwxyz0123456789ABCDEF'; "
              "local y=string.upper(s); return y"},
        {1,42,"local s='abcdefghijklmnopqrstuvwxyz0123456789ABCDEF'; "
              "for i=1,4 do s=string.reverse(s) end; return s"},
        {2,42,"return string.match('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF','()(.+)')"},
        {3,42,"return string.find('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF','(.+)')"},
        {1,42,"return string.unpack('c42','abcdefghijklmnopqrstuvwxyz0123456789ABCDEF')"},
        {1,42,"return string.gsub('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF','A','A')"},
        {1,42,"return string.gsub('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF','.+',"
              "function(w) return w end)"},
        {1,15,"return tostring(761249371503287)"},
        {1,59,"return debug.traceback('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF\\0hidden',-1)"},
        {1,46,"return os.date('!abcdefghijklmnopqrstuvwxyz0123456789ABCDEF%Y',0)"},
        {2,56,"return package.searchpath('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF','?.lua')"}
    };
    for (size_t i=0;i<sizeof(scripts)/sizeof(*scripts);++i) {
        assert(!luaL_loadstring(L,scripts[i].source));
        for (int trial=0;trial<2;++trial) {
            lua_pushvalue(L,1);
            state.reject_tag=trial ? 0 : LUA_TSTRING;
            int result=1+scripts[i].result;
            int status=lua_pcall(L,0,result-1,0);
            state.reject_tag=0;
            if (!trial) assert(status==LUA_ERRMEM);
            else {
                assert(status==LUA_OK);
                state.reject=1;
                size_t len;
                const char *text=lua_tolstring(L,result,&len);
                assert(text && len==scripts[i].len);
                assert(text==lua_tostring(L,result));
                state.reject=0;
            }
            lua_settop(L,1);
        }
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
    }
    lua_close(L);
    assert(!state.live);
}

static int push_empty(lua_State *L) {
    lua_pushlstring(L,NULL,0);
    return 1;
}

static int large_callback(lua_State *L) {
    assert(!lua_gettop(L) && lua_checkstack(L,4096));
    lua_gc(L,LUA_GCCOLLECT);
    return 0;
}

#define CATALOG_ROW(F,N) F(N,0) F(N,1) F(N,2) F(N,3) F(N,4) F(N,5) F(N,6) F(N,7)
#define CATALOG_ALL(F) CATALOG_ROW(F,0) CATALOG_ROW(F,1) CATALOG_ROW(F,2) CATALOG_ROW(F,3) CATALOG_ROW(F,4)
static int catalog_value(lua_State *L,int index) {
    if (lua_gettop(L)) assert(lua_checkstack(L,4096));
    lua_pushinteger(L,index);
    return 1;
}
#define CATALOG_FN(N,I) static int catalog_##N##I(lua_State *L) { return catalog_value(L,N*8+I); }
CATALOG_ALL(CATALOG_FN)
#define CATALOG_ENTRY(N,I) catalog_##N##I,
static const lua_CFunction catalog_entries[]={CATALOG_ALL(CATALOG_ENTRY)};
#undef CATALOG_ENTRY
#undef CATALOG_FN
#undef CATALOG_ALL
#undef CATALOG_ROW

static void catalog_hook(lua_State *L,lua_Debug *ar) {
    (void)L;
    assert(ar->event==LUA_HOOKCALL);
}

static void moving_catalog(void) {
    Ledger state={.force_move=1};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    lua_State *other=luaL_newstate();
    assert(L && other);
    lua_State *t=lua_newthread(L);
    lua_setglobal(L,"child");
    static char keys[2*LUA_MINSTACK];
    _Static_assert(sizeof(keys)==sizeof(catalog_entries)/sizeof(*catalog_entries),"catalog size");
    /* Register the same addresses in reverse order in an independent state. */
    for (size_t i=sizeof(keys); i>0; --i) {
        lua_pushcfunction(other,catalog_entries[i-1]);
        lua_pop(other,1);
    }
    state.reject=1;
    for (size_t i=0;i<sizeof(keys);++i) {
        lua_State *s=i%2 ? L : t;
        lua_pushcfunction(s,catalog_entries[i]);
        assert(lua_tocfunction(s,-1)==catalog_entries[i]);
        lua_pushlightuserdata(s,&keys[i]);
        assert(lua_touserdata(s,-1)==&keys[i]);
        lua_pop(s,2);
    }
    state.reject=0;
    lua_pushinteger(t,7);
    lua_pushcclosure(t,catalog_entries[39],1);
    void *up=lua_upvalueid(t,-1,1);
    assert(up);
    lua_sethook(L,catalog_hook,LUA_MASKCALL,0);
    size_t moves=state.moves;
    assert(lua_checkstack(L,4096) && state.moves>moves);
    moves=state.moves;
    assert(lua_closethread(L,NULL)==LUA_OK && state.moves>moves);
    assert(lua_gethook(L)==catalog_hook);
    assert(lua_tocfunction(t,-1)==catalog_entries[39] && lua_upvalueid(t,-1,1)==up);
    lua_call(t,0,1);
    assert(lua_tointeger(t,-1)==39);
    lua_pop(t,1);
    for (size_t i=0;i<sizeof(keys);++i) {
        lua_pushcfunction(other,catalog_entries[i]);
        lua_pushcfunction(L,lua_tocfunction(other,-1));
        lua_pop(other,1);
        lua_call(L,0,1);
        assert(lua_tointeger(L,-1)==(lua_Integer)i);
        lua_pop(L,1);
    }
    lua_close(other);
    lua_pushcfunction(L,catalog_entries[0]);
    lua_pushboolean(L,1);
    lua_call(L,1,0);
    moves=state.moves;
    lua_gc(L,LUA_GCCOLLECT);
    assert(state.moves>moves);
    lua_pushcfunction(L,catalog_entries[39]);
    lua_call(L,0,1);
    assert(lua_tointeger(L,-1)==39);
    lua_pop(L,1);
    lua_pushcfunction(L,large_callback);
    lua_call(L,0,0);
    lua_gc(L,LUA_GCCOLLECT);
    state.reject=1;
    for (size_t i=0;i<sizeof(keys);++i) {
        lua_pushcfunction(t,catalog_entries[i]);
        assert(lua_tocfunction(t,-1)==catalog_entries[i]);
        lua_pushlightuserdata(t,&keys[i]);
        assert(lua_touserdata(t,-1)==&keys[i]);
        lua_pop(t,2);
    }
    state.reject=0;
    lua_close(L);
    assert(!state.live);
}

static int reserve_parent(lua_State *T) {
    lua_State *L=lua_touserdata(T,1);
    assert(lua_gettop(L)==2 && lua_checkstack(L,4000));
    return 0;
}
static int child_reservation(lua_State *L) {
    lua_State *T=lua_newthread(L);
    lua_pushcfunction(T,reserve_parent);
    lua_pushlightuserdata(T,L);
    lua_call(T,1,0);
    return 0;
}
static void callback_capacity(void) {
    for (int prefix=0;prefix<=10;prefix+=5) {
        Ledger state={0};
        lua_State *L=lua_newstate(tracked_alloc,&state,1);
        assert(L);
        for (int i=0;i<prefix;i++) lua_pushinteger(L,i);
        state.watch_stack=720;
        lua_pushcfunction(L,child_reservation);
        lua_pushinteger(L,11);
        lua_call(L,1,0);
        assert(state.resized==(size_t)(4000+prefix+4+5)*16);
        assert(lua_gettop(L)==prefix);
        lua_close(L);
        assert(!state.live);
    }
    for (int prefix=0;prefix<3;prefix++) {
        Ledger state={0};
        lua_State *L=lua_newstate(tracked_alloc,&state,1);
        assert(L);
        for (int i=0;i<prefix;i++) lua_pushinteger(L,i);
        if (prefix) assert(lua_checkstack(L,30));
        state.watch_stack=720;
        lua_pushcfunction(L,large_callback);
        assert(!lua_pcall(L,0,0,0));
        assert(state.resized==(size_t)(4096+prefix+2+5)*16);
        state.watch_stack=state.resized;
        state.resized=0;
        state.refuse_shrink=1;
        lua_gc(L,LUA_GCCOLLECT);
        size_t live=prefix ? (size_t)prefix+32 : 22;
        assert(state.resized==(2*live+5)*16);
        state.resized=0;
        state.refuse_shrink=0;
        lua_gc(L,LUA_GCCOLLECT);
        assert(state.resized==(2*live+5)*16);
        assert(lua_gettop(L)==prefix);
        for (int i=0;i<prefix;i++) assert(lua_tointeger(L,i+1)==i);
        lua_close(L);
        assert(!state.live);
    }
}

static void empty_identity(void) {
    Ledger state={0};
    lua_State *L=lua_newstate(tracked_alloc,&state,1);
    assert(L && lua_checkstack(L,110));
    lua_gc(L,LUA_GCSTOP);
    size_t before=reported_bytes(L);
    const char *data=lua_pushlstring(L,NULL,0);
    const void *id=lua_topointer(L,1);
    assert(data && !*data && id && id!=data);
    assert(reported_bytes(L)==before+25);
    assert(lua_pushstring(L,"")==data && lua_topointer(L,2)==id);
    for (int i=0;i<90;++i) {
        char key[8];
        int n=snprintf(key,sizeof(key),"e%03d",i);
        lua_pushlstring(L,key,(size_t)n);
    }
    assert(state.growth==1 && lua_topointer(L,1)==id && lua_tostring(L,2)==data);
    lua_settop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(state.shrink==1 && lua_topointer(L,1)==id && lua_tostring(L,1)==data);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    for (int via_concat=0;via_concat<=1;via_concat++) {
        lua_pushcfunction(L,via_concat ? concatenate : push_empty);
        state.reject_tag=LUA_TSTRING;
        int status=lua_pcall(L,0,1,0);
        state.reject_tag=0;
        assert(status==LUA_ERRMEM);
        lua_pop(L,1);
    }
    lua_close(L);
    assert(!state.live);
}

static void short_bucket_pressure(void) {
    for (int block=0;block<=1;block++) {
        Ledger state={0};
        lua_State *L=lua_newstate(tracked_alloc,&state,1);
        assert(L && lua_checkstack(L,100));
        lua_gc(L,LUA_GCSTOP);
        size_t before=reported_bytes(L);
        const char *held[80];
        state.block_buckets=block;
        for (int i=0;i<80;++i) {
            char key[8];
            int n=snprintf(key,sizeof(key),"k%03d",i);
            assert(n==4);
            held[i]=lua_pushlstring(L,key,4);
            if (i==77) assert(!state.growth);
            if (i==78) {
                assert(state.growth==(block ? 2 : 1));
                state.block_buckets=0;
            }
        }
        assert(state.growth==(block ? 3 : 1));
        if (!block) assert(reported_bytes(L)==before+80*29+1024);
        for (int i=0;i<80;++i) {
            assert(lua_tolstring(L,i+1,NULL)==held[i]);
            assert(lua_pushlstring(L,held[i],4)==held[i]);
            lua_pop(L,1);
        }
        lua_settop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(state.shrink==1 && lua_tostring(L,1)==held[0]);
        assert(lua_pushliteral(L,"k000")==held[0]);
        lua_close(L);
        assert(!state.live);
    }
}

typedef struct { size_t bytes, requests, handles; } StartupLedger;
static void *startup_alloc(void *ud, void *ptr, size_t old, size_t size) {
    StartupLedger *log=ud;
    if (ptr) {
        assert(log->bytes>=old);
        log->bytes-=old;
    } else if (old==LUA_TTHREAD) {
        assert(size==(log->handles ? 216 : 1624));
        log->handles++;
    }
    if (!size) { free(ptr); return NULL; }
    log->bytes+=size;
    log->requests++;
    void *block=realloc(ptr,size);
    assert(block);
    return block;
}
static int frame_depth(lua_State *L) {
    int n=(int)lua_tointeger(L,1);
    if (n>1) {
        lua_pushcfunction(L,frame_depth);
        lua_pushinteger(L,n-1);
        lua_call(L,1,0);
    }
    return 0;
}
static int identify_caller(lua_State *L) {
    assert(lua_touserdata(L,1)==L);
    assert(!lua_isyieldable(L));
    assert(!lua_pushthread(L));
    assert(lua_tothread(L,-1)==L);
    return 1;
}
static int access_parent(lua_State *L) {
    lua_State *parent=lua_touserdata(L,1);
    assert(parent && parent!=L && lua_gettop(parent)==2);
    assert(lua_tointeger(parent,1)==11 && lua_tothread(parent,2)==L);
    lua_pushliteral(parent,"kept across child collection");
    lua_gc(L,LUA_GCCOLLECT);
    assert(!strcmp(lua_tostring(parent,-1),"kept across child collection"));
    lua_pushinteger(parent,33);
    if (lua_toboolean(L,2)) return luaL_error(L,"child failure");
    return 0;
}
static int edit_parent_capture(lua_State *T) {
    lua_State *parent=lua_touserdata(T,1);
    int index=lua_upvalueindex(1);
    assert(lua_gettop(parent)==2 && lua_tointeger(parent,1)==11);
    assert(lua_tointeger(parent,index)==22);
    lua_pushinteger(parent,88);
    lua_replace(parent,index);
    lua_pushinteger(parent,33);
    lua_gc(T,LUA_GCCOLLECT);
    return 0;
}
static int captured_parent(lua_State *L) {
    lua_State *T=lua_newthread(L);
    lua_pushcfunction(T,edit_parent_capture);
    lua_pushlightuserdata(T,L);
    lua_call(T,1,0);
    assert(lua_tointeger(L,-1)==33);
    assert(lua_tointeger(L,lua_upvalueindex(1))==88);
    return 0;
}
static void reenter_parent(void) {
    lua_State *main=luaL_newstate();
    assert(main);
    lua_pushinteger(main,11);
    lua_State *T=lua_newthread(main);
    for (int fail=0;fail<=1;fail++) {
        lua_pushcfunction(T,access_parent);
        lua_pushlightuserdata(T,main);
        lua_pushboolean(T,fail);
        assert(lua_pcall(T,2,0,0)==(fail ? LUA_ERRRUN : LUA_OK));
        assert(lua_gettop(main)==4 && lua_tointeger(main,4)==33);
        assert(!strcmp(lua_tostring(main,3),"kept across child collection"));
        lua_settop(main,2);
        lua_settop(T,0);
    }
    lua_pushinteger(main,22);
    lua_pushcclosure(main,captured_parent,1);
    lua_pushinteger(main,11);
    lua_call(main,1,0);
    assert(lua_gettop(main)==2);
    lua_close(main);
}
static void direct_child_call(void) {
    lua_State *main=luaL_newstate();
    assert(main);
    luaL_openlibs(main);
    lua_State *T=lua_newthread(main);
    assert(lua_isyieldable(T));
    lua_pushcfunction(T,identify_caller);
    lua_pushlightuserdata(T,T);
    assert(lua_pcall(T,1,1,0)==LUA_OK && lua_tothread(T,-1)==T);
    assert(luaL_dostring(T,"local t,m=coroutine.running(); return t,m,coroutine.isyieldable(),coroutine.status(t)")==LUA_OK);
    assert(lua_tothread(T,-4)==T && !lua_toboolean(T,-3) && !lua_toboolean(T,-2));
    assert(!strcmp(lua_tostring(T,-1),"running"));
    assert(lua_isyieldable(T));
    assert(lua_gettop(main)==1 && lua_tothread(main,1)==T);
    assert(lua_pushthread(main) && lua_tothread(main,-1)==main);
    lua_close(main);
}
typedef struct { StartupLedger ledger; int fail, step, calls, grown; } FinalLedger;
static void *final_alloc(void *ud,void *p,size_t old,size_t size) {
    FinalLedger *log=ud;
    if (log->fail && (size==64 || size==1040) && ++log->step==log->fail)
        return NULL;
    return startup_alloc(&log->ledger,p,old,size);
}
static int final_check(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    FinalLedger *log=ud;
    assert(log->ledger.bytes==(log->grown ? 5313 : 5569));
    log->calls++;
    return 0;
}
static int reserve_then_return(lua_State *L) {
    assert(lua_checkstack(L,4096));
    return 0;
}
static void final_layout(int fail,int grown) {
    FinalLedger log={0};
    lua_State *L=lua_newstate(final_alloc,&log,1);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,final_check);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);
    assert(log.ledger.bytes==5121);
    if (grown) {
        log.grown=1;
        lua_pushcfunction(L,reserve_then_return);
        lua_call(L,0,0);
        assert(log.ledger.bytes>65536);
    }
    if (fail) {
        log.fail=fail;
        lua_gc(L,LUA_GCCOLLECT);
        assert(!log.calls && log.step==fail);
        assert(log.ledger.bytes==5121+64*(size_t)(fail-1));
        assert(reported_bytes(L)==log.ledger.bytes);
        log.fail=0;
    }
    lua_gc(L,LUA_GCCOLLECT);
    size_t expected=grown ? 5313 : 5569;
    assert(log.calls==1 && reported_bytes(L)==expected && log.ledger.bytes==expected);
    lua_gc(L,LUA_GCCOLLECT);
    expected=grown ? 5129 : 5385;
    assert(log.calls==1 && reported_bytes(L)==expected && log.ledger.bytes==expected);
    lua_close(L);
    assert(!log.ledger.bytes);
}
static void *guest_final_alloc(void *ud,void *p,size_t old,size_t size) {
    FinalLedger *log=ud;
    if (log->fail && p && size==1040) {
        ++log->step;
        return NULL;
    }
    return startup_alloc(&log->ledger,p,old,size);
}

static int guest_finalizer(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    FinalLedger *log=ud;
    assert(lua_gettop(L)==1 && lua_istable(L,1));
    assert(lua_gc(L,LUA_GCISRUNNING)==-1);
    ++log->calls;
    return 0;
}

typedef enum { AUTO_USERDATA, AUTO_TABLE, AUTO_BINARY_STRING, AUTO_C_STRING } AutoAllocation;
typedef struct { int phase, finalized; AutoAllocation allocation; } AutoFinalizer;

static int automatic_finalizer(lua_State *L) {
    AutoFinalizer *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(lua_gettop(L)==1 && lua_istable(L,1));
    assert(probe->phase==1 && !probe->finalized);
    lua_Debug caller;
    assert(lua_getstack(L,1,&caller));
    assert(lua_getlocal(L,&caller,1) && lua_touserdata(L,-1)==probe);
    lua_pop(L,1);
    assert(lua_getlocal(L,&caller,2));
    int type=probe->allocation==AUTO_TABLE ? LUA_TTABLE :
        probe->allocation==AUTO_USERDATA ? LUA_TUSERDATA : LUA_TSTRING;
    assert(lua_type(L,-1)==type);
    lua_pop(L,1);
    assert(!lua_getlocal(L,&caller,3));
    lua_pushinteger(L,8);
    assert(lua_setlocal(L,&caller,1));
    ++probe->finalized;
    assert(lua_gc(L,LUA_GCISRUNNING)==-1);
    void *nested=lua_newuserdatauv(L,32,0);
    assert(lua_touserdata(L,-1)==nested && probe->finalized==1);
    return 0;
}

static int allocate_while_collecting(lua_State *L) {
    AutoFinalizer *probe=lua_touserdata(L,1);
    // Publishing userdata while stopped must leave the finalizer pending.
    (void)lua_newuserdatauv(L,1u<<20,0);
    assert(!probe->finalized);
    lua_pop(L,1);

    probe->phase=1;
    lua_gc(L,LUA_GCRESTART);
    if (probe->allocation==AUTO_TABLE) {
        lua_createtable(L,4096,256);
        assert(probe->finalized==1 && lua_istable(L,-1) && lua_topointer(L,-1));
        lua_pushinteger(L,0x53);
        lua_rawseti(L,-2,4096);
    } else if (probe->allocation==AUTO_USERDATA) {
        unsigned char *payload=lua_newuserdatauv(L,1u<<20,0);
        assert(probe->finalized==1 && lua_touserdata(L,-1)==payload);
        *payload=0x53;
    } else {
        size_t size=1u<<20;
        char *source=malloc(size+1);
        assert(source);
        memset(source,'x',size);
        source[size]=0;
        const char *text;
        if (probe->allocation==AUTO_BINARY_STRING) {
            source[1]=0;
            text=lua_pushlstring(L,source,size);
        } else {
            text=lua_pushstring(L,source);
        }
        assert(probe->finalized==1 && text && !memcmp(text,source,size+1));
        assert(lua_tostring(L,-1)==text);
        free(source);
    }
    assert(lua_tointeger(L,1)==8);
    probe->phase=2;
    lua_gc(L,LUA_GCSTOP);
    return 1;
}

static void automatic_allocation_finalizer(AutoAllocation allocation,int custom) {
    AutoFinalizer probe={.allocation=allocation};
    Ledger ledger={0};
    lua_State *L=custom ? lua_newstate(tracked_alloc,&ledger,1) : luaL_newstate();
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,0);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushlightuserdata(L,&probe);
    lua_pushcclosure(L,automatic_finalizer,1);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);

    lua_pushcfunction(L,allocate_while_collecting);
    lua_pushlightuserdata(L,&probe);
    assert(lua_pcall(L,1,1,0)==LUA_OK);
    if (allocation==AUTO_TABLE) {
        assert(lua_rawgeti(L,-1,4096)==LUA_TNUMBER && lua_tointeger(L,-1)==0x53);
    } else if (allocation==AUTO_USERDATA) {
        unsigned char *payload=lua_touserdata(L,-1);
        assert(payload && *payload==0x53);
    } else {
        size_t size;
        const char *text=lua_tolstring(L,-1,&size);
        assert(text && size==(1u<<20) && text[0]=='x' && !text[size]);
        assert(text[1]==(allocation==AUTO_BINARY_STRING ? 0 : 'x'));
    }
    lua_close(L);
    assert(probe.finalized==1 && !ledger.live);
}

typedef enum { CHECK_INTEGER, CHECK_FLOAT, CHECK_EXTERNAL, CHECK_BORROWED } StringAllocation;
typedef struct {
    Ledger ledger;
    StringAllocation allocation;
    int phase, finalized, disposed, fail;
    lua_State *allocating;
} StringFinalizer;

static void *finalizer_string_alloc(void *ud,void *p,size_t old,size_t bytes) {
    StringFinalizer *probe=ud;
    if (!p && old==LUA_TSTRING && bytes && probe->fail) {
        ++probe->ledger.denied;
        if (probe->fail==1) probe->fail=0;
        return NULL;
    }
    return tracked_alloc(&probe->ledger,p,old,bytes);
}

static void *dispose_finalizer_string(void *ud,void *text,size_t old,size_t bytes) {
    StringFinalizer *probe=ud;
    assert(text && old==6 && !bytes);
    free(text);
    ++probe->disposed;
    return NULL;
}

static int collected_string_finalizer(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    StringFinalizer *probe=ud;
    assert(probe->phase && !probe->finalized);
    if (probe->allocating==L && (probe->allocation==CHECK_EXTERNAL || probe->allocation==CHECK_BORROWED)) {
        lua_Debug caller;
        assert(lua_getstack(L,1,&caller));
        assert(lua_getlocal(L,&caller,1) && lua_tointeger(L,-1)==52743);
        lua_pop(L,1);
        assert(lua_getlocal(L,&caller,2) && lua_type(L,-1)==LUA_TSTRING);
        lua_pop(L,1);
        lua_pushinteger(L,8);
        assert(lua_setlocal(L,&caller,1));
    }
    ++probe->finalized;
    return 0;
}

static int allocate_checked_string(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    StringFinalizer *probe=ud;
    if (probe->allocation==CHECK_FLOAT) lua_pushnumber(L,52743.25);
    else lua_pushinteger(L,52743);
    probe->phase=1;
    lua_gc(L,LUA_GCRESTART);
    if (probe->allocation==CHECK_EXTERNAL) {
        char *storage=malloc(6);
        assert(storage);
        memcpy(storage,"owned",6);
        assert(lua_pushexternalstring(L,storage,5,dispose_finalizer_string,probe)==storage);
    } else if (probe->allocation==CHECK_BORROWED) {
        static const char storage[]="fixed";
        assert(lua_pushexternalstring(L,storage,sizeof(storage)-1,NULL,NULL)==storage);
    } else {
        const char *text=lua_tostring(L,-1);
        assert(text && !strcmp(text,probe->allocation==CHECK_FLOAT ? "52743.25" : "52743"));
    }
    assert(probe->finalized==1);
    if (probe->allocation==CHECK_EXTERNAL || probe->allocation==CHECK_BORROWED)
        assert(lua_tointeger(L,1)==8);
    probe->phase=2;
    return 1;
}

static void checked_string_allocation(StringAllocation allocation,int fail) {
    StringFinalizer probe={.allocation=allocation};
    lua_State *L=lua_newstate(finalizer_string_alloc,&probe,1);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,0);
    lua_State *T=lua_newthread(L);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,collected_string_finalizer);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);
    lua_pushcfunction(T,allocate_checked_string);

    size_t string_calls=probe.ledger.string_calls;
    probe.fail=fail;
    int count=-1;
    probe.allocating=T;
    int status=lua_resume(T,L,0,&count);
    probe.allocating=NULL;
    probe.fail=0;
    assert(probe.ledger.denied==(size_t)fail);
    if (fail==2) {
        assert(status==LUA_ERRMEM && count==2 && !probe.finalized);
        assert(lua_type(T,1)==LUA_TNUMBER);
        assert(lua_isinteger(T,1)==(allocation!=CHECK_FLOAT));
        assert(lua_tonumber(T,1)==(allocation==CHECK_FLOAT ? 52743.25 : 52743.0));
        assert(!strcmp(lua_tostring(T,-1),"not enough memory"));
        assert(probe.disposed==(allocation==CHECK_EXTERNAL));
        assert(probe.ledger.string_calls==string_calls);
    } else {
        assert(status==LUA_OK && count==1 && probe.finalized==1 && !probe.disposed);
        assert(lua_type(T,-1)==LUA_TSTRING);
        static const size_t bytes[]={30,33,48,32};
        assert(probe.ledger.string_calls==string_calls+1);
        assert(probe.ledger.string_bytes==bytes[allocation]);
    }
    lua_settop(T,0);
    lua_close(L);
    assert(probe.finalized==1 && probe.disposed==(allocation==CHECK_EXTERNAL));
    assert(!probe.ledger.live);
}

typedef enum { BEFORE_THREAD, BEFORE_READER, BEFORE_BUFFER } Preallocation;
typedef struct {
    Ledger ledger;
    Preallocation allocation;
    int active, finalized, attempts, reads, fail;
} BeforeCheckpoint;

static void *before_checkpoint_alloc(void *ud,void *p,size_t old,size_t bytes) {
    BeforeCheckpoint *probe=ud;
    size_t kind=probe->allocation==BEFORE_THREAD ? LUA_TTHREAD : LUA_TTABLE;
    if (probe->active && !p && bytes && old==kind) {
        assert(probe->finalized==1);
        ++probe->attempts;
        if (probe->fail) return NULL;
    }
    return tracked_alloc(&probe->ledger,p,old,bytes);
}

static int before_checkpoint_finalizer(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    BeforeCheckpoint *probe=ud;
    assert(probe->active && !probe->finalized && !probe->attempts && !probe->reads);
    lua_Debug caller;
    assert(lua_getstack(L,1,&caller));
    assert(lua_getlocal(L,&caller,1) && lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    assert(!lua_getlocal(L,&caller,2));
    lua_pushinteger(L,8);
    assert(lua_setlocal(L,&caller,1));
    ++probe->finalized;
    return 0;
}

static const char *before_checkpoint_reader(lua_State *L,void *ud,size_t *size) {
    (void)L;
    BeforeCheckpoint *probe=ud;
    assert(probe->finalized==1 && probe->attempts>0);
    if (probe->reads++) return NULL;
    *size=8;
    return "return 1";
}

static int allocate_after_checkpoint(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    BeforeCheckpoint *probe=ud;
    lua_pushinteger(L,7);
    probe->active=1;
    lua_gc(L,LUA_GCRESTART);
    if (probe->allocation==BEFORE_THREAD) {
        lua_State *thread=lua_newthread(L);
        assert(thread && lua_tothread(L,-1)==thread);
        lua_pop(L,1);
    } else {
        int status=probe->allocation==BEFORE_READER ?
            lua_load(L,before_checkpoint_reader,probe,"=checkpoint","t") :
            luaL_loadstring(L,"return 1");
        assert(status==(probe->fail ? LUA_ERRMEM : LUA_OK));
        assert(lua_type(L,-1)==(probe->fail ? LUA_TSTRING : LUA_TFUNCTION));
        lua_pop(L,1);
    }
    assert(lua_tointeger(L,1)==8);
    assert(probe->finalized==1);
    return 0;
}

static void run_preallocation_checkpoint(Preallocation allocation,int fail) {
    BeforeCheckpoint probe={.allocation=allocation,.fail=fail};
    lua_State *L=lua_newstate(before_checkpoint_alloc,&probe,1);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,0);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,before_checkpoint_finalizer);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);

    lua_pushcfunction(L,allocate_after_checkpoint);
    int status=lua_pcall(L,0,0,0);
    assert(status==(fail && allocation==BEFORE_THREAD ? LUA_ERRMEM : LUA_OK));
    assert(probe.finalized==1 && probe.attempts>0);
    if (fail) assert(probe.attempts==2);
    assert(probe.reads==(!fail && allocation==BEFORE_READER ? 2 : 0));
    lua_close(L);
    assert(!probe.ledger.live);
}

typedef enum { POST_CLOSURE, POST_CONCAT, POST_FORMAT, POST_VFORMAT } PostAllocation;
typedef struct {
    Ledger ledger;
    PostAllocation allocation;
    int finalized, active, fail;
    char *input;
    void *scratch;
} AfterCheckpoint;

static void *after_checkpoint_alloc(void *ud,void *p,size_t old,size_t bytes) {
    AfterCheckpoint *probe=ud;
    int refused=probe->fail==1 ? old==LUA_TSTRING : probe->fail==2 && old==0;
    if (probe->active && refused && !p && bytes>(1u<<19)) {
        ++probe->ledger.denied;
        return NULL;
    }
    int scratch=(p && p==probe->scratch) || (!p && !old && bytes>(1u<<19));
    void *result=tracked_alloc(&probe->ledger,p,old,bytes);
    if (scratch && (!bytes || result)) probe->scratch=result;
    return result;
}

static int after_checkpoint_finalizer(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    AfterCheckpoint *probe=ud;
    assert(!probe->scratch && !probe->finalized);
    if (!probe->fail) {
        lua_Debug caller;
        assert(lua_getstack(L,1,&caller));
        assert(lua_getlocal(L,&caller,1) && lua_tointeger(L,-1)==7);
        lua_pop(L,1);
        assert(lua_getlocal(L,&caller,2));
        if (probe->allocation==POST_CLOSURE) assert(lua_iscfunction(L,-1));
        else assert(lua_type(L,-1)==LUA_TSTRING);
        lua_pop(L,1);
        assert(!lua_getlocal(L,&caller,3));
        lua_pushinteger(L,8);
        assert(lua_setlocal(L,&caller,1));
    }
    ++probe->finalized;
    return 0;
}

static int checked_closure(lua_State *L) {
    lua_pushvalue(L,lua_upvalueindex(1));
    return 1;
}

static const char *checked_vformat(lua_State *L,const char *fmt,...) {
    va_list args;
    va_start(args,fmt);
    const char *result=lua_pushvfstring(L,fmt,args);
    va_end(args);
    return result;
}

static int allocate_before_postcheckpoint(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    AfterCheckpoint *probe=ud;
    if (!probe->fail) lua_pushinteger(L,7);
    if (probe->allocation==POST_CONCAT) {
        lua_pushlstring(L,probe->input,1u<<20);
        lua_pushliteral(L,"!");
    }
    probe->active=1;
    lua_gc(L,LUA_GCRESTART);
    if (probe->allocation==POST_CLOSURE) {
        lua_pushcfunction(L,checked_closure);
        assert(!probe->finalized);
        lua_pop(L,1);
        lua_pushinteger(L,421);
        lua_pushcclosure(L,checked_closure,1);
        assert(probe->finalized==1 && lua_tocfunction(L,-1)==checked_closure);
        lua_call(L,0,1);
        assert(lua_tointeger(L,-1)==421);
    } else if (probe->allocation==POST_CONCAT) {
        lua_concat(L,0);
        assert(!probe->finalized);
        lua_pop(L,1);
        lua_concat(L,2);
        assert(probe->finalized==1 && lua_rawlen(L,-1)==(1u<<20)+1);
    } else {
        const char *result=probe->allocation==POST_FORMAT ?
            lua_pushfstring(L,"%s",probe->input) : checked_vformat(L,"%s",probe->input);
        assert(!probe->scratch);
        if (probe->fail) {
            assert(probe->finalized==(probe->fail==2) && !result && lua_gettop(L)==0);
        } else {
            assert(probe->finalized==1 && result && !memcmp(result,probe->input,(1u<<20)+1));
        }
    }
    if (!probe->fail) assert(lua_tointeger(L,1)==8);
    return 0;
}

static void run_postallocation_checkpoint(PostAllocation allocation,int fail) {
    AfterCheckpoint probe={.allocation=allocation,.fail=fail};
    probe.input=malloc((1u<<20)+1);
    assert(probe.input);
    memset(probe.input,'x',1u<<20);
    probe.input[1u<<20]=0;
    lua_State *L=lua_newstate(after_checkpoint_alloc,&probe,1);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,0);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,after_checkpoint_finalizer);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);

    lua_pushcfunction(L,allocate_before_postcheckpoint);
    int status=lua_pcall(L,0,0,0);
    int memory=fail && allocation==POST_FORMAT;
    assert(status==(memory ? LUA_ERRMEM : LUA_OK));
    int finalized=!fail || (fail==2 && allocation==POST_VFORMAT);
    assert(!probe.scratch && probe.finalized==finalized);
    assert(probe.ledger.denied==(fail ? 2u : 0u));
    lua_close(L);
    assert(probe.finalized==1 && !probe.ledger.live);
    free(probe.input);
}

typedef struct { Ledger ledger; int fail; } ClosureFailure;

static void *closure_failure_alloc(void *ud,void *p,size_t old,size_t bytes) {
    ClosureFailure *probe=ud;
    if (probe->fail && !p && old==LUA_TFUNCTION && bytes) {
        ++probe->ledger.denied;
        if (probe->fail==1) probe->fail=0;
        return NULL;
    }
    return tracked_alloc(&probe->ledger,p,old,bytes);
}

static int capture_checked_upvalues(lua_State *L) {
    lua_pushinteger(L,731);
    lua_pushboolean(L,1);
    lua_pushcclosure(L,checked_closure,2);
    return 1;
}

static void closure_allocation_failure(int fail) {
    ClosureFailure probe={0};
    lua_State *L=lua_newstate(closure_failure_alloc,&probe,1);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    lua_State *T=lua_newthread(L);
    lua_pushcfunction(T,capture_checked_upvalues);
    probe.fail=fail;
    int count=-1;
    int status=lua_resume(T,L,0,&count);
    probe.fail=0;
    assert(probe.ledger.denied==(size_t)fail);
    if (fail==2) {
        assert(status==LUA_ERRMEM && count==3 && lua_gettop(T)==3);
        assert(lua_isinteger(T,1) && lua_tointeger(T,1)==731);
        assert(lua_isboolean(T,2) && lua_toboolean(T,2));
        assert(!strcmp(lua_tostring(T,-1),"not enough memory"));
    } else {
        assert(status==LUA_OK && count==1 && lua_tocfunction(T,-1)==checked_closure);
        assert(lua_getupvalue(T,1,1) && lua_tointeger(T,-1)==731);
        lua_pop(T,1);
        assert(lua_getupvalue(T,1,2) && lua_isboolean(T,-1) && lua_toboolean(T,-1));
        assert(probe.ledger.function_bytes==64);
    }
    lua_close(L);
    assert(!probe.ledger.live);
}

typedef struct { Ledger ledger; int count; size_t refuse; } ConcatFailure;
static const lua_Integer CONCAT_NUMBERS[]={94561234,7234567,81234};
static const char *const CONCAT_TEXT[]={"94561234","7234567","81234"};

static void *concat_failure_alloc(void *ud,void *p,size_t old,size_t bytes) {
    ConcatFailure *probe=ud;
    if (!p && bytes && old==LUA_TSTRING && bytes==probe->refuse) {
        ++probe->ledger.denied;
        return NULL;
    }
    return tracked_alloc(&probe->ledger,p,old,bytes);
}

static int concat_with_prefix(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    ConcatFailure *probe=ud;
    lua_pushinteger(L,789);
    for (int i=3-probe->count;i<3;++i) lua_pushinteger(L,CONCAT_NUMBERS[i]);
    lua_concat(L,probe->count);
    return 1;
}

static void concat_failure_slots(int count,int converted) {
    ConcatFailure probe={.count=count};
    lua_State *L=lua_newstate(concat_failure_alloc,&probe,1);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    lua_State *T=lua_newthread(L);
    lua_pushcfunction(T,concat_with_prefix);

    size_t payload=0;
    if (converted==count) {
        for (int i=3-count;i<3;++i) payload+=strlen(CONCAT_TEXT[i]);
    } else payload=strlen(CONCAT_TEXT[2-converted]);
    probe.refuse=24+payload+1;
    int results=-1;
    assert(lua_resume(T,L,0,&results)==LUA_ERRMEM);
    assert(probe.ledger.denied==2);
    probe.refuse=0;
    assert(results==count+2 && lua_gettop(T)==count+2);
    assert(lua_isinteger(T,1) && lua_tointeger(T,1)==789);
    for (int i=0;i<count;++i) {
        int index=i+2;
        int value=3-count+i;
        if (i<count-converted) {
            assert(lua_isinteger(T,index) && lua_tointeger(T,index)==CONCAT_NUMBERS[value]);
        } else {
            assert(lua_type(T,index)==LUA_TSTRING);
            assert(!strcmp(lua_tostring(T,index),CONCAT_TEXT[value]));
        }
    }
    assert(!strcmp(lua_tostring(T,-1),"not enough memory"));
    lua_close(L);
    assert(!probe.ledger.live);
}

typedef struct { Ledger ledger; int mode, finalized, disposed; char *owned; } ConcatReentry;
static const char CONCAT_EMPTY[]="";

static int concat_reentry_finalizer(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    ConcatReentry *probe=ud;
    lua_Debug frame;
    assert(lua_getstack(L,2,&frame));
    assert(lua_getlocal(L,&frame,2));
    if (probe->mode==4) {
        assert(lua_istable(L,-1) && lua_getfield(L,-1,"live")==LUA_TBOOLEAN);
        assert(lua_toboolean(L,-1));
    } else if (probe->mode<2) {
        assert(lua_isinteger(L,-1) && lua_tointeger(L,-1)==8);
    } else {
        assert(lua_tostring(L,-1)==probe->owned && !probe->disposed);
    }
    ++probe->finalized;
    return 0;
}

static void *concat_reentry_dispose(void *ud,void *p,size_t old,size_t bytes) {
    ConcatReentry *probe=ud;
    assert(p==probe->owned && old==1 && !bytes && !probe->disposed);
    ++probe->disposed;
    free(p);
    return NULL;
}

static int concat_reentry_replacement(lua_State *L) {
    assert(lua_istable(L,1) && lua_getfield(L,1,"live")==LUA_TBOOLEAN);
    assert(lua_toboolean(L,-1));
    assert(lua_type(L,2)==LUA_TSTRING && !strcmp(lua_tostring(L,2),"m"));
    lua_pushliteral(L,"rooted");
    return 1;
}

static int concat_reentry_method(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    ConcatReentry *probe=ud;
    assert(lua_gettop(L)==2 && lua_istable(L,1) && lua_type(L,2)==LUA_TSTRING);
    assert(!strcmp(lua_tostring(L,2),"23"));
    lua_Debug frame;
    assert(lua_getstack(L,1,&frame));
    const char *name=lua_getlocal(L,&frame,1);
    assert(name && !strcmp(name,"(C temporary)"));
    assert(lua_tointeger(L,-1)==777);
    lua_pop(L,1);
    assert(lua_getlocal(L,&frame,2));
    if (probe->mode<2 || probe->mode==4) {
        assert(lua_tointeger(L,-1)==7);
        lua_pop(L,1);
        if (probe->mode==4) {
            lua_newtable(L);
            lua_pushboolean(L,1);
            lua_setfield(L,-2,"live");
            lua_newtable(L);
            lua_pushcfunction(L,concat_reentry_replacement);
            lua_setfield(L,-2,"__concat");
            lua_setmetatable(L,-2);
        } else lua_pushinteger(L,8);
        assert(lua_setlocal(L,&frame,2));
    } else {
        assert(lua_tostring(L,-1)==probe->owned);
        lua_pop(L,1);
    }
    assert(lua_getlocal(L,&frame,3) && lua_rawequal(L,1,-1));
    lua_pop(L,1);
    assert(lua_getlocal(L,&frame,4) && lua_rawequal(L,2,-1));
    lua_pop(L,1);
    assert(!lua_getlocal(L,&frame,5));
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->finalized==1 && !probe->disposed);
    if (probe->mode==1) {
        lua_pushliteral(L,"meta-error");
        return lua_error(L);
    }
    if (probe->mode==3) lua_pushexternalstring(L,CONCAT_EMPTY,0,NULL,NULL);
    else lua_pushstring(L,probe->mode==2 ? "" : "m");
    return 1;
}

static int concat_reentry_outer(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    ConcatReentry *probe=ud;
    lua_pushinteger(L,777);
    if (probe->mode<2 || probe->mode==4) lua_pushinteger(L,7);
    else lua_pushexternalstring(L,probe->owned,0,concat_reentry_dispose,probe);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,concat_reentry_method);
    lua_setfield(L,-2,"__concat");
    lua_setmetatable(L,-2);
    lua_pushinteger(L,2);
    lua_pushinteger(L,3);
    lua_concat(L,4);
    return 1;
}

static void concat_reentry(void) {
    for (int mode=0;mode<5;++mode) {
        ConcatReentry probe={.mode=mode};
        lua_State *L=lua_newstate(tracked_alloc,&probe.ledger,1);
        assert(L);
        if (mode==2 || mode==3) {
            probe.owned=malloc(1);
            assert(probe.owned);
            probe.owned[0]=0;
        }
        lua_gc(L,LUA_GCSTOP);
        lua_State *T=lua_newthread(L);
        lua_newtable(L);
        lua_newtable(L);
        lua_pushcfunction(L,concat_reentry_finalizer);
        lua_setfield(L,-2,"__gc");
        lua_setmetatable(L,-2);
        lua_pop(L,1);
        lua_pushcfunction(T,concat_reentry_outer);
        int count=-1;
        assert(lua_resume(T,L,0,&count)==(mode==1 ? LUA_ERRRUN : LUA_OK));
        assert(count==(mode==1 ? 4 : 1) && probe.finalized==1);
        const char *text=lua_tostring(T,-1);
        static const char *const expected[]={"8m","meta-error","","","rooted"};
        assert(text && !strcmp(text,expected[mode]));
        if (probe.owned) {
            assert((text==probe.owned)==(mode==2));
            assert(text!=CONCAT_EMPTY);
        }
        lua_settop(T,0);
        assert(lua_gc(L,LUA_GCCOLLECT)==0);
        assert(probe.disposed==(mode==2 || mode==3));
        lua_close(L);
        assert(!probe.ledger.live);
    }
}

static struct { lua_State *thread; int op, throwing, finalized; } operator_slots;

static int operator_finalizer(lua_State *L) {
    lua_Debug parent;
    assert(L==operator_slots.thread);
    assert(lua_getstack(L,2,&parent) && lua_getlocal(L,&parent,2));
    assert(lua_isinteger(L,-1) && lua_tointeger(L,-1)==8);
    ++operator_slots.finalized;
    return 0;
}

static int operator_method(lua_State *L) {
    lua_Debug parent;
    int op=operator_slots.op;
    assert(L==operator_slots.thread && lua_gettop(L)==2 && lua_istable(L,1));
    if (op<=-2) assert(lua_istable(L,2) && !lua_rawequal(L,1,2));
    else assert(op==LUA_OPADD ? lua_tointeger(L,2)==9 : lua_rawequal(L,1,2));
    assert(lua_getstack(L,1,&parent));
    assert(lua_getlocal(L,&parent,1) && lua_tointeger(L,-1)==777);
    lua_pop(L,1);
    assert(lua_getlocal(L,&parent,2) && lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    assert(lua_getlocal(L,&parent,3) && lua_rawequal(L,1,-1));
    lua_pop(L,1);
    if (op!=-1) {
        assert(lua_getlocal(L,&parent,4) && lua_rawequal(L,2,-1));
        lua_pop(L,1);
    }
    assert(!lua_getlocal(L,&parent,op==-1 ? 4 : 5));
    lua_pushinteger(L,8);
    assert(lua_setlocal(L,&parent,2));
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && operator_slots.finalized==1);
    if (operator_slots.throwing==1) {
        lua_pushliteral(L,"operator error");
        return lua_error(L);
    }
    if (operator_slots.throwing==2) lua_pushboolean(L,0);
    else if (operator_slots.throwing==3) lua_pushnil(L);
    else lua_pushinteger(L,op<=-2 ? 0 : 42);
    return 1;
}

static int operator_outer(lua_State *L) {
    int op=operator_slots.op;
    lua_pushinteger(L,777);
    lua_pushinteger(L,7);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,operator_method);
    lua_setfield(L,-2,op==-1 ? "__len" : op==-2 ? "__eq" : op==-3 ? "__lt" :
        op==-4 ? "__le" : op==LUA_OPUNM ? "__unm" : "__add");
    lua_setmetatable(L,-2);
    if (op<=-2) {
        int compare=-op-2;
        lua_newtable(L);
        lua_getmetatable(L,3);
        lua_setmetatable(L,4);
        assert(lua_compare(L,3,5,compare)==0 && !operator_slots.finalized);
        int equal=lua_compare(L,3,4,compare);
        assert(equal==(operator_slots.throwing==0));
        assert(lua_gettop(L)==4 && lua_tointeger(L,1)==777 && lua_tointeger(L,2)==8);
        assert(lua_istable(L,3) && lua_istable(L,4));
        return 0;
    }
    if (op==-1) lua_len(L,3);
    else {
        if (op==LUA_OPADD) lua_pushinteger(L,9);
        lua_arith(L,op);
    }
    assert(lua_gettop(L)==(op<0 ? 4 : 3));
    assert(lua_tointeger(L,1)==777 && lua_tointeger(L,2)==8 && lua_tointeger(L,-1)==42);
    if (op<0) assert(lua_istable(L,3));
    return 0;
}

static void check_operator_slots(void) {
    static const int ops[]={-1,LUA_OPUNM,LUA_OPADD,-2,-3,-4};
    for (size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) {
        for (int throwing=0;throwing<=(ops[i]<=-2 ? 3 : 1);++throwing) {
            operator_slots.op=ops[i];
            operator_slots.throwing=throwing;
            operator_slots.finalized=0;
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCSTOP);
            lua_State *T=lua_newthread(L);
            assert(T);
            operator_slots.thread=T;
            lua_newtable(L);
            lua_newtable(L);
            lua_pushcfunction(L,operator_finalizer);
            lua_setfield(L,-2,"__gc");
            lua_setmetatable(L,-2);
            lua_pop(L,1);
            lua_pushcfunction(T,operator_outer);
            int n=-1;
            assert(lua_resume(T,L,0,&n)==(throwing==1 ? LUA_ERRRUN : LUA_OK));
            if (throwing==1) {
                assert(lua_type(T,-1)==LUA_TSTRING);
                assert(!strcmp(lua_tostring(T,-1),"operator error"));
            } else assert(n==0);
            assert(operator_slots.finalized==1);
            lua_close(L);
        }
    }
}

enum TableSlotAPI { SLOT_GET, SLOT_GETI, SLOT_GETFIELD, SLOT_SET, SLOT_SETI, SLOT_SETFIELD };

static void check_table_key(lua_State *L, int index) {
    if (operator_slots.op==SLOT_GETI || operator_slots.op==SLOT_SETI)
        assert(lua_isinteger(L,index) && lua_tointeger(L,index)==9);
    else
        assert(lua_type(L,index)==LUA_TSTRING && !strcmp(lua_tostring(L,index),"slot"));
}

static int table_slot_method(lua_State *L) {
    lua_Debug caller;
    int op=operator_slots.op;
    int set=op>=SLOT_SET;
    assert(L==operator_slots.thread && lua_gettop(L)==2+set && lua_istable(L,1));
    check_table_key(L,2);
    if (set) assert(lua_isinteger(L,3) && lua_tointeger(L,3)==42);

    assert(lua_getstack(L,1,&caller));
    assert(lua_getlocal(L,&caller,2) && lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    assert(lua_getlocal(L,&caller,3) && lua_rawequal(L,-1,1));
    lua_pop(L,1);

    int key_slot=op==SLOT_SETFIELD ? 5 : op==SLOT_GETI || op==SLOT_SETI ? 0 : 4;
    int value_slot=op==SLOT_SET ? 5 : set ? 4 : 0;
    if (key_slot) {
        assert(lua_getlocal(L,&caller,key_slot));
        check_table_key(L,-1);
        lua_pop(L,1);
    }
    if (value_slot) {
        assert(lua_getlocal(L,&caller,value_slot) && lua_tointeger(L,-1)==42);
        lua_pop(L,1);
    }
    int last=key_slot>value_slot ? key_slot : value_slot;
    assert(!lua_getlocal(L,&caller,(last ? last : 3)+1));

    lua_pushinteger(L,8);
    assert(lua_setlocal(L,&caller,2));
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && operator_slots.finalized==1);
    if (operator_slots.throwing) {
        lua_pushliteral(L,"table slot error");
        return lua_error(L);
    }
    lua_pushinteger(L,99);
    return 1;
}

static int table_slot_outer(lua_State *L) {
    int op=operator_slots.op;
    lua_pushinteger(L,777);
    lua_pushinteger(L,7);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,table_slot_method);
    lua_setfield(L,-2,op>=SLOT_SET ? "__newindex" : "__index");
    lua_setmetatable(L,-2);
    switch (op) {
    case SLOT_GET:
        lua_pushliteral(L,"slot");
        assert(lua_gettable(L,3)==LUA_TNUMBER);
        break;
    case SLOT_GETI:
        assert(lua_geti(L,3,9)==LUA_TNUMBER);
        break;
    case SLOT_GETFIELD:
        assert(lua_getfield(L,3,"slot")==LUA_TNUMBER);
        break;
    case SLOT_SET:
        lua_pushliteral(L,"slot");
        lua_pushinteger(L,42);
        lua_settable(L,3);
        break;
    case SLOT_SETI:
        lua_pushinteger(L,42);
        lua_seti(L,3,9);
        break;
    case SLOT_SETFIELD:
        lua_pushinteger(L,42);
        lua_setfield(L,3,"slot");
        break;
    default:
        assert(0);
    }
    assert(lua_tointeger(L,1)==777 && lua_tointeger(L,2)==8 && lua_istable(L,3));
    assert(lua_gettop(L)==(op>=SLOT_SET ? 3 : 4));
    if (op<SLOT_SET) assert(lua_tointeger(L,4)==99);
    return 0;
}

static void check_table_slots(void) {
    for (int op=SLOT_GET;op<=SLOT_SETFIELD;++op) {
        for (int throwing=0;throwing<=1;++throwing) {
            operator_slots.op=op;
            operator_slots.throwing=throwing;
            operator_slots.finalized=0;
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCSTOP);
            lua_State *T=lua_newthread(L);
            operator_slots.thread=T;
            lua_newtable(L);
            lua_newtable(L);
            lua_pushcfunction(L,operator_finalizer);
            lua_setfield(L,-2,"__gc");
            lua_setmetatable(L,-2);
            lua_pop(L,1);
            lua_pushcfunction(T,table_slot_outer);
            int n=-1;
            assert(lua_resume(T,L,0,&n)==(throwing ? LUA_ERRRUN : LUA_OK));
            if (throwing) {
                assert(lua_type(T,-1)==LUA_TSTRING);
                assert(!strcmp(lua_tostring(T,-1),"table slot error"));
            } else assert(n==0);
            assert(operator_slots.finalized==1);
            lua_close(L);
        }
    }
}

/* C close methods run before stack truncation or result transfer. */
static int edit_close_caller(lua_State *L) {
    lua_Debug parent;
    assert(lua_gettop(L)==1 && lua_getstack(L,1,&parent));
    assert(lua_getlocal(L,&parent,1) && lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    assert(lua_getlocal(L,&parent,2) && lua_rawequal(L,-1,1));
    lua_pop(L,1);
    assert(lua_getlocal(L,&parent,3) && lua_tointeger(L,-1)==99);
    lua_pop(L,1);
    assert(!lua_getlocal(L,&parent,4));
    lua_pushinteger(L,8);
    assert(lua_setlocal(L,&parent,1));
    return 0;
}

static int close_with_live_slots(lua_State *L) {
    int mode=(int)lua_tointeger(L,1);
    lua_settop(L,0);
    lua_pushinteger(L,7);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,edit_close_caller);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,2);
    lua_pushinteger(L,99);
    if (mode==0) {
        lua_closeslot(L,2);
        assert(lua_gettop(L)==3 && lua_isnil(L,2) && lua_tointeger(L,3)==99);
    } else if (mode==1) {
        lua_settop(L,1);
        assert(lua_gettop(L)==1);
    } else return 3;
    assert(lua_tointeger(L,1)==8);
    lua_settop(L,1);
    return 1;
}

static int close_order;
static void push_ordered_close(lua_State *L,int id);

static int replace_pending_close(lua_State *L) {
    int id=(int)lua_tointeger(L,lua_upvalueindex(1));
    close_order=10*close_order+id;
    if (id==2) {
        lua_Debug parent;
        assert(lua_getstack(L,1,&parent));
        push_ordered_close(L,3);
        assert(lua_setlocal(L,&parent,1));
        lua_gc(L,LUA_GCCOLLECT);
    }
    return 0;
}

static void push_ordered_close(lua_State *L,int id) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushinteger(L,id);
    lua_pushcclosure(L,replace_pending_close,1);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
}

static int close_in_order(lua_State *L) {
    push_ordered_close(L,1);
    lua_toclose(L,1);
    push_ordered_close(L,2);
    lua_toclose(L,2);
    lua_settop(L,0);
    return 0;
}

static void update_parked_result(lua_State *L,int slot,int from,int to) {
    lua_Debug parent;
    assert(lua_getstack(L,1,&parent));
    const char *name=lua_getlocal(L,&parent,slot);
    assert(name && !strcmp(name,"(C temporary)") && lua_tointeger(L,-1)==from);
    lua_pop(L,1);
    lua_pushinteger(L,to);
    assert(lua_setlocal(L,&parent,slot));
}

static int finish_yielding_close(lua_State *L,int status,lua_KContext context) {
    assert(status==LUA_YIELD && (context==1 || context==3));
    update_parked_result(L,(int)context,18,9);
    return 0;
}

static int yield_during_close(lua_State *L) {
    int slot=(int)lua_tointeger(L,lua_upvalueindex(1));
    update_parked_result(L,slot,slot==1 ? 7 : 19,8);
    return lua_yieldk(L,0,slot,finish_yielding_close);
}

static int return_across_close(lua_State *L) {
    lua_pushinteger(L,7);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushvalue(L,lua_upvalueindex(1));
    lua_pushcclosure(L,yield_during_close,1);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,2);
    if (lua_tointeger(L,lua_upvalueindex(1))==3) return lua_yield(L,0);
    return 2;
}

static void check_close_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    for (int mode=0;mode<3;++mode) {
        lua_pushcfunction(L,close_with_live_slots);
        lua_pushinteger(L,mode);
        assert(lua_pcall(L,1,LUA_MULTRET,0)==LUA_OK);
        assert(lua_gettop(L)==(mode==2 ? 3 : 1) && lua_tointeger(L,1)==8);
        if (mode==2) assert(lua_istable(L,2) && lua_tointeger(L,3)==99);
        lua_settop(L,0);
    }
    close_order=0;
    lua_pushcfunction(L,close_in_order);
    assert(lua_pcall(L,0,0,0)==LUA_OK && close_order==23);
    for (int slot=1;slot<=3;slot+=2) {
        lua_State *T=lua_newthread(L);
        lua_pushinteger(T,slot);
        lua_pushcclosure(T,return_across_close,1);
        int results=-1;
        assert(lua_resume(T,L,0,&results)==LUA_YIELD && results==0);
        if (slot==3) {
            lua_pushinteger(T,19);
            assert(lua_resume(T,L,1,&results)==LUA_YIELD && results==0);
        }
        update_parked_result(T,slot,8,18);
        lua_gc(L,LUA_GCCOLLECT);
        assert(lua_resume(T,L,0,&results)==LUA_OK);
        assert(results==(slot==1 ? 2 : 1) && lua_tointeger(T,1)==9);
        if (slot==1) assert(lua_istable(T,2));
        lua_pop(L,1);
    }
    lua_close(L);
}

static int edit_gc_caller(lua_State *L) {
    lua_Debug caller;
    assert(lua_getstack(L,1,&caller));
    assert(lua_getlocal(L,&caller,1) && lua_rawequal(L,-1,lua_upvalueindex(1)));
    lua_pop(L,1);
    assert(lua_getlocal(L,&caller,2) && lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    assert(!lua_getlocal(L,&caller,3));
    lua_pushinteger(L,8);
    assert(lua_setlocal(L,&caller,2));
    return 0;
}

static int collect_with_live_slots(lua_State *L) {
    int operation=lua_toboolean(L,1) ? LUA_GCSTEP : LUA_GCCOLLECT;
    lua_pushinteger(L,7);
    if (operation==LUA_GCCOLLECT) {
        assert(lua_gc(L,operation)==0);
    } else {
        for (int i=0;i<100 && lua_tointeger(L,2)==7;++i)
            assert(lua_gc(L,operation,(size_t)1024)>=0);
    }
    assert(lua_gettop(L)==2 && lua_tointeger(L,2)==8);
    return 0;
}

static void check_gc_caller_slots(void) {
    for (int step=0;step<=1;++step) {
        for (int child=0;child<=1;++child) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCSTOP);
            lua_State *T=child ? lua_newthread(L) : L;
            lua_newtable(L);
            lua_newtable(L);
            lua_pushboolean(L,step);
            lua_pushcclosure(L,edit_gc_caller,1);
            lua_setfield(L,-2,"__gc");
            lua_setmetatable(L,-2);
            lua_pop(L,1);
            lua_pushcfunction(T,collect_with_live_slots);
            lua_pushboolean(T,step);
            if (child) {
                int n=-1;
                assert(lua_resume(T,L,1,&n)==LUA_OK && n==0);
            } else lua_call(T,1,0);
            lua_close(L);
        }
    }
}

static int edit_sync_call_caller(lua_State *L) {
    lua_Debug caller;
    assert(lua_getstack(L,2,&caller));
    const char *name=lua_getlocal(L,&caller,1);
    assert(name && !strcmp(name,"(C temporary)") && lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    lua_pushinteger(L,8);
    assert(lua_setlocal(L,&caller,1));
    if (lua_toboolean(L,1)) {
        lua_pushliteral(L,"sync call error");
        return lua_error(L);
    }
    lua_pushinteger(L,99);
    return 1;
}

static int sync_call_handler(lua_State *L) {
    assert(!strcmp(lua_tostring(L,1),"sync call error"));
    lua_pushliteral(L,"handled sync call error");
    return 1;
}

static int sync_call_outer(lua_State *L) {
    int mode=(int)lua_tointeger(L,1);
    lua_settop(L,0);
    lua_pushinteger(L,7);
    int handler=0;
    if (mode==3) {
        lua_pushcfunction(L,sync_call_handler);
        handler=2;
    }
    assert(luaL_loadstring(L,"local arg=...; local result=edit_sync_call_caller(arg); return result")
           ==LUA_OK);
    lua_pushboolean(L,mode>=2);
    if (mode==0) lua_call(L,1,1);
    else assert(lua_pcall(L,1,1,handler)==(mode>=2 ? LUA_ERRRUN : LUA_OK));
    assert(lua_tointeger(L,1)==8 && lua_gettop(L)==(handler ? 3 : 2));
    if (handler) assert(lua_tocfunction(L,2)==sync_call_handler);
    if (mode>=2) {
        assert(lua_type(L,-1)==LUA_TSTRING);
        assert(!strcmp(lua_tostring(L,-1),handler ? "handled sync call error" : "sync call error"));
    } else assert(lua_tointeger(L,-1)==99);
    return 0;
}

static int inspect_empty_sync_prefix(lua_State *L) {
    lua_Debug caller;
    assert(lua_getstack(L,2,&caller));
    if (lua_tointeger(L,1)==42) {
        const char *name=lua_getlocal(L,&caller,1);
        assert(name && !strcmp(name,"(C temporary)") && lua_isfunction(L,-1));
        lua_pop(L,1);
        name=lua_getlocal(L,&caller,2);
        assert(name && !strcmp(name,"(C temporary)") && lua_tointeger(L,-1)==42);
        lua_pop(L,1);
        assert(!lua_getlocal(L,&caller,3));
    } else {
        assert(!lua_getlocal(L,&caller,1));
    }
    lua_pushinteger(L,99);
    return 1;
}

static int empty_sync_call_outer(lua_State *L) {
    int mode=(int)lua_tointeger(L,1);
    lua_settop(L,0);
    if (mode<2) {
        assert(luaL_loadstring(L,"local value=inspect_empty_sync_prefix(...); return value")==LUA_OK);
    } else {
        assert(luaL_loadstring(L,
            "return function(arg) local value=inspect_empty_sync_prefix(arg); return value end"
        )==LUA_OK);
        lua_call(L,0,1);
    }
    lua_pushinteger(L,mode<2 ? 42 : -42);
    if (mode%2) assert(lua_pcall(L,1,1,0)==LUA_OK);
    else lua_call(L,1,1);
    assert(lua_gettop(L)==1 && lua_tointeger(L,1)==99);
    return 0;
}

static void check_sync_call_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    lua_pushcfunction(L,edit_sync_call_caller);
    lua_setglobal(L,"edit_sync_call_caller");
    for (int mode=0;mode<=3;++mode) {
        lua_pushcfunction(L,sync_call_outer);
        lua_pushinteger(L,mode);
        lua_call(L,1,0);
    }
    lua_pushcfunction(L,inspect_empty_sync_prefix);
    lua_setglobal(L,"inspect_empty_sync_prefix");
    for (int mode=0;mode<=3;++mode) {
        lua_pushcfunction(L,empty_sync_call_outer);
        lua_pushinteger(L,mode);
        lua_call(L,1,0);
    }
    lua_close(L);
}

static int replaced_sync_handler(lua_State *L) {
    assert(!strcmp(lua_tostring(L,1),"sync call error"));
    lua_pushliteral(L,"replacement handled the error");
    return 1;
}

static int edit_sync_handler(lua_State *L) {
    int index=(int)lua_tointeger(L,1);
    lua_Debug caller;
    assert(lua_getstack(L,2,&caller));
    assert(lua_getlocal(L,&caller,index) && lua_tocfunction(L,-1)==sync_call_handler);
    lua_pop(L,1);
    lua_pushcfunction(L,replaced_sync_handler);
    assert(lua_setlocal(L,&caller,index));
    lua_pushliteral(L,"sync call error");
    return lua_error(L);
}

static int sync_live_handler_outer(lua_State *L) {
    int index=(int)lua_tointeger(L,1);
    lua_settop(L,0);
    lua_pushcfunction(L,sync_call_handler);
    lua_pushvalue(L,1);
    assert(luaL_loadstring(L,"local result=edit_sync_handler(...); return result")==LUA_OK);
    lua_pushinteger(L,index);
    int handler=index==1 ? 1 : -3;
    assert(lua_pcall(L,1,1,handler)==LUA_ERRRUN && lua_gettop(L)==3);
    assert(lua_type(L,3)==LUA_TSTRING && !strcmp(lua_tostring(L,3),"replacement handled the error"));
    assert(lua_tocfunction(L,index)==replaced_sync_handler);
    assert(lua_tocfunction(L,3-index)==sync_call_handler);
    return 0;
}

static void check_sync_live_handler(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    lua_pushcfunction(L,edit_sync_handler);
    lua_setglobal(L,"edit_sync_handler");
    for (int index=1;index<=2;++index) {
        lua_pushcfunction(L,sync_live_handler_outer);
        lua_pushinteger(L,index);
        lua_call(L,1,0);
    }
    lua_close(L);
}

static int edit_yield_call_caller(lua_State *L) {
    int stage=(int)lua_tointeger(L,1);
    lua_Debug caller;
    assert(lua_getstack(L,2,&caller));
    const char *name=lua_getlocal(L,&caller,1);
    assert(name && !strcmp(name,"(C temporary)") && lua_tointeger(L,-1)==(stage==1 ? 7 : 18));
    lua_pop(L,1);
    lua_pushinteger(L,stage==1 ? 8 : 19);
    assert(lua_setlocal(L,&caller,1));
    if (stage==2) {
        lua_newtable(L);
        lua_pushinteger(L,54);
        lua_setfield(L,-2,"live");
        assert(lua_setlocal(L,&caller,2));
        assert(lua_gc(L,LUA_GCCOLLECT)==0);
    }
    lua_pushinteger(L,99);
    return 1;
}

static int yield_call_finish(lua_State *L, int status, lua_KContext context) {
    int mode=(int)context;
    assert(status==(mode>=2 ? LUA_YIELD : LUA_OK));
    assert(lua_gettop(L)==3 && lua_tointeger(L,1)==(mode>=2 ? 19 : 8));
    assert(lua_tointeger(L,3)==99);
    if (mode>=2) {
        assert(lua_istable(L,2));
        assert(lua_getfield(L,2,"live")==LUA_TNUMBER && lua_tointeger(L,-1)==54);
    } else assert(lua_isnil(L,2));
    return 0;
}

static int yield_call_outer(lua_State *L) {
    int mode=(int)lua_tointeger(L,1);
    assert(lua_isyieldable(L));
    lua_settop(L,0);
    lua_pushinteger(L,7);
    lua_pushnil(L);
    const char *source=mode>=2 ?
        "local value=edit_yield_call_caller(1); coroutine.yield(value); return edit_yield_call_caller(2)" :
        "local value=edit_yield_call_caller(1); return value";
    assert(luaL_loadstring(L,source)==LUA_OK);
    int status=LUA_OK;
    if (mode%2) status=lua_pcallk(L,0,1,0,mode,yield_call_finish);
    else lua_callk(L,0,1,mode,yield_call_finish);
    return yield_call_finish(L,status,mode);
}

static void check_yield_call_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_COLIBK,0);
    lua_pushcfunction(L,edit_yield_call_caller);
    lua_setglobal(L,"edit_yield_call_caller");
    for (int mode=0;mode<=3;++mode) {
        lua_State *T=lua_newthread(L);
        lua_pushcfunction(T,yield_call_outer);
        lua_pushinteger(T,mode);
        int n=-1;
        int status=lua_resume(T,L,1,&n);
        if (mode>=2) {
            assert(status==LUA_YIELD && n==1 && lua_tointeger(T,-1)==99);
            lua_pop(T,n);
            lua_Debug caller;
            assert(lua_getstack(T,2,&caller));
            assert(lua_getlocal(T,&caller,1) && lua_tointeger(T,-1)==8);
            lua_pop(T,1);
            lua_pushinteger(T,18);
            assert(lua_setlocal(T,&caller,1));
            status=lua_resume(T,L,0,&n);
        }
        assert(status==LUA_OK && n==0);
        lua_pop(L,1);
    }
    lua_close(L);
}

static void *dispose_yield_prefix(void *ud, void *ptr, size_t old, size_t new_size) {
    assert(old==5 && new_size==0);
    ++*(int *)ud;
    free(ptr);
    return NULL;
}

static int yield_prefix_continue(lua_State *L, int status, lua_KContext context) {
    assert(status==LUA_YIELD && context==0);
    assert(lua_gettop(L)==1 && lua_isnil(L,1));
    return 0;
}

static int yield_with_external_prefix(lua_State *L) {
    int *disposed=lua_touserdata(L,lua_upvalueindex(1));
    char *buffer=malloc(5);
    assert(disposed && buffer);
    memcpy(buffer,"held",5);
    assert(lua_pushexternalstring(L,buffer,4,dispose_yield_prefix,disposed)==buffer);
    assert(luaL_loadstring(L,"local value=coroutine.yield(99)")==LUA_OK);
    lua_callk(L,0,0,0,yield_prefix_continue);
    assert(0);
    return 0;
}

static void check_yield_external_prefix(void) {
    int disposed=0;
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_COLIBK,0);
    lua_State *T=lua_newthread(L);
    lua_pushlightuserdata(T,&disposed);
    lua_pushcclosure(T,yield_with_external_prefix,1);
    int n=-1;
    assert(lua_resume(T,L,0,&n)==LUA_YIELD && n==1 && lua_tointeger(T,-1)==99);
    lua_pop(T,n);
    lua_Debug caller;
    assert(lua_getstack(T,2,&caller));
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && disposed==0);
    lua_pushnil(T);
    assert(lua_setlocal(T,&caller,1));
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && disposed==1);
    assert(lua_resume(T,L,0,&n)==LUA_OK && n==0);
    lua_close(L);
    assert(disposed==1);
}

enum { LIVE_LEN, LIVE_PCALL, LIVE_ARGUMENT, LIVE_USERVALUE, LIVE_UPVALUE };

typedef struct {
    int route, external, disposed;
} LivePrefixRelease;

static void *dispose_live_external(void *ud, void *ptr, size_t old, size_t new_size) {
    LivePrefixRelease *probe=ud;
    assert(old==5 && new_size==0);
    ++probe->disposed;
    free(ptr);
    return NULL;
}

static int dispose_live_table(lua_State *L) {
    LivePrefixRelease *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(probe && lua_istable(L,1));
    ++probe->disposed;
    return 0;
}

static int clear_live_prefix(lua_State *L) {
    LivePrefixRelease *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(probe && !probe->disposed);
    lua_Debug caller;
    assert(lua_getstack(L,probe->route==LIVE_PCALL ? 2 : 1,&caller));
    assert(lua_getlocal(L,&caller,1));
    assert(lua_type(L,-1)==(probe->external ? LUA_TSTRING : LUA_TTABLE));
    lua_pop(L,1);
    lua_pushnil(L);
    assert(lua_setlocal(L,&caller,1));
    if (probe->route>=LIVE_ARGUMENT) {
        /* Only the callee argument, user value or upvalue still owns it. */
        assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->disposed==0);
        if (probe->route==LIVE_ARGUMENT) {
            assert(lua_gettop(L)==1);
            lua_pop(L,1);
        } else if (probe->route==LIVE_USERVALUE) {
            lua_pushnil(L);
            assert(lua_setiuservalue(L,1,1));
        } else {
            lua_pushnil(L);
            lua_replace(L,lua_upvalueindex(2));
        }
    }
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->disposed==1);
    lua_pushinteger(L,99);
    return 1;
}

static int collect_live_prefix(lua_State *L) {
    LivePrefixRelease *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(probe);
    if (probe->external) {
        char *buffer=malloc(5);
        assert(buffer);
        memcpy(buffer,"held",5);
        assert(lua_pushexternalstring(L,buffer,4,dispose_live_external,probe)==buffer);
    } else {
        lua_newtable(L);
        lua_newtable(L);
        lua_pushlightuserdata(L,probe);
        lua_pushcclosure(L,dispose_live_table,1);
        lua_setfield(L,-2,"__gc");
        lua_setmetatable(L,1);
    }
    if (probe->route==LIVE_UPVALUE) {
        lua_pushlightuserdata(L,probe);
        lua_pushvalue(L,1);
        lua_pushcclosure(L,clear_live_prefix,2);
        lua_call(L,0,1);
    } else if (probe->route>=LIVE_ARGUMENT) {
        lua_getglobal(L,"clear_live_prefix");
        if (probe->route==LIVE_USERVALUE) lua_newuserdatauv(L,1,1);
        lua_pushvalue(L,1);
        if (probe->route==LIVE_USERVALUE) assert(lua_setiuservalue(L,-2,1));
        lua_call(L,1,1);
    } else if (probe->route==LIVE_PCALL) {
        assert(luaL_loadstring(L,"local value=clear_live_prefix(); return value")==LUA_OK);
        assert(lua_pcall(L,0,1,0)==LUA_OK);
    } else {
        lua_newtable(L);
        lua_newtable(L);
        lua_getglobal(L,"clear_live_prefix");
        lua_setfield(L,-2,"__len");
        lua_setmetatable(L,2);
        lua_len(L,2);
    }
    assert(lua_isnil(L,1) && lua_tointeger(L,-1)==99);
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->disposed==1);
    return 0;
}

static void check_live_prefix_release(void) {
    for (int route=LIVE_LEN;route<=LIVE_UPVALUE;++route) {
        for (int external=0;external<=1;++external) {
            LivePrefixRelease probe={route,external,0};
            lua_State *L=luaL_newstate();
            assert(L);
            lua_pushlightuserdata(L,&probe);
            lua_pushcclosure(L,clear_live_prefix,1);
            lua_setglobal(L,"clear_live_prefix");
            lua_pushlightuserdata(L,&probe);
            lua_pushcclosure(L,collect_live_prefix,1);
            lua_call(L,0,0);
            lua_close(L);
            assert(probe.disposed==1);
        }
    }
}

static int drop_call_operands(lua_State *L) {
    LivePrefixRelease *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(lua_gettop(L)==1+probe->route);
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && !probe->disposed);
    lua_settop(L,0);
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->disposed==1);
    return 0;
}

static void call_with_operands(lua_State *L, LivePrefixRelease *probe) {
    int prefix=lua_gettop(L);
    if (probe->route) {
        lua_newtable(L);
        lua_newtable(L);
    }
    lua_pushlightuserdata(L,probe);
    lua_pushcclosure(L,drop_call_operands,1);
    if (probe->route) {
        lua_setfield(L,-2,"__call");
        lua_setmetatable(L,-2);
    }
    lua_newtable(L);
    lua_newtable(L);
    lua_pushlightuserdata(L,probe);
    lua_pushcclosure(L,dispose_live_table,1);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_call(L,1,0);
    assert(lua_gettop(L)==prefix && (!prefix || lua_tointeger(L,1)==42));
}

static int pass_call_operands(lua_State *L) {
    call_with_operands(L,lua_touserdata(L,lua_upvalueindex(1)));
    return 0;
}

static void check_call_operand_release(void) {
    for (int prefix=0;prefix<=1;++prefix) {
        for (int callable=0;callable<=1;++callable) {
            LivePrefixRelease probe={callable,0,0};
            lua_State *L=luaL_newstate();
            assert(L);
            lua_pushlightuserdata(L,&probe);
            lua_pushcclosure(L,pass_call_operands,1);
            if (prefix) lua_pushinteger(L,42);
            lua_call(L,prefix,0);
            assert(probe.disposed==1);
            probe.disposed=0;
            if (prefix) lua_pushinteger(L,42);
            call_with_operands(L,&probe);
            lua_close(L);
            assert(probe.disposed==1);
        }
    }
}

static void replace_yield_handler_slot(lua_State *L, int index) {
    lua_Debug caller;
    assert(lua_getstack(L,2,&caller));
    assert(lua_getlocal(L,&caller,index) && lua_tocfunction(L,-1)==sync_call_handler);
    lua_pop(L,1);
    lua_pushboolean(L,1);
    lua_pushcclosure(L,replaced_sync_handler,1);
    assert(lua_setlocal(L,&caller,index));
    assert(lua_gc(L,LUA_GCCOLLECT)==0);
}

static int fail_yield_handler(lua_State *L) {
    int index=(int)lua_tointeger(L,1);
    if (index) replace_yield_handler_slot(L,index);
    lua_pushliteral(L,"sync call error");
    return lua_error(L);
}

static int yield_live_handler_finish(lua_State *L, int status, lua_KContext context) {
    int index=(int)context;
    assert(status==LUA_ERRRUN && lua_gettop(L)==3);
    assert(lua_type(L,3)==LUA_TSTRING && !strcmp(lua_tostring(L,3),"replacement handled the error"));
    assert(lua_tocfunction(L,index)==replaced_sync_handler);
    assert(lua_tocfunction(L,3-index)==sync_call_handler);
    return 0;
}

static int yield_live_handler_outer(lua_State *L) {
    int mode=(int)lua_tointeger(L,1);
    int index=mode%2+1;
    assert(lua_isyieldable(L));
    lua_settop(L,0);
    lua_pushcfunction(L,sync_call_handler);
    lua_pushvalue(L,1);
    const char *source=mode<2 ? "local result=fail_yield_handler(...); return result" :
        "coroutine.yield(99); local result=fail_yield_handler(0); return result";
    assert(luaL_loadstring(L,source)==LUA_OK);
    lua_pushinteger(L,index);
    int status=lua_pcallk(L,1,1,index==1 ? 1 : -3,index,yield_live_handler_finish);
    return yield_live_handler_finish(L,status,index);
}

static void check_yield_live_handler(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_COLIBK,0);
    lua_pushcfunction(L,fail_yield_handler);
    lua_setglobal(L,"fail_yield_handler");
    for (int mode=0;mode<=3;++mode) {
        lua_State *T=lua_newthread(L);
        lua_pushcfunction(T,yield_live_handler_outer);
        lua_pushinteger(T,mode);
        int n=-1;
        int status=lua_resume(T,L,1,&n);
        if (mode>=2) {
            assert(status==LUA_YIELD && n==1 && lua_tointeger(T,-1)==99);
            lua_pop(T,n);
            replace_yield_handler_slot(T,mode%2+1);
            status=lua_resume(T,L,0,&n);
        }
        assert(status==LUA_OK && n==0);
        lua_pop(L,1);
    }
    lua_close(L);
}

typedef struct {
    LivePrefixRelease release;
    lua_State *caller;
    int alias;
} CrossThreadPrefix;

static int edit_cross_thread_prefix(lua_State *L) {
    CrossThreadPrefix *probe=lua_touserdata(L,lua_upvalueindex(1));
    lua_State *caller=probe->caller;
    int top=probe->alias==1 ? 3 : 2;
    assert(L!=caller && lua_gettop(caller)==top);
    assert(lua_type(caller,1)==(probe->release.external ? LUA_TSTRING : LUA_TTABLE));
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && !probe->release.disposed);
    lua_pushnil(caller);
    lua_replace(caller,1);
    assert(lua_isnil(caller,1) && lua_gettop(caller)==top);
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->release.disposed==(probe->alias==0));
    if (probe->alias==1) {
        lua_pushnil(caller);
        lua_replace(caller,2);
    } else if (probe->alias==2) {
        lua_pushnil(caller);
        lua_rawsetp(caller,LUA_REGISTRYINDEX,probe);
    }
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->release.disposed==1);
    return 0;
}

static int cross_thread_prefix_outer(lua_State *L) {
    CrossThreadPrefix *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(L==probe->caller);
    if (probe->release.external) {
        char *buffer=malloc(5);
        assert(buffer);
        memcpy(buffer,"held",5);
        assert(lua_pushexternalstring(L,buffer,4,dispose_live_external,&probe->release)==buffer);
    } else {
        lua_newtable(L);
        lua_newtable(L);
        lua_pushlightuserdata(L,&probe->release);
        lua_pushcclosure(L,dispose_live_table,1);
        lua_setfield(L,-2,"__gc");
        lua_setmetatable(L,1);
    }
    if (probe->alias==1) lua_pushvalue(L,1);
    else if (probe->alias==2) {
        lua_pushvalue(L,1);
        lua_rawsetp(L,LUA_REGISTRYINDEX,probe);
    }
    lua_State *T=lua_newthread(L);
    lua_pushlightuserdata(T,probe);
    lua_pushcclosure(T,edit_cross_thread_prefix,1);
    lua_call(T,0,0);
    assert(lua_isnil(L,1) && lua_gc(L,LUA_GCCOLLECT)==0 && probe->release.disposed==1);
    return 0;
}

static void check_cross_thread_prefix(void) {
    for (int child=0;child<=1;++child) {
        for (int external=0;external<=1;++external) {
            for (int alias=0;alias<=2;++alias) {
                lua_State *L=luaL_newstate();
                assert(L);
                lua_State *caller=child ? lua_newthread(L) : L;
                CrossThreadPrefix probe={{0,external,0},caller,alias};
                lua_pushlightuserdata(caller,&probe);
                lua_pushcclosure(caller,cross_thread_prefix_outer,1);
                if (child) {
                    int n=-1;
                    assert(lua_resume(caller,L,0,&n)==LUA_OK && n==0);
                } else lua_call(caller,0,0);
                lua_close(L);
                assert(probe.release.disposed==1);
            }
        }
    }
}

enum ContinuationReleaseKind { RELEASE_ARGUMENT, RELEASE_PREFIX, RELEASE_RESULT };
typedef struct {
    LivePrefixRelease release;
    enum ContinuationReleaseKind kind;
    int protected;
} ContinuationRelease;

static void push_continuation_value(lua_State *L, ContinuationRelease *probe) {
    if (probe->release.external) {
        char *buffer=malloc(5);
        assert(buffer);
        memcpy(buffer,"held",5);
        assert(lua_pushexternalstring(L,buffer,4,dispose_live_external,&probe->release)==buffer);
    } else {
        lua_newtable(L);
        lua_newtable(L);
        lua_pushlightuserdata(L,&probe->release);
        lua_pushcclosure(L,dispose_live_table,1);
        lua_setfield(L,-2,"__gc");
        lua_setmetatable(L,-2);
    }
}

static void drop_continuation_value(lua_State *L, ContinuationRelease *probe) {
    assert(lua_gettop(L)==1);
    assert(lua_type(L,1)==(probe->release.external ? LUA_TSTRING : LUA_TTABLE));
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && !probe->release.disposed);
    lua_pop(L,1);
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && probe->release.disposed==1);
}

static int release_inner_continue(lua_State *L, int status, lua_KContext context) {
    ContinuationRelease *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(probe && status==LUA_YIELD && context==0);
    if (probe->kind==RELEASE_ARGUMENT) drop_continuation_value(L,probe);
    if (probe->kind!=RELEASE_RESULT) return 0;
    push_continuation_value(L,probe);
    return 1;
}

static int release_inner_yield(lua_State *L) {
    return lua_yieldk(L,0,0,release_inner_continue);
}

static int release_outer_continue(lua_State *L, int status, lua_KContext context) {
    ContinuationRelease *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(probe && status==LUA_YIELD && context==0);
    if (probe->kind!=RELEASE_ARGUMENT) drop_continuation_value(L,probe);
    assert(lua_gettop(L)==0 && probe->release.disposed==1);
    return 0;
}

static int release_outer_yield(lua_State *L) {
    ContinuationRelease *probe=lua_touserdata(L,lua_upvalueindex(1));
    assert(probe && lua_isyieldable(L));
    if (probe->kind==RELEASE_PREFIX) push_continuation_value(L,probe);
    lua_pushlightuserdata(L,probe);
    lua_pushcclosure(L,release_inner_yield,1);
    if (probe->kind==RELEASE_ARGUMENT) push_continuation_value(L,probe);
    int nargs=probe->kind==RELEASE_ARGUMENT;
    int results=probe->kind==RELEASE_RESULT;
    if (probe->protected) lua_pcallk(L,nargs,results,0,0,release_outer_continue);
    else lua_callk(L,nargs,results,0,release_outer_continue);
    assert(0);
    return 0;
}

static void check_continuation_releases(void) {
    for (int protected=0;protected<=1;++protected) {
        for (int external=0;external<=1;++external) {
            for (int kind=RELEASE_ARGUMENT;kind<=RELEASE_RESULT;++kind) {
                ContinuationRelease probe={{LIVE_LEN,external,0},kind,protected};
                lua_State *L=luaL_newstate();
                assert(L);
                lua_State *T=lua_newthread(L);
                lua_pushlightuserdata(T,&probe);
                lua_pushcclosure(T,release_outer_yield,1);
                int n=-1;
                assert(lua_resume(T,L,0,&n)==LUA_YIELD && n==0);
                assert(lua_gc(L,LUA_GCCOLLECT)==0 && !probe.release.disposed);
                assert(lua_resume(T,L,0,&n)==LUA_OK && n==0);
                lua_close(L);
                assert(probe.release.disposed==1);
            }
        }
    }
}

static void guest_finalizer_reservation(void) {
    FinalLedger log={0};
    lua_State *L=lua_newstate(guest_final_alloc,&log,1);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    assert(luaL_loadstring(L,"return collectgarbage('collect')")==LUA_OK);
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,guest_finalizer);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);

    log.fail=1;
    assert(lua_pcall(L,0,0,0)==LUA_OK);
    assert(!log.calls && log.step==1);
    log.fail=0;
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && log.calls==1);
    assert(lua_gc(L,LUA_GCCOLLECT)==0 && log.calls==1);
    lua_close(L);
    assert(!log.ledger.bytes);
}

typedef struct {
    StartupLedger ledger;
    int hold, count, ids[7];
} BatchLedger;
static void *batch_alloc(void *ud,void *p,size_t old,size_t size) {
    BatchLedger *log=ud;
    if (log->hold && size==64 && !p) return NULL;
    return startup_alloc(&log->ledger,p,old,size);
}
static int batch_record(lua_State *L) {
    void *ud;
    lua_getallocf(L,&ud);
    BatchLedger *log=ud;
    assert(log->count<7);
    assert(lua_rawgeti(L,1,1)==LUA_TNUMBER);
    log->ids[log->count++]=(int)lua_tointeger(L,-1);
    return 0;
}
static void batch_add(lua_State *L,int id) {
    lua_createtable(L,1,0);
    lua_pushinteger(L,id);
    lua_rawseti(L,-2,1);
    lua_newtable(L);
    lua_pushcfunction(L,batch_record);
    lua_setfield(L,-2,"__gc");
    lua_setmetatable(L,-2);
    lua_pop(L,1);
}
static void finalizer_order(int closing) {
    BatchLedger log={0};
    lua_State *L=lua_newstate(batch_alloc,&log,42);
    assert(L);
    lua_gc(L,LUA_GCSTOP);
    for (int i=0;i<3;i++) {
        batch_add(L,2*i);
        batch_add(L,2*i+1);
        log.hold=1;
        lua_gc(L,LUA_GCCOLLECT);
        log.hold=0;
        assert(!log.count);
    }
    batch_add(L,6);
    if (!closing) {
        lua_gc(L,LUA_GCCOLLECT);
        assert(log.count==7);
    }
    lua_close(L);
    const int expected[]={1,0,3,2,5,4,6};
    assert(log.count==7 && !log.ledger.bytes);
    for (int i=0;i<7;i++) assert(log.ids[i]==expected[i]);
}
static void frame_layout(int child) {
    StartupLedger log={0};
    lua_State *L=lua_newstate(startup_alloc,&log,1);
    assert(L);
    lua_State *root=L;
    if (child) L=lua_newthread(root);
    size_t base=child ? 5937 : 5001;
    for (int depth=1;depth<=6;depth++) {
        lua_pushcfunction(L,frame_depth);
        lua_pushinteger(L,depth);
        lua_call(L,1,0);
        assert(log.bytes==base+64*(size_t)depth && reported_bytes(L)==log.bytes);
    }
    const size_t remaining[]={3,2,1,1};
    for (size_t i=0;i<4;i++) {
        lua_gc(root,LUA_GCCOLLECT);
        assert(log.bytes==base+64*remaining[i] && reported_bytes(L)==log.bytes);
    }
    lua_close(L);
    assert(!log.bytes);
}
static void state_layout(void) {
    StartupLedger log={0};
    lua_State *main=lua_newstate(startup_alloc,&log,1);
    assert(main && log.bytes==5001 && log.requests==56 && log.handles==1);
    memset(lua_getextraspace(main),0xa5,LUA_EXTRASPACE);
    lua_State *child=lua_newthread(main);
    assert(child && log.bytes==5937 && log.requests==58 && log.handles==2);
    assert(memcmp(lua_getextraspace(main),lua_getextraspace(child),LUA_EXTRASPACE)==0);
    memset(lua_getextraspace(child),0,LUA_EXTRASPACE);
    assert(*(unsigned char *)lua_getextraspace(main)==0xa5);
    lua_close(child);
    assert(!log.bytes);
}
static void alloc_test(void) {
    state_layout();
    finalizer_order(0);
    finalizer_order(1);
    for (int fail=0;fail<=3;fail++) final_layout(fail,0);
    final_layout(0,1);
    guest_finalizer_reservation();
    automatic_allocation_finalizer(AUTO_USERDATA,0);
    automatic_allocation_finalizer(AUTO_TABLE,0);
    automatic_allocation_finalizer(AUTO_TABLE,1);
    automatic_allocation_finalizer(AUTO_BINARY_STRING,0);
    automatic_allocation_finalizer(AUTO_BINARY_STRING,1);
    automatic_allocation_finalizer(AUTO_C_STRING,0);
    automatic_allocation_finalizer(AUTO_C_STRING,1);
    for (int failure=0;failure<=2;++failure) {
        checked_string_allocation(CHECK_INTEGER,failure);
        checked_string_allocation(CHECK_FLOAT,failure);
        checked_string_allocation(CHECK_EXTERNAL,failure);
        checked_string_allocation(CHECK_BORROWED,failure);
    }
    for (int fail=0;fail<=1;++fail) {
        run_preallocation_checkpoint(BEFORE_THREAD,fail);
        run_preallocation_checkpoint(BEFORE_READER,fail);
        run_preallocation_checkpoint(BEFORE_BUFFER,fail);
    }
    run_postallocation_checkpoint(POST_CLOSURE,0);
    closure_allocation_failure(1);
    closure_allocation_failure(2);
    run_postallocation_checkpoint(POST_CONCAT,0);
    concat_reentry();
    check_operator_slots();
    check_table_slots();
    check_close_slots();
    check_gc_caller_slots();
    check_sync_call_slots();
    check_yield_call_slots();
    check_yield_external_prefix();
    check_live_prefix_release();
    check_call_operand_release();
    check_yield_live_handler();
    check_continuation_releases();
    check_cross_thread_prefix();
    check_sync_live_handler();
    for (int count=2;count<=3;++count)
        for (int converted=0;converted<=count;++converted)
            concat_failure_slots(count,converted);
    for (int fail=0;fail<=2;++fail) {
        run_postallocation_checkpoint(POST_FORMAT,fail);
        run_postallocation_checkpoint(POST_VFORMAT,fail);
    }
    frame_layout(0);
    frame_layout(1);
    direct_child_call();
    reenter_parent();
    callback_capacity();
    moving_catalog();
    empty_identity();
    short_bucket_pressure();
    native_string_quota();
    native_cursor_quota();
    startup_quota();
    child_pressure();
    callback_text_quota();
    guest_reader_closure_quota();
    lexer_buffer_quota();
    check_edited_hook_argument();
    hook_stack_quota();
    vararg_hook_stack_quota();
    upvalue_conversion_quota();
    upvalue_conversion_gc();
    source_quota();
    bytecode_source_quota();
    fresh_library_quotas();
    alternate_callers();
    base_rawset_quota();
    move_quota();
    Ledger state = {.reject=1}, strings = {0};
    unsigned seed = luaL_makeseed(NULL);
    assert(!lua_newstate(tracked_alloc, &state, seed));
    assert(!state.live);
    state.reject = 0;
    state.reject_initial_stack = 1;
    assert(!lua_newstate(tracked_alloc, &state, seed) && !state.live);
    state.reject_initial_stack = 0;
    lua_State *L = lua_newstate(tracked_alloc, &state, seed);
    assert(L && state.live);
    void *ud = NULL;
    assert(lua_getallocf(L, &ud) == tracked_alloc && ud == &state);
    lua_setallocf(L, switched_alloc, &state);
    assert(lua_getallocf(L, NULL) == switched_alloc);
    (void)luaL_makeseed(L);
    void *raw = luaL_alloc(NULL, NULL, 0, 24);
    assert(raw && !luaL_alloc(NULL, raw, 24, 0));

    failed_threads(L, &state);
    edit_suspended(L);
    edit_close_slot(L);
    exposed_close_markers(L);
    cleared_error_stack(L);
    captured_error_slots();
    truncated_error_slots();
    replaced_failure();
    close_exposed_register();
    parked_stack_moves();
    move_failed_slots();
    move_back_errors();
    reset_suspended_handler();
    move_yielded_suffix();
    close_base_slots();
    shutdown_main_stack();
    main_thread_counts();
    entry_stack_counts();
    nested_stack_counts();
    parked_frame_counts();
    parked_frame_pressure();
    parked_frame_faults();
    bare_yield_records();
    implicit_return_records();
    implicit_close_errors();
    interrupted_call_chain();
    native_depth_limits();
    immediate_recovery();
    reset_before_close_records();
    protected_record_counts();
    self_stack_counts();
    self_stack_errors();
    library_stack_reset();
    main_resume_debug();
    parked_caller_yield();
    suspended_caller_slots();
    prepared_coroutines();
    noncallable_entries();
    vm_fault_quota();
    base_fault_quota();
    native_name_quota();
    resume_refusal_quota();
    direct_refusal_quota();
    wrapped_error_quota();
    coroutine_diagnostics();
    interrupted_type_error();
    blocked_close_slots();
    base_argument_slots();
    base_integer_slots();
    warning_quota();
    warning_transport_quota();
    protected_argument_slots();
    interrupted_tostring();
    edited_warning_slots();
    load_argument_slots();
    file_argument_slots();
    collector_argument_slots();
    numeric_reader_slots();
    guest_load_diagnostics();
    primitive_error_slots();
    numeric_string_arguments();
    numeric_pattern_arguments();
    interrupted_pattern_iterator();
    numeric_replacement_quota();
    character_argument_slots();
    native_error_frames();
    preserved_operands(L);
    deferred_metamethods();
    failed_register_frames(L);
    deferred_closing(L);
    shared_memory_throw(L);
    deferred_nested_closing(L,0);
    deferred_nested_closing(L,1);
    for (self_close_mode=0; self_close_mode<3; ++self_close_mode) {
        nested_self_close(L,0);
        nested_self_close(L,1);
    }
    lua_gc(L,LUA_GCCOLLECT);
    lua_pushcfunction(L, scalar_handles);
    assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    /* Grow past the inline upvalue catalog. Keep all closures live
     * while checking address identity after an allocator switch. */
    assert(lua_checkstack(L, 2 * LUA_MINSTACK + 1));
    void *slots[2 * LUA_MINSTACK];
    for (int i=0; i<2 * LUA_MINSTACK; ++i) {
        lua_pushinteger(L, i);
        lua_pushcclosure(L, alloc_callback, 1);
        slots[i]=lua_upvalueid(L, -1, 1);
        assert(slots[i]);
        for (int j=0; j<i; ++j) assert(slots[i]!=slots[j]);
    }
    state.reject=1;
    for (int i=0; i<2 * LUA_MINSTACK; ++i) {
        assert(lua_upvalueid(L, i+1, 1)==slots[i]);
        lua_pushlightuserdata(L, slots[i]);
        assert(lua_touserdata(L, -1)==slots[i]);
        lua_pop(L, 1);
    }
    state.reject=0;
    lua_settop(L, 0);
    lua_gc(L, LUA_GCCOLLECT);

    allocation_lifetimes(L, &state);
    userdata_quota(L, &state);
    emergency_quota(L, &state);
    emergency_retry(L, &state);
    thread_lifetimes(L, &state);
    unreachable_threads(L, &state);
    lua_thread_handles(L, &state);
    wrapper_roots();
    writer_boundaries(L, &state);
    dump_lifetimes(L, &state);
    object_lifetimes(L, &state);
    script_allocations(L, &state);
    list_quota(L, &state);
    loop_quota(L, &state);
    table_quotas(L, &state);
    rehash_quotas(L, &state);
    reference_quota(L, &state);
    weak_table_retry(L, &state);
    library_quotas(L, &state);
    string_quota(L, &state);
    concat_quota(L, &state);
    diagnostic_quota(L, &state);
    cached_api_strings(L, &state);
    result_stack_slots();
    stack_quotas(L, &state);
    load_literals(L, &state);
    load_quotas(L, &state);
    lua_pushcfunction(L, ordinary_strings);
    int ordinary = lua_pcall(L, 0, 0, 0);
    state.reject = 0;
    assert(ordinary == LUA_OK);
    buffer_quota(L,&state);
    lua_pushcfunction(L, format_quota);
    assert(!lua_pcall(L, 0, 0, 0));
    lua_pushcfunction(L, conversion_without_allocator);
    int converted = lua_pcall(L, 0, 0, 0);
    state.reject = 0;
    assert(converted == LUA_OK);
    lua_pushcfunction(L, throwing_format);
    int exhausted = lua_pcall(L, 0, 0, 0);
    assert(exhausted == LUA_ERRMEM && state.reject);
    size_t error_length = 0;
    const char *error_message = lua_tolstring(L, -1, &error_length);
    assert(error_length == sizeof("not enough memory")-1);
    assert(error_message && !strcmp(error_message, "not enough memory"));
    assert(lua_pushliteral(L, "not enough memory") == error_message);
    const void *error_object = lua_topointer(L, -1);
    assert(error_object && lua_topointer(L, -2) == error_object);
    lua_pop(L, 1);
    state.reject = 0;
    assert(lua_tostring(L, -1) == error_message);
    lua_pop(L, 1);
    /* lua_error treats the interned memory message specially, even
     * without allocator denial. External strings retain their identity. */
    lua_pushcfunction(L, same_error_text);
    assert(lua_pcall(L, 0, 0, 0) == LUA_ERRMEM);
    lua_pop(L, 1);
    lua_pushcfunction(L, same_error_text);
    lua_pushboolean(L, 1);
    assert(lua_pcall(L, 1, 0, 0) == LUA_ERRRUN);
    lua_pop(L, 1);
    int step = 0;
    lua_pushinteger(L, 27);
    assert(lua_load(L, fail_reader, &step, "=reader", "t") == LUA_ERRRUN);
    assert(step == 2 && lua_gettop(L) == 2 && lua_tointeger(L, 1) == 27);
    assert(!strcmp(lua_tostring(L, 2), "reader failed"));
    lua_pop(L, 2);
    lua_pushcfunction(L, fail_external);
    lua_pushlightuserdata(L, &strings);
    int status = lua_pcall(L, 1, 1, 0);
    state.reject = 0;
    assert(status != LUA_OK && !strings.live);
    lua_pop(L, 1);
    lua_pushcfunction(L, alloc_callback);
    lua_call(L, 0, 1);
    assert(!strcmp(lua_tostring(L,-1),"ok"));
    lua_pushlightuserdata(L, &state);
    assert(lua_newuserdatauv(L, 21, 0));
    assert(lua_newuserdatauv(L, 0, 0));
    luaL_Buffer b;
    char *bytes = luaL_buffinitsize(L, &b, 2*LUAL_BUFFERSIZE);
    memset(bytes, 'a', 2*LUAL_BUFFERSIZE);
    luaL_pushresultsize(&b, 2*LUAL_BUFFERSIZE);
    assert(lua_rawlen(L,-1) == 2*LUAL_BUFFERSIZE);
    static const char borrowed[] = "borrowed";
    assert(lua_pushexternalstring(L, borrowed, sizeof(borrowed)-1, NULL, NULL) == borrowed);
    for (size_t n=3; n<=96; n*=32) {
        char *s = tracked_alloc(&strings, NULL, 0, n+1);
        assert(s);
        memset(s, 'b', n);
        s[1] = s[n] = 0;
        assert(lua_pushexternalstring(L, s, n, tracked_alloc, &strings) == s);
        size_t len = 0;
        assert(lua_tolstring(L, -1, &len) == s && len == n);
    }
    memset(lua_getextraspace(L), 0x5a, LUA_EXTRASPACE);
    lua_State *t = lua_newthread(L);
    assert(t && t != L && t == lua_tothread(L, -1));
    assert(!memcmp(lua_getextraspace(t), lua_getextraspace(L), LUA_EXTRASPACE));
    memset(lua_getextraspace(t), 0, LUA_EXTRASPACE);
    assert(memcmp(lua_getextraspace(t), lua_getextraspace(L), LUA_EXTRASPACE));
    assert(lua_getallocf(t, &ud) == switched_alloc && ud == &state);
    lua_setallocf(t, tracked_alloc, &state);
    assert(lua_getallocf(L, NULL) == tracked_alloc);
    void *object = lua_newuserdatauv(t, 96, 0);
    lua_pushlightuserdata(t, &strings);
    lua_pushcfunction(t, alloc_callback);
    const char *interned = lua_pushliteral(t, "shared");
    lua_xmove(t, L, 4);
    assert(lua_touserdata(L, -4) == object);
    assert(lua_touserdata(L, -3) == &strings);
    assert(lua_tocfunction(L, -2) == alloc_callback);
    assert(lua_tostring(L, -1) == interned);
    lua_pop(L, 1);
    lua_xmove(L, t, 1);
    lua_call(t, 0, 1);
    assert(!strcmp(lua_tostring(t, -1), "ok"));
    lua_settop(L, 0);
    lua_State *cancel = lua_newthread(L), *keep = lua_newthread(L);
    suspend_thread(L, keep);
    for (int i=0; i<8; i++) {
        suspend_thread(L, cancel);
        assert(lua_closethread(cancel, L) == LUA_OK);
    }
    int count = -1;
    assert(lua_resume(keep, L, 0, &count) == LUA_OK && count == 1);
    assert(lua_tointeger(keep, -1) == 19);
    /* This final continuation must be discarded by closing the state. */
    suspend_thread(L, cancel);
    /* A disposal callback may use another independently owned state. */
    CloseProbe probe = {L, lua_newstate(tracked_alloc, &state, seed), &state};
    assert(probe.other);
    lua_newuserdatauv(probe.other, 37, 0);
    char *payload = malloc(5);
    assert(payload);
    memcpy(payload, "last", 5);
    lua_pushexternalstring(L, payload, 4, close_other_state, &probe);
    lua_close(cancel);
    assert(!probe.other && !state.live && !strings.live);
}
