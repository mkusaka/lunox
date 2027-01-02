/* The two threads have different values at the same stack offsets.
 * Full collection inside the hook distinguishes visible stale roots from
 * stale cells that have not yet been exposed by advancing the thread top. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static lua_State *hook_thread;
static unsigned finalized;
static int hooked;
static int edit_root;
static unsigned scalar_finalized;

static int scalar_finalize(lua_State *L) {
    (void)L;
    ++scalar_finalized;
    return 0;
}

static int finalize(lua_State *L) {
    unsigned *value = lua_touserdata(L, 1);
    assert(value && (*value == 1 || *value == 2));
    assert(!(finalized & *value));
    finalized |= *value;
    return 0;
}

static long long marker(lua_State *L) {
    return (long long)lua_tointeger(L, 1);
}

static unsigned root(lua_State *L) {
    unsigned *value = lua_touserdata(L, 2);
    return value ? *value : 0;
}

static void hook(lua_State *L, lua_Debug *ar) {
    assert(L == hook_thread && ar->event == LUA_HOOKCALL);
    assert(!hooked++ && lua_gettop(L) == 2);
    assert(lua_isnil(L, 1) || lua_isinteger(L, 1));
    assert(lua_isnil(L, 2) || lua_type(L, 2) == LUA_TUSERDATA);
    printf(" enter=%lld,%u/%u", marker(L), root(L), finalized);
    if (edit_root) {
        lua_pushnil(L);
        lua_replace(L, 2);
    }
    lua_gc(L, LUA_GCCOLLECT);
    assert(lua_gettop(L) == 2);
    printf(" collect=%lld,%u/%u", marker(L), root(L), finalized);
}

struct chunk {
    char bytes[1024];
    size_t len;
};

static int write_chunk(lua_State *L, const void *data, size_t len, void *ud) {
    (void)L;
    struct chunk *chunk = ud;
    if (len == 0) return 0;
    assert(len <= sizeof(chunk->bytes) - chunk->len);
    memcpy(chunk->bytes + chunk->len, data, len);
    chunk->len += len;
    return 0;
}

static void prepare(lua_State *L, unsigned id, int binary) {
    assert(luaL_loadstring(L, "return function() end") == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=hook-window", "b") == LUA_OK);
    }
    lua_call(L, 0, 1);
    lua_pushinteger(L, 100 + id);
    unsigned *value = lua_newuserdatauv(L, sizeof(*value), 0);
    *value = id;
    luaL_setmetatable(L, "hook-window-root");
    lua_pop(L, 1);
    lua_pop(L, 1);
}

enum query {
    NO_QUERY, RAW_LENGTH, RAW_EQUAL, IS_C_FUNCTION, TO_C_FUNCTION, TO_POINTER,
    RAW_GET_HIT, RAW_GET_MISS, RAW_GETI_HIT, RAW_GETI_MISS
};

static void run(int binary, int resume, int precollect, int edit, enum query query) {
    lua_State *L = luaL_newstate();
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    assert(luaL_newmetatable(L, "hook-window-root"));
    lua_pushcfunction(L, finalize);
    lua_setfield(L, -2, "__gc");
    lua_pop(L, 1);
    if (query >= RAW_GET_HIT) {
        lua_pushinteger(L, 101);
        lua_rawseti(L, LUA_REGISTRYINDEX, 1000);
    }

    lua_State *child = lua_newthread(L);
    /* Retain the child off-stack so both closures start at the same slot. */
    int ref = luaL_ref(L, LUA_REGISTRYINDEX);
    // The first slot stays below the function throughout the call.
    if (edit && !resume) {
        lua_pushinteger(L, 99);
        lua_pushinteger(child, 99);
    }
    prepare(L, 1, binary);
    prepare(child, 2, binary);

    finalized = 0;
    hooked = 0;
    edit_root = edit;
    hook_thread = resume ? child : L;
    if (precollect) {
        lua_gc(L, LUA_GCCOLLECT);
        /* The first collection can leave the finalizer arguments in
         * inactive slots of the main thread. The second clears them. */
        lua_gc(L, LUA_GCCOLLECT);
    }
    printf("%s %s precollect=%d", binary ? "binary" : "source",
           resume ? "resume" : "pcall", precollect);
    if (edit) printf(" edit");
    /* These queries on the closure do not overwrite the retired suffix. */
    switch (query) {
    case NO_QUERY:
        break;
    case RAW_LENGTH:
        printf(" lua_rawlen");
        assert(lua_rawlen(hook_thread, -1) == 0);
        break;
    case RAW_EQUAL:
        printf(" lua_rawequal");
        assert(lua_rawequal(hook_thread, -1, -1));
        break;
    case IS_C_FUNCTION:
        printf(" lua_iscfunction");
        assert(!lua_iscfunction(hook_thread, -1));
        break;
    case TO_C_FUNCTION:
        printf(" lua_tocfunction");
        assert(lua_tocfunction(hook_thread, -1) == NULL);
        break;
    case TO_POINTER:
        printf(" lua_topointer");
        assert(lua_topointer(hook_thread, -1) != NULL);
        break;
    case RAW_GET_HIT:
    case RAW_GET_MISS:
    case RAW_GETI_HIT:
    case RAW_GETI_MISS: {
        int indexed = query >= RAW_GETI_HIT;
        int hit = query == RAW_GET_HIT || query == RAW_GETI_HIT;
        lua_Integer key = hit ? 1000 : 1001;
        int top = lua_gettop(hook_thread);
        int type;
        if (indexed) {
            type = lua_rawgeti(hook_thread, LUA_REGISTRYINDEX, key);
        } else {
            lua_pushinteger(hook_thread, key);
            type = lua_rawget(hook_thread, LUA_REGISTRYINDEX);
        }
        assert(lua_gettop(hook_thread) == top + 1);
        assert(type == (hit ? LUA_TNUMBER : LUA_TNIL));
        if (hit) assert(lua_tointeger(hook_thread, -1) == 101);
        lua_pop(hook_thread, 1);
        printf(" %s hit=%d", indexed ? "lua_rawgeti" : "lua_rawget", hit);
        break;
    }
    }
    lua_sethook(hook_thread, hook, LUA_MASKCALL, 0);
    if (resume) {
        int nresults = -1;
        assert(lua_resume(child, L, 0, &nresults) == LUA_OK && nresults == 0);
    } else {
        assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    }
    lua_sethook(hook_thread, NULL, 0, 0);
    assert(hooked == 1 && lua_gettop(hook_thread) == (edit && !resume));
    if (edit && !resume) assert(lua_tointeger(hook_thread, 1) == 99);
    printf(" return=%u", finalized);
    lua_gc(L, LUA_GCCOLLECT);
    printf(" exit=%u\n", finalized);
    assert(finalized == 3);
    luaL_unref(L, LUA_REGISTRYINDEX, ref);
    lua_close(L);
}

static void hook_empty_selection(lua_State *L, lua_Debug *ar) {
    assert(ar->event == LUA_HOOKCALL && !hooked++);
    assert(lua_gettop(L) >= 2 && lua_istable(L, 1));
    lua_getfield(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE);
    assert(lua_rawequal(L, 1, -1));
    lua_pop(L, 1);
    assert(lua_istable(L, 2) ? lua_rawequal(L, 1, 2) : root(L) == 2);
    lua_gc(L, LUA_GCCOLLECT);
    printf(" table-copy=%d collect=%u", lua_istable(L, 2), finalized);
}

static void run_empty_selection(int existing, int binary) {
    lua_State *L = luaL_newstate();
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    assert(luaL_newmetatable(L, "hook-window-root"));
    lua_pushcfunction(L, finalize);
    lua_setfield(L, -2, "__gc");
    lua_pop(L, 1);
    if (existing) {
        if (existing == 1) lua_newtable(L);
        else lua_pushboolean(L, 0);
        lua_setfield(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE);
    }

    assert(luaL_loadstring(L, "return function() local x, y = 1, 2 end") == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=empty-open", "b") == LUA_OK);
    }
    lua_call(L, 0, 1);
    for (unsigned id = 1; id <= 2; ++id) {
        unsigned *value = lua_newuserdatauv(L, sizeof(*value), 0);
        *value = id;
        luaL_setmetatable(L, "hook-window-root");
    }
    lua_settop(L, 1);
    luaL_openselectedlibs(L, 0, 0);
    assert(lua_gettop(L) == 1);

    finalized = 0;
    hooked = 0;
    printf("empty selection existing=%d binary=%d", existing, binary);
    lua_sethook(L, hook_empty_selection, LUA_MASKCALL, 0);
    assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    lua_sethook(L, NULL, 0, 0);
    assert(hooked == 1 && lua_gettop(L) == 0);
    lua_gc(L, LUA_GCCOLLECT);
    assert(finalized == 3);
    printf(" exit=%u\n", finalized);
    lua_close(L);
}

static int fresh_preload_collected;
static int fresh_preload_grew;

static void hook_fresh_preload(lua_State *L, lua_Debug *ar) {
    assert(ar->event == LUA_HOOKCALL && !hooked++ && lua_gettop(L) == 4);
    if (fresh_preload_collected) {
        for (int i = 1; i <= 4; ++i) assert(lua_isnil(L, i));
        return;
    }
    assert(lua_getfield(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE) == LUA_TTABLE);
    assert(lua_rawequal(L, 1, -1) && lua_rawequal(L, 2, -1));
    lua_pop(L, 1);
    if (fresh_preload_grew) {
        assert(lua_type(L, 3) == LUA_TSTRING);
        assert(!strcmp(lua_tostring(L, 3), LUA_PRELOAD_TABLE));
        assert(lua_rawequal(L, 4, LUA_REGISTRYINDEX));
    } else {
        assert(lua_isnil(L, 3) && lua_isnil(L, 4));
    }
}

static void run_fresh_preload(int binary, int sentinel, int collect, int spare) {
    lua_State *L = luaL_newstate();
    assert(L);
    if (sentinel) lua_pushinteger(L, 99);
    assert(luaL_loadstring(L, "return function() local a,b,c,d = 1,2,3,4 end") == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=fresh-preload", "b") == LUA_OK);
    }
    lua_call(L, 0, 1);
    lua_gc(L, LUA_GCSTOP);
    if (spare) {
        // Three hash entries leave one vacant slot in the registry.
        for (int i = 0; i < 3; ++i) {
            char key[] = "extra0";
            key[5] += i;
            lua_pushinteger(L, i);
            lua_setfield(L, LUA_REGISTRYINDEX, key);
        }
    }
    lua_gc(L, LUA_GCCOLLECT);
    luaL_openselectedlibs(L, 0, 0);
    if (collect) lua_gc(L, LUA_GCCOLLECT);
    hooked = 0;
    fresh_preload_collected = collect;
    fresh_preload_grew = !spare;
    lua_sethook(L, hook_fresh_preload, LUA_MASKCALL, 0);
    assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    lua_sethook(L, NULL, 0, 0);
    assert(hooked == 1 && lua_gettop(L) == sentinel);
    if (sentinel) assert(lua_tointeger(L, 1) == 99);
    lua_close(L);
}

typedef struct {
    const char *name;
    const char *last_field;
    int mask;
} FreshLibrary;

static const FreshLibrary *fresh_library;
static int fresh_library_spare;
static int fresh_library_collected;

static void library_key(lua_State *L, int slot) {
    assert(lua_type(L, slot) == LUA_TSTRING);
    assert(!strcmp(lua_tostring(L, slot), fresh_library->name));
}

static void hook_fresh_library(lua_State *L, lua_Debug *ar) {
    assert(ar->event == LUA_HOOKCALL && !hooked++ && lua_gettop(L) == 10);
    lua_sethook(L, NULL, 0, 0);
    if (fresh_library_collected) {
        for (int i = 1; i <= 10; ++i) assert(lua_isnil(L, i));
        return;
    }

    assert(lua_getfield(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE) == LUA_TTABLE);
    assert(lua_rawequal(L, 1, -1));
    lua_pop(L, 1);
    assert(lua_getglobal(L, fresh_library->name) == LUA_TTABLE);
    assert(lua_rawequal(L, 2, -1) && lua_rawequal(L, 3, -1));
    if (!fresh_library->last_field) assert(lua_rawequal(L, 7, -1));
    lua_pop(L, 1);

    if (fresh_library_spare & 2) {
        assert(lua_rawequal(L, 4, 2));
        if (fresh_library_spare & 1) assert(lua_rawequal(L, 5, 2));
        else library_key(L, 5);
    } else {
        library_key(L, 4);
        lua_pushglobaltable(L);
        assert(lua_rawequal(L, 5, -1));
        lua_pop(L, 1);
    }
    int first_retained = 7;
    if (!fresh_library->last_field) {
        lua_pushliteral(L, "");
        assert(lua_getmetatable(L, -1) && lua_rawequal(L, 8, -1));
        if (fresh_library_spare & 1) assert(lua_rawequal(L, 6, -1));
        lua_pop(L, 2);
        first_retained = 9;
    } else if (fresh_library_spare & 1) {
        assert(lua_getfield(L, 2, fresh_library->last_field) != LUA_TNIL);
        assert(lua_rawequal(L, 6, -1));
        lua_pop(L, 1);
    }
    if (!(fresh_library_spare & 1)) {
        assert(lua_getfield(L, LUA_REGISTRYINDEX, LUA_LOADED_TABLE) == LUA_TTABLE);
        assert(lua_rawequal(L, 6, -1));
        lua_pop(L, 1);
    }
    for (int i = first_retained; i <= 10; ++i) assert(lua_tointeger(L, i) == 100 + i);
}

static void run_fresh_library(const FreshLibrary *library, int binary, int sentinel,
                              int collect, int spare) {
    lua_State *L = luaL_newstate();
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    if (sentinel) lua_pushinteger(L, 99);
    assert(luaL_loadstring(L,
        "return function() local a,b,c,d,e,f,g,h,i,j = 1,2,3,4,5,6,7,8,9,10 end") == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=fresh-library", "b") == LUA_OK);
    }
    lua_call(L, 0, 1);
    if (spare & 1) {
        lua_createtable(L, 0, 64);
        lua_setfield(L, LUA_REGISTRYINDEX, LUA_LOADED_TABLE);
    }
    if (spare & 2) {
        lua_createtable(L, 0, 64);
        lua_rawseti(L, LUA_REGISTRYINDEX, LUA_RIDX_GLOBALS);
        lua_newtable(L);
        lua_setfield(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE);
    }
    lua_gc(L, LUA_GCCOLLECT);

    for (int i = 1; i <= 10; ++i) lua_pushinteger(L, 100 + i);
    lua_settop(L, sentinel + 1);
    luaL_openselectedlibs(L, library->mask, 0);
    assert(lua_gettop(L) == sentinel + 1);
    if (collect) lua_gc(L, LUA_GCCOLLECT);

    hooked = 0;
    fresh_library = library;
    fresh_library_spare = spare;
    fresh_library_collected = collect;
    lua_sethook(L, hook_fresh_library, LUA_MASKCALL, 0);
    assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    assert(hooked == 1 && lua_gettop(L) == sentinel);
    if (sentinel) assert(lua_tointeger(L, 1) == 99);
    printf("fresh %s binary=%d sentinel=%d collect=%d spare=%d\n",
           library->name, binary, sentinel, collect, spare);
    lua_close(L);
}

static void hook_cached_selection(lua_State *L, lua_Debug *ar) {
    assert(ar->event == LUA_HOOKCALL && !hooked++);
    assert(lua_gettop(L) == 5);
    assert(lua_istable(L, 1));
    assert(lua_istable(L, 2));
    assert(lua_rawequal(L, 2, 3));
    assert(lua_type(L, 4) == LUA_TUSERDATA);
    assert(lua_tointeger(L, 5) == 105);
    lua_getfield(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE);
    assert(lua_rawequal(L, 1, -1));
    lua_pop(L, 1);
    lua_getglobal(L, "utf8");
    assert(lua_rawequal(L, 2, -1));
    lua_pop(L, 1);
    lua_gc(L, LUA_GCCOLLECT);
    assert(finalized == 1);
    printf(" collect=%u", finalized);
}

static void run_cached_selection(int binary) {
    lua_State *L = luaL_newstate();
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    luaL_openlibs(L);
    assert(luaL_newmetatable(L, "hook-window-root"));
    lua_pushcfunction(L, finalize);
    lua_setfield(L, -2, "__gc");
    lua_pop(L, 1);

    assert(luaL_loadstring(L, "return function() local a,b,c,d,e = 1,2,3,4,5 end") == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=cached-open", "b") == LUA_OK);
    }
    lua_call(L, 0, 1);
    lua_pushinteger(L, 101);
    lua_pushinteger(L, 102);
    for (unsigned id = 1; id <= 2; ++id) {
        unsigned *value = lua_newuserdatauv(L, sizeof(*value), 0);
        *value = id;
        luaL_setmetatable(L, "hook-window-root");
    }
    lua_pushinteger(L, 105);
    lua_settop(L, 1);
    luaL_openlibs(L);
    assert(lua_gettop(L) == 1);

    finalized = 0;
    hooked = 0;
    printf("cached openlibs binary=%d", binary);
    lua_sethook(L, hook_cached_selection, LUA_MASKCALL, 0);
    assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    lua_sethook(L, NULL, 0, 0);
    assert(hooked == 1 && lua_gettop(L) == 0);
    lua_gc(L, LUA_GCCOLLECT);
    assert(finalized == 3);
    printf(" exit=%u\n", finalized);
    lua_close(L);
}

static void hook_scalar(lua_State *L, lua_Debug *ar) {
    if (ar->event != LUA_HOOKCALL) return;
    lua_sethook(L, NULL, 0, 0);
    printf(" scalar top=%d marker=%lld root=%d", lua_gettop(L),
           (long long)lua_tointeger(L, 1), lua_type(L, 3));
    lua_gc(L, LUA_GCCOLLECT);
    printf(" during=%u", scalar_finalized);
}

static int scalar_nested(lua_State *L) {
    assert(lua_gettop(L) == 1);
    lua_pushinteger(L, 10);
    lua_pushinteger(L, 20);
    lua_newuserdatauv(L, 1, 0);
    luaL_setmetatable(L, "scalar-root");
    lua_settop(L, 1);
    lua_pushinteger(L, 77);
    lua_pop(L, 1);
    lua_sethook(L, hook_scalar, LUA_MASKCALL, 0);
    assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    return 0;
}

static void run_scalar(int nested) {
    lua_State *L = luaL_newstate();
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    scalar_finalized = 0;
    assert(luaL_newmetatable(L, "scalar-root"));
    lua_pushcfunction(L, scalar_finalize);
    lua_setfield(L, -2, "__gc");
    lua_pop(L, 1);
    assert(luaL_dostring(L, "return function() return 1,2,3 end") == LUA_OK);
    if (nested) {
        lua_pushcfunction(L, scalar_nested);
        lua_insert(L, 1);
        assert(lua_pcall(L, 1, 0, 0) == LUA_OK);
    } else {
        scalar_nested(L);
    }
    lua_gc(L, LUA_GCCOLLECT);
    printf(" scalar nested=%d after=%u\n", nested, scalar_finalized);
    lua_close(L);
}

enum window_edit { RETAIN_WINDOW, GROW_WINDOW, SHIFT_FUNCTION };
enum window_route { DIRECT_CALL, INITIAL_RESUME, NESTED_CALL };

typedef struct {
    lua_State *selected;
    const void *root;
    enum window_edit edit;
    unsigned root_id;
    int refusals;
    int requests;
    int active;
    size_t old, size;
} WindowAllocation;

static void *window_alloc(void *ud, void *ptr, size_t old, size_t size) {
    WindowAllocation *probe = ud;
    if (probe->active && size) {
        assert(!ptr);
        if (probe->requests++ == 0) {
            probe->old = old;
            probe->size = size;
        }
        assert(old == probe->old && size == probe->size);
        if (probe->requests <= probe->refusals) return NULL;
    }
    return luaL_alloc(NULL, ptr, old, size);
}

static WindowAllocation *window_allocation(lua_State *L) {
    void *ud;
    assert(lua_getallocf(L, &ud) == window_alloc);
    return ud;
}

static const void *park_window(lua_State *L, unsigned id) {
    int top = lua_gettop(L);
    lua_pushinteger(L, 100 + id);
    unsigned *value = lua_newuserdatauv(L, sizeof(*value), 0);
    *value = id;
    luaL_setmetatable(L, "hook-window-root");
    lua_pushinteger(L, 200 + id);
    lua_pushinteger(L, 300 + id);
    lua_settop(L, top);
    return value;
}

static void hook_refusal(lua_State *L, lua_Debug *ar) {
    WindowAllocation *probe = window_allocation(L);
    assert(L == probe->selected && ar->event == LUA_HOOKCALL);
    assert(hooked++ == 0 && lua_gettop(L) == 4);
    int root_slot = probe->edit == SHIFT_FUNCTION ? 1 : 2;
    unsigned id = probe->root_id;
    if (probe->edit == RETAIN_WINDOW) assert(lua_tointeger(L, 1) == 100 + id);
    if (probe->edit == GROW_WINDOW) assert(lua_isnil(L, 1));
    if (probe->edit == SHIFT_FUNCTION) assert(lua_isnil(L, 4));
    assert(lua_touserdata(L, root_slot) == probe->root);
    assert(lua_tointeger(L, root_slot + 1) == 200 + id);
    assert(lua_tointeger(L, root_slot + 2) == 300 + id);
    lua_gc(L, LUA_GCCOLLECT);
    assert(finalized == (3u ^ id));
    probe->active = 1;
    lua_newuserdatauv(L, 13, 0);
    probe->active = 0;
    assert(lua_touserdata(L, root_slot) == probe->root);
}

static int invoke_refusal(lua_State *L, lua_State *from) {
    WindowAllocation *probe = window_allocation(L);
    int top = lua_gettop(L);
    assert(lua_isfunction(L, top));
    if (probe->edit == GROW_WINDOW) {
        lua_settop(L, top + 1);
        lua_settop(L, top);
    } else if (probe->edit == SHIFT_FUNCTION) {
        lua_pushvalue(L, top);
    }
    lua_sethook(L, hook_refusal, LUA_MASKCALL, 0);
    int count = -1;
    int status = from ? lua_resume(L, from, 0, &count) : lua_pcall(L, 0, 0, 0);
    probe->active = 0;
    lua_sethook(L, NULL, 0, 0);
    assert(status == (probe->refusals == 2 ? LUA_ERRMEM : LUA_OK));
    if (status == LUA_ERRMEM) assert(!strcmp(lua_tostring(L, -1), "not enough memory"));
    assert(probe->requests == (probe->refusals ? 2 : 1) && hooked == 1);
    return status;
}

static int inner_refusal(lua_State *L) {
    WindowAllocation *probe = window_allocation(L);
    probe->root = park_window(L, 1);
    lua_pushinteger(L, invoke_refusal(L, NULL));
    return 1;
}

static void run_refusal(int binary, enum window_route route, enum window_edit edit, int refusals) {
    WindowAllocation probe = {.edit = edit, .root_id = route == INITIAL_RESUME ? 2 : 1, .refusals = refusals};
    lua_State *L = lua_newstate(window_alloc, &probe, 42);
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    assert(luaL_newmetatable(L, "hook-window-root"));
    lua_pushcfunction(L, finalize);
    lua_setfield(L, -2, "__gc");
    lua_pop(L, 1);
    lua_State *child = lua_newthread(L);
    luaL_ref(L, LUA_REGISTRYINDEX);
    probe.selected = route == INITIAL_RESUME ? child : L;

    assert(luaL_loadstring(L, "return function() return 11,22,33,44 end") == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=refusal-window", "b") == LUA_OK);
    }
    lua_call(L, 0, 1);
    if (route == INITIAL_RESUME) lua_xmove(L, child, 1);
    finalized = 0;
    hooked = 0;

    int status;
    if (route == NESTED_CALL) {
        park_window(child, 2);
        lua_pushcfunction(L, inner_refusal);
        lua_insert(L, 1);
        assert(lua_pcall(L, 1, 1, 0) == LUA_OK);
        status = (int)lua_tointeger(L, -1);
    } else {
        lua_State *other = route == INITIAL_RESUME ? L : child;
        park_window(other, 3u ^ probe.root_id);
        probe.root = park_window(probe.selected, probe.root_id);
        status = invoke_refusal(probe.selected, route == INITIAL_RESUME ? L : NULL);
    }
    lua_settop(probe.selected, 0);
    lua_gc(L, LUA_GCCOLLECT);
    assert(finalized == 3);
    printf("hook refusal binary=%d route=%d edit=%d refusals=%d status=%d requests=%d (%zu,%zu) finalized=%u\n",
           binary, route, edit, refusals, status, probe.requests, probe.old, probe.size, finalized);
    lua_close(L);
}

typedef struct {
    WindowAllocation allocation;
    int collect;
    int automatic;
    int hooks;
    int warn_in_callback;
    int warnings;
} FirstOpen;

static void check_first_open_strings(lua_State *L, int collect) {
    if (collect) {
        assert(lua_isnil(L, 7) && lua_isnil(L, 8));
        return;
    }
    lua_getglobal(L, LUA_STRLIBNAME);
    assert(lua_istable(L, 7) && lua_rawequal(L, 7, -1));
    lua_pop(L, 1);
    lua_pushliteral(L, "");
    assert(lua_getmetatable(L, -1));
    assert(lua_istable(L, 8) && lua_rawequal(L, 8, -1));
    lua_pop(L, 2);
}

static void check_first_open_slots(lua_State *L, const FirstOpen *probe) {
    if (!probe->automatic) {
        if (probe->collect) {
            for (int slot = 1; slot <= 6; ++slot) assert(lua_isnil(L, slot));
        } else {
            lua_getfield(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE);
            assert(lua_istable(L, 1) && lua_rawequal(L, 1, -1));
            lua_pop(L, 1);
            lua_getglobal(L, LUA_UTF8LIBNAME);
            for (int slot = 2; slot <= 5; ++slot)
                assert(lua_istable(L, slot) && lua_rawequal(L, slot, -1));
            lua_getfield(L, -1, "charpattern");
            assert(lua_type(L, 6) == LUA_TSTRING && lua_rawequal(L, 6, -1));
            lua_pop(L, 2);
        }
    }
    check_first_open_strings(L, probe->collect);
}

static void hook_first_open(lua_State *L, lua_Debug *ar) {
    FirstOpen *probe = *(FirstOpen **)lua_getextraspace(L);
    assert(ar->event == LUA_HOOKCALL && !probe->hooks++ && lua_gettop(L) == 8);
    check_first_open_slots(L, probe);
    lua_setallocf(L, window_alloc, &probe->allocation);
    probe->allocation.active = 1;
    lua_newuserdatauv(L, 13, 0);
    probe->allocation.active = 0;
    assert(lua_gettop(L) == 9 && lua_isuserdata(L, 9));
    check_first_open_slots(L, probe);
}

static void run_first_open(int binary, int automatic, int collect, int wrapped, int refusals) {
    FirstOpen probe = {
        .allocation = {.refusals = refusals}, .collect = collect, .automatic = automatic
    };
    lua_State *L = wrapped ? lua_newstate(window_alloc, &probe.allocation, 42) : luaL_newstate();
    assert(L);
    *(FirstOpen **)lua_getextraspace(L) = &probe;
    lua_gc(L, LUA_GCSTOP);
    assert(luaL_dostring(L,
        "return function() local a,b,c,d,e,f,g,h=1,2,3,4,5,6,7,8 end") == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=first-open", "b") == LUA_OK);
    }
    if (automatic) lua_gc(L, LUA_GCRESTART);
    luaL_openlibs(L);
    lua_gc(L, LUA_GCSTOP);
    assert(lua_gettop(L) == 1);
    if (collect) lua_gc(L, LUA_GCCOLLECT);
    lua_sethook(L, hook_first_open, LUA_MASKCALL, 0);
    int status = lua_pcall(L, 0, 0, 0);
    probe.allocation.active = 0;
    lua_sethook(L, NULL, 0, 0);
    assert(probe.hooks == 1 && status == (refusals == 2 ? LUA_ERRMEM : LUA_OK));
    assert(probe.allocation.requests == (refusals ? 2 : 1));
    if (status == LUA_ERRMEM) {
        assert(lua_gettop(L) == 1 && !strcmp(lua_tostring(L, 1), "not enough memory"));
    } else {
        assert(lua_gettop(L) == 0);
    }
    printf("first open binary=%d automatic=%d collect=%d wrapped=%d refusals=%d status=%d requests=%d (%zu,%zu)\n",
           binary, automatic, collect, wrapped, refusals, status, probe.allocation.requests,
           probe.allocation.old, probe.allocation.size);
    lua_close(L);
}

static void first_open_matrix(void) {
    for (int binary = 0; binary <= 1; ++binary)
        for (int automatic = 0; automatic <= 1; ++automatic)
            for (int collect = 0; collect <= 1; ++collect)
                for (int wrapped = 0; wrapped <= 1; ++wrapped)
                    for (int refusals = 0; refusals <= 2; ++refusals)
                        run_first_open(binary, automatic, collect, wrapped, refusals);
}

enum nested_open_slots { NESTED_RETAIN, NESTED_COLLECT, NESTED_OVERWRITE };

static void check_nested_open_slots(lua_State *L, int mode) {
    if (mode == NESTED_COLLECT) {
        assert(lua_isnil(L, 1) && lua_isnil(L, 2));
    } else if (mode == NESTED_OVERWRITE) {
        assert(lua_tointeger(L, 1) == 51 && lua_tointeger(L, 2) == 52);
    } else {
        lua_getglobal(L, LUA_STRLIBNAME);
        assert(lua_istable(L, 1) && lua_rawequal(L, 1, -1));
        lua_pop(L, 1);
        lua_pushliteral(L, "");
        assert(lua_getmetatable(L, -1));
        assert(lua_istable(L, 2) && lua_rawequal(L, 2, -1));
        lua_pop(L, 2);
    }
}

static void hook_nested_open(lua_State *L, lua_Debug *ar) {
    FirstOpen *probe = *(FirstOpen **)lua_getextraspace(L);
    assert(ar->event == LUA_HOOKCALL && !probe->hooks++ && lua_gettop(L) == 2);
    check_nested_open_slots(L, probe->collect);
    lua_setallocf(L, window_alloc, &probe->allocation);
    probe->allocation.active = 1;
    lua_newuserdatauv(L, 13, 0);
    probe->allocation.active = 0;
    assert(lua_gettop(L) == 3 && lua_isuserdata(L, 3));
    check_nested_open_slots(L, probe->collect);
}

static void receive_nested_warning(void *ud, const char *message, int more) {
    int *warnings = ud;
    assert(*warnings < 2);
    assert(!strcmp(message, *warnings == 0 ? "first" : "second"));
    assert(more == (*warnings == 0));
    ++*warnings;
}

static int enter_nested_open(lua_State *L) {
    FirstOpen *probe = *(FirstOpen **)lua_getextraspace(L);
    assert(lua_gettop(L) == 2 && lua_isfunction(L, 2));
    if (lua_type(L, 1) == LUA_TSTRING)
        assert(!strcmp(luaL_checkstring(L, 1), "hook"));
    if (probe->collect == NESTED_OVERWRITE) {
        lua_pushinteger(L, 51);
        lua_pushinteger(L, 52);
        lua_pop(L, 2);
    }
    if (probe->warn_in_callback) lua_setwarnf(L, receive_nested_warning, &probe->warnings);
    lua_sethook(L, hook_nested_open, LUA_MASKCALL, 0);
    lua_call(L, 0, 0);
    lua_sethook(L, NULL, 0, 0);
    return 0;
}

enum nested_open_route {
    NESTED_CAPTURED, NESTED_LOOKUP, NESTED_REGISTER, NESTED_METATABLE,
    NESTED_LOAD_TEXT, NESTED_LOAD_BINARY, NESTED_DUMP, NESTED_SETUP_CALL,
    NESTED_USERDATA, NESTED_WARNING_BASE, NESTED_WARNING_CALLBACK
};

static void run_nested_open(int binary, int automatic, enum nested_open_slots mode, int refusals,
                            enum nested_open_route route) {
    FirstOpen probe = {
        .allocation = {.refusals = refusals}, .collect = mode,
        .warn_in_callback = route == NESTED_WARNING_CALLBACK
    };
    lua_State *L = lua_newstate(window_alloc, &probe.allocation, 42);
    assert(L);
    *(FirstOpen **)lua_getextraspace(L) = &probe;
    lua_gc(L, LUA_GCSTOP);
    const char *load_source = "return 16";
    struct chunk extra = {0};
    int load_binary = route == NESTED_LOAD_BINARY || route == NESTED_DUMP ||
                      (route == NESTED_SETUP_CALL && binary);
    if (load_binary) {
        assert(luaL_loadstring(L, load_source) == LUA_OK);
        assert(lua_dump(L, write_chunk, &extra, 0) == LUA_OK);
        lua_pop(L, 1);
    }
    static const char *const sources[] = {
        [NESTED_CAPTURED] = "local c=...; local function target() end; return function() c(18,target) end",
        [NESTED_LOOKUP] = "local _ENV=...; local function target() end; return function() c('hook',target) end",
        [NESTED_REGISTER] = "local function target() end; return function() nested_open_probe('hook',target) end",
    };
    int private_environment = route != NESTED_CAPTURED && route != NESTED_REGISTER;
    const char *source = sources[private_environment ? NESTED_LOOKUP : route];
    assert(luaL_loadstring(L, source) == LUA_OK);
    if (binary) {
        struct chunk chunk = {0};
        assert(lua_dump(L, write_chunk, &chunk, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, chunk.bytes, chunk.len, "=nested-open", "b") == LUA_OK);
    }
    if (private_environment) {
        lua_newtable(L);
        lua_pushcfunction(L, enter_nested_open);
        lua_setfield(L, -2, "c");
    } else if (route == NESTED_CAPTURED) {
        lua_pushcfunction(L, enter_nested_open);
    }
    lua_call(L, route != NESTED_REGISTER, 1);
    int closure = luaL_ref(L, LUA_REGISTRYINDEX);
    if (automatic) lua_gc(L, LUA_GCRESTART);
    luaL_openlibs(L);
    if (automatic) lua_gc(L, LUA_GCSTOP);
    assert(lua_gettop(L) == 0);
    if (route == NESTED_REGISTER) lua_register(L, "nested_open_probe", enter_nested_open);
    if (route == NESTED_METATABLE || route == NESTED_USERDATA) {
        assert(luaL_newmetatable(L, "nested-open-probe"));
        assert(lua_istable(L, -1));
        if (route == NESTED_USERDATA) {
            lua_pushcfunction(L, finalize);
            lua_setfield(L, -2, "__gc");
        }
        lua_pop(L, 1);
    }
    assert(lua_gettop(L) == 0);
    lua_pushinteger(L, 27);
    lua_pushinteger(L, 38);
    // A fresh lua_newstate sends its first warning registration to the VM.
    if (route == NESTED_WARNING_BASE)
        lua_setwarnf(L, receive_nested_warning, &probe.warnings);
    if (route == NESTED_USERDATA) {
        finalized = 0;
        for (unsigned id = 1; id <= 2; ++id) {
            unsigned *value = lua_newuserdatauv(L, sizeof(*value), 0);
            *value = id;
            luaL_setmetatable(L, "nested-open-probe");
        }
        lua_pop(L, 2);
    }
    if (route == NESTED_LOAD_TEXT || route == NESTED_LOAD_BINARY ||
        route == NESTED_DUMP || route == NESTED_SETUP_CALL) {
        int status = load_binary
            ? luaL_loadbufferx(L, extra.bytes, extra.len, "=nested-extra", "b")
            : luaL_loadbufferx(L, load_source, strlen(load_source), "=nested-extra", "t");
        assert(status == LUA_OK && lua_gettop(L) == 3 && lua_isfunction(L, -1));
        if (route == NESTED_DUMP) {
            struct chunk dumped = {0};
            assert(lua_dump(L, write_chunk, &dumped, 1) == 0);
            assert(dumped.len > 4 && !memcmp(dumped.bytes, LUA_SIGNATURE, 4));
            assert(lua_gettop(L) == 3 && lua_isfunction(L, -1));
        }
        if (route == NESTED_SETUP_CALL) {
            lua_call(L, 0, 1);
            assert(lua_gettop(L) == 3 && lua_tointeger(L, 3) == 16);
        }
        lua_pop(L, 1);
    }
    lua_rawgeti(L, LUA_REGISTRYINDEX, closure);
    if (mode == NESTED_COLLECT) lua_gc(L, LUA_GCCOLLECT);
    int status = lua_pcall(L, 0, 0, 0);
    probe.allocation.active = 0;
    lua_sethook(L, NULL, 0, 0);
    assert(probe.hooks == 1 && status == (refusals == 2 ? LUA_ERRMEM : LUA_OK));
    assert(probe.allocation.requests == (refusals ? 2 : 1));
    assert(lua_tointeger(L, 1) == 27 && lua_tointeger(L, 2) == 38);
    if (status == LUA_ERRMEM) {
        assert(lua_gettop(L) == 3 && !strcmp(lua_tostring(L, 3), "not enough memory"));
    } else {
        assert(lua_gettop(L) == 2);
    }
    if (route == NESTED_WARNING_BASE || route == NESTED_WARNING_CALLBACK) {
        assert(probe.warnings == 0);
        lua_getglobal(L, "warn");
        lua_pushliteral(L, "first");
        lua_pushliteral(L, "second");
        assert(lua_pcall(L, 2, 0, 0) == LUA_OK && probe.warnings == 2);
        assert(lua_gettop(L) == (status == LUA_ERRMEM ? 3 : 2));
        assert(lua_tointeger(L, 1) == 27 && lua_tointeger(L, 2) == 38);
    }
    static const char *const routes[] = {
        [NESTED_CAPTURED] = "open", [NESTED_LOOKUP] = "lookup",
        [NESTED_REGISTER] = "register", [NESTED_METATABLE] = "metatable",
        [NESTED_LOAD_TEXT] = "load-text", [NESTED_LOAD_BINARY] = "load-binary",
        [NESTED_DUMP] = "dump", [NESTED_SETUP_CALL] = "setup-call",
        [NESTED_USERDATA] = "userdata",
        [NESTED_WARNING_BASE] = "warning-base", [NESTED_WARNING_CALLBACK] = "warning-callback",
    };
    printf("nested %s binary=%d automatic=%d mode=%d refusals=%d status=%d requests=%d (%zu,%zu)\n",
           routes[route], binary, automatic, mode, refusals, status,
           probe.allocation.requests,
           probe.allocation.old, probe.allocation.size);
    if (route == NESTED_USERDATA) {
        assert(finalized == (mode == NESTED_COLLECT ? 3u : 0u));
        lua_gc(L, LUA_GCCOLLECT);
        assert(finalized == 3);
    }
    lua_close(L);
}

static void nested_open_matrix(void) {
    for (int binary = 0; binary <= 1; ++binary)
        for (int automatic = 0; automatic <= 1; ++automatic)
            for (enum nested_open_slots mode = NESTED_RETAIN; mode <= NESTED_OVERWRITE; ++mode)
                for (int refusals = 0; refusals <= 2; ++refusals)
                    run_nested_open(binary, automatic, mode, refusals, NESTED_CAPTURED);
    for (int binary = 0; binary <= 1; ++binary)
        for (int refusals = 0; refusals <= 2; ++refusals) {
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_LOOKUP);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_REGISTER);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_METATABLE);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_LOAD_TEXT);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_LOAD_BINARY);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_DUMP);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_SETUP_CALL);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_USERDATA);
            run_nested_open(binary, 1, NESTED_COLLECT, refusals, NESTED_USERDATA);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_WARNING_BASE);
            run_nested_open(binary, 1, NESTED_RETAIN, refusals, NESTED_WARNING_CALLBACK);
        }
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "first-open")) {
        first_open_matrix();
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "nested-open")) {
        nested_open_matrix();
        return 0;
    }
    assert(argc == 1);
    first_open_matrix();
    nested_open_matrix();
    static const FreshLibrary libraries[] = {
        {LUA_STRLIBNAME, NULL, LUA_STRLIBK},
        {LUA_COLIBNAME, "close", LUA_COLIBK},
        {LUA_DBLIBNAME, "traceback", LUA_DBLIBK},
        {LUA_OSLIBNAME, "tmpname", LUA_OSLIBK},
        {LUA_TABLIBNAME, "sort", LUA_TABLIBK},
        {LUA_UTF8LIBNAME, "charpattern", LUA_UTF8LIBK},
    };
    for (int binary = 0; binary <= 1; ++binary) {
        for (enum window_route route = DIRECT_CALL; route <= NESTED_CALL; ++route)
            for (enum window_edit edit = RETAIN_WINDOW; edit <= SHIFT_FUNCTION; ++edit)
                for (int refusals = 0; refusals <= 2; ++refusals)
                    run_refusal(binary, route, edit, refusals);
        run_scalar(0);
        run_scalar(1);
        run_cached_selection(binary);
        for (int existing = 0; existing <= 2; ++existing)
            run_empty_selection(existing, binary);
        for (int sentinel = 0; sentinel <= 1; ++sentinel)
            for (int collect = 0; collect <= 1; ++collect)
                for (int spare = 0; spare <= 1; ++spare)
                    run_fresh_preload(binary, sentinel, collect, spare);
        for (size_t i = 0; i < sizeof(libraries) / sizeof(*libraries); ++i)
            for (int sentinel = 0; sentinel <= 1; ++sentinel)
                for (int collect = 0; collect <= 1; ++collect)
                    for (int spare = 0; spare < 4; ++spare)
                        run_fresh_library(&libraries[i], binary, sentinel, collect, spare);
        for (int resume = 0; resume <= 1; ++resume) {
            run(binary, resume, 0, 0, NO_QUERY);
            run(binary, resume, 1, 0, NO_QUERY);
            run(binary, resume, 0, 1, NO_QUERY);
            for (enum query query = RAW_LENGTH; query <= RAW_GETI_MISS; ++query)
                run(binary, resume, 0, 0, query);
        }
    }
}
