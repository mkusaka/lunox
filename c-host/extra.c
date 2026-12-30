/* Supplement compare.c with direct probes for the remaining basic
 * stack, optional argument, table and metatable operations. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <assert.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static int panic1(lua_State *L) { (void)L; return 0; }
static int panic2(lua_State *L) { (void)L; return 0; }
static int length(lua_State *L) { lua_pushinteger(L, 77); return 1; }

static int raw_events;

static void observe_raw(lua_State *L, lua_Debug *ar) {
    (void)L;
    (void)ar;
    ++raw_events;
}

static int invalid_raw_key(lua_State *L) {
    lua_newtable(L);
    lua_pushvalue(L, 1);
    lua_pushboolean(L, 1);
    lua_rawset(L, -3);
    return 0;
}

static int intercepted;

static int observe_key(lua_State *L) {
    assert(lua_gettop(L)==3 && lua_istable(L,1));
    ++intercepted;
    assert(lua_tointeger(L,3)==intercepted);
    if (intercepted==1) {
        assert(lua_isnil(L,2));
    } else {
        assert(lua_type(L,2)==LUA_TNUMBER && !lua_isinteger(L,2));
        lua_Number n=lua_tonumber(L,2);
        if (intercepted==2) assert(isnan(n));
        if (intercepted==3) assert(n==0 && signbit(n));
        if (intercepted==4) assert(n==1);
    }
    return 0;
}

/* A number can retrieve an integer slot without being its cursor.
 * lua_next calls findindex without integral conversion. */
static int float_cursor(lua_State *L) {
    lua_createtable(L, 1, 1);
    lua_pushboolean(L, 1);
    lua_rawseti(L, -2, 1);
    lua_pushboolean(L, 1);
    lua_rawseti(L, -2, 0);
    lua_pushvalue(L, 1);
    lua_next(L, -2);
    return 0;
}

/* Raw integer writes preserve the negative handler cache. A generic
 * raw assignment invalidates it even when its key is an integer. */
static void redirect_cache(lua_State *L) {
    assert(luaL_dostring(L,
        "local m={} local sink=setmetatable(table.create(2,0),m) "
        "local t=sink for i=1,2000 do t=setmetatable({}, {__newindex=t}) end "
        "return m, function() t[1]=nil end, function() sink[2]=1 end")==LUA_OK);
    lua_pushinteger(L,11);
    lua_rawseti(L,1,1);
    lua_pushvalue(L,2);
    assert(lua_pcall(L,0,0,0)==LUA_OK);
    lua_pushinteger(L,1);
    lua_pushinteger(L,12);
    lua_rawset(L,1);
    lua_pushvalue(L,2);
    assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
    assert(strstr(lua_tostring(L,-1),"'__newindex' chain too long; possible loop"));
    lua_pop(L,1);
    lua_pushvalue(L,3);
    lua_call(L,0,0);
    lua_pushvalue(L,2);
    assert(lua_pcall(L,0,0,0)==LUA_OK);
    lua_pop(L,3);
}

static void mutation_cursors(lua_State *L) {
    assert(lua_gettop(L)==0);
    lua_createtable(L,8,2);
    lua_pushinteger(L,8);
    assert(!lua_next(L,1) && lua_gettop(L)==1);
    lua_pushnumber(L,3.0);
    lua_pushinteger(L,33);
    lua_rawset(L,1);
    lua_pushnumber(L,2.5);
    lua_pushinteger(L,25);
    lua_rawset(L,1);
    lua_pushinteger(L,2);
    assert(lua_next(L,1) && lua_isinteger(L,2));
    assert(lua_tointeger(L,2)==3 && lua_tointeger(L,3)==33);
    lua_pop(L,1);
    lua_pushnil(L);
    lua_rawseti(L,1,3);
    assert(lua_next(L,1) && !lua_isinteger(L,2));
    assert(lua_tonumber(L,2)==2.5 && lua_tointeger(L,3)==25);
    lua_pop(L,2);
    lua_pushinteger(L,8);
    assert(lua_next(L,1) && lua_tonumber(L,2)==2.5);
    lua_pop(L,2);

    /* Grow both parts, then delete each yielded key before resuming.
     * The iteration order within the hash part is intentionally opaque. */
    for (int i=1;i<=48;++i) {
        lua_pushinteger(L,i);
        lua_rawseti(L,1,i);
    }
    for (int i=1;i<=12;++i) {
        lua_pushfstring(L,"k%d",i);
        lua_pushboolean(L,1);
        lua_rawset(L,1);
    }
    int seen=0;
    lua_pushnil(L);
    while (lua_next(L,1)) {
        assert(++seen<=61);
        lua_pop(L,1);
        lua_pushvalue(L,2);
        lua_pushnil(L);
        lua_rawset(L,1);
    }
    assert(seen==61 && lua_gettop(L)==1);
    lua_pop(L,1);

    lua_createtable(L,8,2);
    lua_newtable(L);
    lua_pushliteral(L,"v");
    lua_setfield(L,2,"__mode");
    lua_setmetatable(L,1);
    lua_newtable(L);
    lua_rawseti(L,1,2);
    lua_pushboolean(L,1);
    lua_setfield(L,1,"live");
    lua_gc(L,LUA_GCCOLLECT);
    lua_gc(L,LUA_GCCOLLECT);
    assert(lua_rawgeti(L,1,2)==LUA_TNIL);
    lua_pop(L,1);
    lua_pushinteger(L,2);
    assert(lua_next(L,1) && !strcmp(lua_tostring(L,2),"live"));
    assert(lua_toboolean(L,3));
    lua_pop(L,3);
}

static int resume_cursor(lua_State *L) {
    return lua_next(L,1) ? 2 : 0;
}

static void hash_cursors(lua_State *L) {
    assert(lua_gettop(L)==0);
    lua_createtable(L,0,32);
    const struct { lua_Number number; lua_Integer integer; } aliases[] = {
        {-0.0,0}, {3.0,3}, {0x1p53,9007199254740992LL}, {-0x1p63,LUA_MININTEGER}
    };
    for (size_t i=0; i<sizeof aliases/sizeof *aliases; ++i) {
        lua_pushnumber(L,aliases[i].number);
        lua_pushboolean(L,1);
        lua_rawset(L,1);
        assert(lua_rawgeti(L,1,aliases[i].integer)==LUA_TBOOLEAN);
        lua_pop(L,1);
        for (int deleted=0; deleted<=1; ++deleted) {
            if (deleted) {
                lua_pushnil(L);
                lua_rawseti(L,1,aliases[i].integer);
            }
            lua_pushcfunction(L,resume_cursor);
            lua_pushvalue(L,1);
            lua_pushnumber(L,aliases[i].number);
            assert(lua_pcall(L,2,0,0)==LUA_ERRRUN);
            assert(!strcmp(lua_tostring(L,-1),"invalid key to 'next'"));
            lua_pop(L,1);
            lua_pushinteger(L,aliases[i].integer);
            assert(!lua_next(L,1));
        }
    }

    const lua_Number floats[] = {0x1p63,-0x1.0000000000001p63,INFINITY,-INFINITY,0.125};
    for (size_t i=0; i<sizeof floats/sizeof *floats; ++i) {
        lua_pushnumber(L,floats[i]);
        lua_pushinteger(L,(lua_Integer)i);
        lua_rawset(L,1);
    }
    lua_pushboolean(L,1);
    lua_setfield(L,1,"removed");
    lua_pushnil(L);
    lua_setfield(L,1,"removed");
    lua_pushcfunction(L,resume_cursor);
    lua_pushvalue(L,1);
    lua_pushliteral(L,"removed");
    assert(lua_pcall(L,2,0,0)==LUA_OK);
    for (int i=1;i<=128;++i) {
        if (i==3) continue;
        lua_pushboolean(L,1);
        lua_rawseti(L,1,i);
    }
    lua_pushcfunction(L,resume_cursor);
    lua_pushvalue(L,1);
    lua_pushliteral(L,"removed");
    assert(lua_pcall(L,2,0,0)==LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L,-1),"invalid key to 'next'"));
    lua_pop(L,1);
    lua_pushinteger(L,3);
    assert(lua_next(L,1) && lua_tointeger(L,2)==4);
    lua_pop(L,2);
    for (size_t i=0; i<sizeof floats/sizeof *floats; ++i) {
        lua_pushnumber(L,floats[i]);
        assert(lua_rawget(L,1)==LUA_TNUMBER && lua_tointeger(L,2)==(lua_Integer)i);
        lua_pop(L,1);
        lua_pushcfunction(L,resume_cursor);
        lua_pushvalue(L,1);
        lua_pushnumber(L,floats[i]);
        assert(lua_pcall(L,2,0,0)==LUA_OK);
    }
    lua_pop(L,1);
}

static void check_cursors(lua_State *L) {
    const lua_Number invalid[] = {1.0, -0.0, NAN};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        lua_pushcfunction(L, float_cursor);
        lua_pushnumber(L, invalid[i]);
        assert(lua_pcall(L, 1, 0, 0) == LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L, -1), "invalid key to 'next'"));
        lua_pop(L, 1);
    }
    lua_pushcfunction(L, float_cursor);
    lua_pushinteger(L, 1);
    assert(lua_pcall(L, 1, 0, 0) == LUA_OK);
}

static void assignment_keys(lua_State *L) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,observe_key);
    lua_setfield(L,-2,"__newindex");
    lua_setmetatable(L,-2);
    for (int i=1; i<=4; ++i) {
        if (i==1) lua_pushnil(L);
        else lua_pushnumber(L,i==2 ? NAN : i==3 ? -0.0 : 1.0);
        lua_pushinteger(L,i);
        lua_settable(L,-3);
    }
    /* A raw write creates an integer slot. An equal float must update it
     * directly, without another metamethod callback. */
    lua_pushnumber(L,1.0);
    lua_pushinteger(L,5);
    lua_rawset(L,-3);
    lua_pushnumber(L,1.0);
    lua_pushinteger(L,6);
    lua_settable(L,-3);
    lua_pushnil(L);
    assert(lua_next(L,-2) && lua_isinteger(L,-2));
    assert(lua_tointeger(L,-2)==1 && lua_tointeger(L,-1)==6);
    assert(intercepted==4);
    lua_pop(L,3);
}

static void raw_operations(lua_State *L) {
    lua_newtable(L);
    lua_pushinteger(L, 7);
    lua_rawseti(L, 1, 3);
    lua_sethook(L, observe_raw, LUA_MASKCALL | LUA_MASKRET, 0);
    assert(lua_rawequal(L, 1, 1) && !lua_rawequal(L, 2, 2));
    lua_pushnil(L);
    assert(lua_next(L, 1));
    assert(lua_tointeger(L, 2) == 3 && lua_tointeger(L, 3) == 7);
    lua_pop(L, 1);
    assert(!lua_next(L, 1) && lua_gettop(L) == 1);
    lua_sethook(L, NULL, 0, 0);
    assert(raw_events == 0);
    lua_pop(L, 1);
    for (int nan_key=0; nan_key<2; ++nan_key) {
        lua_pushcfunction(L, invalid_raw_key);
        if (nan_key) lua_pushnumber(L, NAN);
        else lua_pushnil(L);
        assert(lua_pcall(L, 1, 0, 0) == LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L, -1),
                       nan_key ? "table index is NaN" : "table index is nil"));
        lua_pop(L, 1);
    }
}

static void replacement_globals(lua_State *L) {
    lua_pushglobaltable(L);
    assert(luaL_loadstring(L, "return _ENV") == LUA_OK);
    lua_newtable(L);
    lua_pushinteger(L, 77);
    lua_setfield(L, 3, "x");
    lua_pushvalue(L, 3);
    lua_rawseti(L, LUA_REGISTRYINDEX, LUA_RIDX_GLOBALS);
    assert(lua_getglobal(L, "x") == LUA_TNUMBER && lua_tointeger(L, -1) == 77);
    lua_pop(L, 1);
    lua_pushinteger(L, 88);
    lua_setglobal(L, "y");
    assert(lua_getfield(L, 3, "y") == LUA_TNUMBER && lua_tointeger(L, -1) == 88);
    lua_pop(L, 1);
    assert(luaL_dostring(L, "return _ENV, x+y") == LUA_OK);
    assert(lua_rawequal(L, 3, -2) && lua_tointeger(L, -1) == 165);
    lua_settop(L, 2);
    lua_call(L, 0, 1);
    assert(lua_rawequal(L, 1, 2));
    lua_pop(L, 1);
    lua_rawseti(L, LUA_REGISTRYINDEX, LUA_RIDX_GLOBALS);
}

static void signed_nan(lua_State *L) {
    char text[LUA_N2SBUFFSZ];
    lua_pushnumber(L, -NAN);
    assert(lua_numbertocstring(L, 1, text) == sizeof("-nan"));
    assert(!strcmp(text, "-nan") && !strcmp(lua_tostring(L, 1), text));
    assert(!strcmp(lua_pushfstring(L, "%f:%f:%f", -NAN, -0.0, INFINITY), "-nan:-0.0:inf"));
    lua_pop(L, 2);
}

static void builtin_functions(lua_State *L) {
    lua_State *other = luaL_newstate();
    assert(other);
    luaL_openlibs(other);
    lua_getglobal(other, "type");
    lua_CFunction type = lua_tocfunction(other, -1);
    lua_getglobal(other, "math");
    lua_getfield(other, -1, "abs");
    lua_CFunction abs_fn = lua_tocfunction(other, -1);
    assert(type && abs_fn && type != abs_fn);
    lua_close(other);

    lua_getglobal(L, "math");
    lua_getfield(L, -1, "abs");
    assert(lua_tocfunction(L, -1) == abs_fn);
    lua_pushcfunction(L, abs_fn);
    assert(lua_rawequal(L, -1, -2));
    lua_pushinteger(L, -31);
    lua_call(L, 1, 1);
    assert(lua_tointeger(L, -1) == 31);
    lua_settop(L, 0);
    lua_getglobal(L, "type");
    assert(lua_tocfunction(L, -1) == type);
    lua_pushcfunction(L, type);
    assert(lua_rawequal(L, -1, -2));
    lua_pushnil(L);
    lua_setglobal(L, "type");
    lua_pushinteger(L, 1);
    lua_call(L, 1, 1);
    assert(!strcmp(lua_tostring(L, -1), "number"));
    lua_pop(L, 1);
    lua_setglobal(L, "type");

    lua_pushinteger(L, -17);
    assert(abs_fn(L) == 1 && lua_tointeger(L, -1) == 17);
    lua_settop(L, 0);
    lua_pushinteger(L, 77);
    lua_pushcclosure(L, abs_fn, 1);
    assert(lua_tocfunction(L, -1) == abs_fn);
    lua_pushinteger(L, -18);
    lua_call(L, 1, 1);
    assert(lua_tointeger(L, -1) == 18);
    assert(!lua_tocfunction(L, -1));
    lua_pop(L, 1);
    assert(luaL_loadstring(L, "return ipairs({11})") == LUA_OK);
    assert(!lua_tocfunction(L, -1));
    lua_call(L, 0, 3);
    lua_CFunction step = lua_tocfunction(L, 1);
    assert(step && step != type);
    lua_pushcfunction(L, step);
    assert(lua_rawequal(L, 1, -1));
    lua_settop(L, 0);
}

/* The runner supplies synthetic settings. Never print search paths. */
static int path_reads;
static int path_option(lua_State *L) {
    const char *key=lua_tostring(L,2);
    if (key && !strcmp(key,"LUA_NOENV")) {
        ++path_reads;
        if (path_reads==2) {
            lua_pushliteral(L,"option failed");
            return lua_error(L);
        }
    }
    return 0;
}

static void check_path(lua_State *L,const char *key,const char *expected) {
    assert(lua_getfield(L,-1,key)==LUA_TSTRING);
    assert(!strcmp(lua_tostring(L,-1),expected));
    lua_pop(L,1);
}

static void path_options(lua_State *L,int plain) {
    assert(luaopen_package(L)==1);
    check_path(L,"path",plain ? "" : LUA_PATH_DEFAULT ";versioned;;later");
    check_path(L,"cpath",plain ? "native" : "fallback;" LUA_CPATH_DEFAULT);
    lua_pop(L,1);
    lua_pushboolean(L,1);
    lua_setfield(L,LUA_REGISTRYINDEX,"LUA_NOENV");
    assert(luaopen_package(L)==1);
    check_path(L,"path",LUA_PATH_DEFAULT);
    check_path(L,"cpath",LUA_CPATH_DEFAULT);
    assert(lua_getfield(L,-1,"path")==LUA_TSTRING);
    const char *data=lua_tostring(L,-1);
    const void *wrapper=lua_topointer(L,-1);
    assert(luaopen_package(L)==1);
    assert(lua_getfield(L,-1,"path")==LUA_TSTRING);
    assert(lua_tostring(L,-1)==data && lua_topointer(L,-1)!=wrapper);
    lua_settop(L,0);
    lua_pushnil(L);
    lua_setfield(L,LUA_REGISTRYINDEX,"LUA_NOENV");
    lua_newtable(L);
    lua_pushcfunction(L,path_option);
    lua_setfield(L,-2,"__index");
    lua_setmetatable(L,LUA_REGISTRYINDEX);
    lua_pushcfunction(L,luaopen_package);
    assert(lua_pcall(L,0,1,0)==LUA_ERRRUN);
    assert(path_reads==2 && lua_gettop(L)==1 && !strcmp(lua_tostring(L,-1),"option failed"));
    lua_pop(L,1);
    lua_pushnil(L);
    lua_setmetatable(L,LUA_REGISTRYINDEX);
    assert(luaopen_package(L)==1 && lua_gettop(L)==1);
    check_path(L,"path",plain ? "" : LUA_PATH_DEFAULT ";versioned;;later");
}

/* A 1600-byte prefix outgrows the inline buffer. Refuse the next
 * growth and require the protected boundary to release the first block. */
typedef struct {
    void *pending;
    int refuse,denied;
} PathQuota;

static void *path_alloc(void *ud,void *ptr,size_t old,size_t size) {
    PathQuota *q=ud;
    int tracked=ptr && ptr==q->pending;
    if (!size) {
        if (tracked) q->pending=NULL;
        free(ptr);
        return NULL;
    }
    if (tracked && q->refuse && size>old) {
        assert(old==1601 && size==2401);
        q->denied=1;
        return NULL;
    }
    int first=!ptr && !old && size==1601;
    void *p=realloc(ptr,size);
    if (p && (first || tracked)) q->pending=p;
    return p;
}

static void path_rollback(void) {
    PathQuota quota={0};
    lua_State *L=lua_newstate(path_alloc,&quota,1);
    assert(L);
    lua_pushcfunction(L,luaopen_package);
    quota.refuse=1;
    int status=lua_pcall(L,0,1,0);
    quota.refuse=0;
    assert(status==LUA_ERRMEM && quota.denied && !quota.pending);
    assert(lua_gettop(L)==1);
    lua_pop(L,1);
    assert(luaopen_package(L)==1);
    assert(lua_getfield(L,-1,"path")==LUA_TSTRING);
    assert(lua_rawlen(L,-1)==3602+strlen(LUA_PATH_DEFAULT));
    lua_close(L);
    assert(!quota.pending);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "package-quota")) {
        path_rollback();
        return 0;
    }
    lua_State *L = luaL_newstate();
    assert(L);
    if (argc == 2 && (!strcmp(argv[1], "package-paths") || !strcmp(argv[1], "package-plain"))) {
        path_options(L,!strcmp(argv[1],"package-plain"));
        lua_close(L);
        return 0;
    }
    luaL_openlibs(L);
    if (argc == 2) {
        assert(!strcmp(argv[1], "exit") || !strcmp(argv[1], "exit-close"));
        lua_pushboolean(L, !strcmp(argv[1], "exit-close"));
        lua_setglobal(L, "close_state");
        (void)luaL_dostring(L, "alive=setmetatable({}, {__gc=function() print('closed') end}) "
                         "os.exit(7, close_state)");
        return 1;
    }
    raw_operations(L);
    assignment_keys(L);
    check_cursors(L);
    redirect_cache(L);
    mutation_cursors(L);
    hash_cursors(L);
    replacement_globals(L);
    signed_nan(L);
    assert(lua_gettop(L) == 0);
    builtin_functions(L);
    assert(lua_version(L) == 505);
    assert(strstr(lua_ident, LUA_COPYRIGHT) && strstr(lua_ident, LUA_AUTHORS));
    lua_atpanic(L, panic1);
    assert(lua_atpanic(L, panic2) == panic1);
    assert(lua_checkstack(L, 100));
    luaL_checkstack(L, 200, "stack");
    lua_pushboolean(L, 1);
    lua_pushnumber(L, -3.25);
    assert(lua_toboolean(L, -2));
    assert(lua_absindex(L, -1) == 2);
    assert(lua_isnumber(L, -1) && lua_isstring(L, -1) && !lua_isuserdata(L, -1));
    assert(!strcmp(lua_typename(L, LUA_TNUMBER), "number"));
    assert(luaL_checknumber(L, 2) == -3.25);
    luaL_checkany(L, 2);
    assert(luaL_optinteger(L, 3, 20) == 20);
    assert(luaL_optnumber(L, 2, 1) == -3.25);
    size_t n = 0;
    assert(!strcmp(luaL_optlstring(L, 3, "xyz", &n), "xyz") && n == 3);
    lua_pushstring(L, "xyz");
    assert(!strcmp(luaL_checklstring(L, 3, &n), "xyz") && n == 3);
    lua_rotate(L, 1, 1);
    assert(lua_type(L, 1) == LUA_TSTRING && lua_type(L, 2) == LUA_TBOOLEAN);
    lua_settop(L, 0);
    lua_pushinteger(L, 1);
    lua_pushinteger(L, 3);
    assert(lua_compare(L, 1, 2, LUA_OPLT));
    lua_settop(L, 0);

    lua_newtable(L);
    lua_pushstring(L, "key");
    lua_pushinteger(L, 7);
    lua_settable(L, 1);
    lua_pushstring(L, "key");
    assert(lua_gettable(L, 1) == LUA_TNUMBER && lua_tointeger(L, -1) == 7);
    lua_pop(L, 1);
    lua_pushstring(L, "a");
    lua_pushinteger(L, 8);
    lua_rawset(L, 1);
    lua_pushstring(L, "a");
    assert(lua_rawget(L, 1) == LUA_TNUMBER && lua_tointeger(L, -1) == 8);
    lua_pop(L, 1);
    lua_pushinteger(L, 9);
    lua_seti(L, 1, 4);
    assert(lua_geti(L, 1, 4) == LUA_TNUMBER && lua_tointeger(L, -1) == 9);
    lua_pop(L, 1);

    assert(!lua_getmetatable(L, 1));
    lua_newtable(L);
    lua_pushcfunction(L, length);
    lua_setfield(L, 2, "__len");
    assert(lua_setmetatable(L, 1));
    assert(lua_getmetatable(L, 1));
    lua_pop(L, 1);
    assert(luaL_getmetafield(L, 1, "__len") == LUA_TFUNCTION);
    lua_pop(L, 1);
    assert(luaL_callmeta(L, 1, "__len") == 1 && lua_tointeger(L, -1) == 77);
    lua_pop(L, 1);
    lua_len(L, 1);
    assert(lua_tointeger(L, -1) == 77);
    lua_settop(L, 0);
    const lua_CFunction modules[] = {
        luaopen_base, luaopen_package, luaopen_coroutine, luaopen_debug,
        luaopen_io, luaopen_math, luaopen_os, luaopen_string,
        luaopen_table, luaopen_utf8
    };
    for (size_t i = 0; i < sizeof(modules)/sizeof(modules[0]); ++i) {
        lua_pushcfunction(L, modules[i]);
        assert(lua_pcall(L, 0, 1, 0) == LUA_OK);
        assert(lua_istable(L, -1));
        lua_pop(L, 1);
    }
    lua_close(L);
    puts("extra ok");
}
