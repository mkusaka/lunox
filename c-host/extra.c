/* Supplement compare.c with direct probes for the remaining basic
 * stack, optional argument, table and metatable operations. */
#include <stdio.h>
#include <string.h>
#include <assert.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static int panic1(lua_State *L) { (void)L; return 0; }
static int panic2(lua_State *L) { (void)L; return 0; }
static int length(lua_State *L) { lua_pushinteger(L, 77); return 1; }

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

int main(void) {
    lua_State *L = luaL_newstate();
    assert(L);
    luaL_openlibs(L);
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
