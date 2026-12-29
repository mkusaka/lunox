/* An independently compiled, dynamically loaded Lua module. */
#include <lua.h>
#include <lauxlib.h>

static int increment(lua_State *L) {
    lua_Integer v=luaL_checkinteger(L,1);
    lua_pushinteger(L,v+lua_tointeger(L,lua_upvalueindex(1)));
    return 1;
}
int luaopen_increment(lua_State *L) {
    luaL_checkversion(L);
    lua_pushinteger(L,2);
    lua_pushcclosure(L,increment,1);
    return 1;
}
