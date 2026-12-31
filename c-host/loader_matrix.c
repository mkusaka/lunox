/* Run loader_matrix.lua unchanged against the official archive and Lunox. */
#include <assert.h>
#include <stdio.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static int c_loader(lua_State *L) {
    lua_getglobal(L, "matrix_guard");
    lua_pushvalue(L, 1);
    lua_call(L, 1, 1);
    lua_toclose(L, 3);

    lua_getfield(L, 2, "protect");
    int protect = lua_toboolean(L, -1);
    lua_pop(L, 1);
    int nargs = 0;
    if (lua_getfield(L, 2, "next") == LUA_TSTRING) {
        lua_getglobal(L, "require");
        lua_insert(L, -2);
        nargs = 1;
    } else {
        lua_pop(L, 1);
        lua_getglobal(L, "matrix_fail");
    }
    if (protect) {
        assert(lua_pcall(L, nargs, 1, 0) == LUA_ERRRUN);
        lua_getglobal(L, "matrix_caught");
        lua_pushvalue(L, -2);
        lua_call(L, 1, 0);
    } else {
        lua_call(L, nargs, 1);
    }
    return 1;
}

static int resume_loader(lua_State *L) {
    lua_State *T = lua_tothread(L, 1);
    assert(T);
    int n;
    int status = lua_resume(T, L, 0, &n);
    assert(n > 0 && lua_checkstack(T, 1));
    lua_pushinteger(L, status);
    lua_pushinteger(L, n);
    /* Leave a failed thread's original error and debug slots on its stack. */
    lua_pushvalue(T, -1);
    lua_xmove(T, L, 1);
    return 3;
}

static int reset_loader(lua_State *L) {
    lua_State *T = lua_tothread(L, 1);
    assert(T);
    int status = lua_resetthread(T);
    lua_pushinteger(L, status);
    if (status != LUA_OK) lua_xmove(T, L, 1);
    else lua_pushnil(L);
    return 2;
}

int main(void) {
    lua_State *L = luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    lua_register(L, "matrix_c_loader", c_loader);
    lua_register(L, "matrix_resume", resume_loader);
    lua_register(L, "matrix_reset", reset_loader);
    if (luaL_dofile(L, "c-host/loader_matrix.lua") != LUA_OK) {
        fprintf(stderr, "%s\n", lua_tostring(L, -1));
        lua_close(L);
        return 1;
    }
    lua_close(L);
    return 0;
}
