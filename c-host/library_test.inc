/* Fresh C states start without library effects. Direct luaopen_*
 * invocations build new tables. Only require caches a module. */
static int open_math_selected(lua_State *L) {
    luaL_openselectedlibs(L,LUA_MATHLIBK,0);
    return 0;
}

static void fresh_library_quotas(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    lua_pushliteral(L,"fresh");
    assert(!lua_getmetatable(L,-1));
    lua_pop(L,1);
    lua_pushcfunction(L,open_math_selected);
    ledger.reject=1;
    assert(lua_pcall(L,0,0,0)==LUA_ERRMEM);
    assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
    ledger.reject=0;
    lua_pop(L,1);
    assert(lua_getglobal(L,"math")==LUA_TNIL);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE)==LUA_TNIL);
    lua_pop(L,2);
    luaL_openselectedlibs(L,0,0);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_PRELOAD_TABLE)==LUA_TTABLE);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE)==LUA_TNIL);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,"_IO_output")==LUA_TNIL);
    lua_pop(L,3);
    lua_pushcfunction(L,luaopen_math);
    ledger.reject=1;
    assert(lua_pcall(L,0,1,0)==LUA_ERRMEM);
    ledger.reject=0;
    lua_pop(L,1);
    luaL_openselectedlibs(L,LUA_MATHLIBK,0);
    assert(lua_getglobal(L,"math")==LUA_TTABLE);
    ledger.reject=1;
    const void *module=lua_topointer(L,1);
    assert(module);
    ledger.reject=0;
    lua_pushnil(L);
    lua_setfield(L,1,"abs");
    assert(luaopen_math(L)==1 && !lua_rawequal(L,1,2));
    assert(lua_getfield(L,2,"abs")==LUA_TFUNCTION);
    lua_pop(L,2);
    luaL_openselectedlibs(L,LUA_MATHLIBK,0);
    assert(lua_getglobal(L,"math")==LUA_TTABLE && lua_topointer(L,-1)==module);
    assert(lua_getfield(L,-1,"abs")==LUA_TNIL);
    lua_settop(L,0);
    assert(luaopen_string(L)==1);
    lua_pushliteral(L,"text");
    assert(lua_getmetatable(L,-1));
    assert(lua_getfield(L,-1,"__index")==LUA_TTABLE && lua_rawequal(L,1,-1));
    lua_pop(L,1);
    assert(luaopen_string(L)==1 && !lua_rawequal(L,1,4));
    assert(lua_getmetatable(L,2) && !lua_rawequal(L,3,-1));
    assert(lua_getfield(L,-1,"__index")==LUA_TTABLE && lua_rawequal(L,4,-1));
    lua_settop(L,0);
    lua_newtable(L);
    lua_pushvalue(L,1);
    lua_rawseti(L,LUA_REGISTRYINDEX,LUA_RIDX_GLOBALS);
    /* The cached module still needs a slot in the new globals.
     * Refusing its first hash node must leave the module reusable. */
    if (sizeof(void *)==8) {
        lua_pushcfunction(L,open_math_selected);
        ledger.deny_part=24;
        assert(lua_pcall(L,0,0,0)==LUA_ERRMEM);
        ledger.deny_part=0;
        assert(ledger.denied==24);
        lua_pop(L,1);
        assert(lua_getglobal(L,"math")==LUA_TNIL);
        lua_pop(L,1);
        luaL_openselectedlibs(L,LUA_MATHLIBK,0);
        assert(lua_getglobal(L,"math")==LUA_TTABLE && lua_topointer(L,-1)==module);
        lua_pop(L,1);
    }
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_LOADLIBK,0);
    assert(lua_getglobal(L,"_G")==LUA_TTABLE && lua_rawequal(L,1,-1));
    assert(lua_getglobal(L,"require")==LUA_TFUNCTION);
    assert(lua_getglobal(L,"package")==LUA_TTABLE);
    assert(lua_getfield(L,-1,"loaded")==LUA_TTABLE);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE)==LUA_TTABLE);
    assert(lua_rawequal(L,-1,-2));
    lua_close(L);
    assert(!ledger.live);
}
