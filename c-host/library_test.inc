/* Fresh C states start without library effects. Direct luaopen_*
 * invocations build new tables. Only require caches a module. */
static int open_math_selected(lua_State *L) {
    luaL_openselectedlibs(L,LUA_MATHLIBK,0);
    return 0;
}

static size_t reported_bytes(lua_State *L) {
    size_t kb=(size_t)lua_gc(L,LUA_GCCOUNT);
    return kb*1024+(size_t)lua_gc(L,LUA_GCCOUNTB);
}

/* The user-value array is part of the original block. Assigning the
 * last slot must not charge an extra table or any new array storage. */
static void userdata_counts(lua_State *L, Ledger *ledger) {
    typedef union { LUAI_MAXALIGN; } Alignment;
    if (sizeof(void *)!=8 || _Alignof(Alignment)!=16) return;
    lua_gc(L,LUA_GCSTOP);
    const int slots[]={0,1,2,257,65535};
    for (size_t i=0; i<sizeof(slots)/sizeof(*slots); ++i) {
        size_t before=reported_bytes(L);
        assert(lua_newuserdatauv(L,i*13,slots[i]));
        size_t cost=ledger->userdata_bytes;
        assert(reported_bytes(L)==before+cost);
        if (slots[i]) {
            lua_pushinteger(L,73);
            assert(lua_setiuservalue(L,-2,slots[i]));
            assert(reported_bytes(L)==before+cost);
        }
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(reported_bytes(L)==before);
    }
    lua_gc(L,LUA_GCRESTART);
}

static void external_keys(lua_State *L) {
    Ledger storage={0};
    static const char fixed[]="an external string";
    lua_gc(L,LUA_GCSTOP);
    size_t start=reported_bytes(L);
    assert(lua_pushexternalstring(L,fixed,sizeof(fixed)-1,NULL,NULL)==fixed);
    assert(reported_bytes(L)==start+32);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(reported_bytes(L)==start);
    for (size_t len=40; len<=41; ++len) {
        lua_createtable(L,1,1);
        char *s=tracked_alloc(&storage,NULL,0,len+1);
        assert(s);
        memset(s,'z',len);
        s[7]=s[len]=0;
        size_t before=reported_bytes(L);
        assert(lua_pushexternalstring(L,s,len,tracked_alloc,&storage)==s);
        assert(reported_bytes(L)==before+48);
        lua_pushvalue(L,2);
        lua_rawseti(L,1,1);
        assert(reported_bytes(L)==before+48);
        lua_pushinteger(L,73);
        lua_rawset(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(storage.live==1);
        assert(lua_rawgeti(L,1,1)==LUA_TSTRING && lua_tostring(L,-1)==s);
        lua_pop(L,1);
        lua_pushnil(L);
        lua_rawseti(L,1,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(storage.live==(len>40));
        lua_pushnil(L);
        assert(lua_next(L,1) && lua_tointeger(L,-1)==73);
        size_t size=0;
        const char *key=lua_tolstring(L,-2,&size);
        assert(key && size==len && !key[7] && key[len-1]=='z');
        if (len>40) assert(key==s);
        lua_settop(L,0);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!storage.live);
    }
    lua_gc(L,LUA_GCRESTART);
}

static void fresh_library_quotas(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    lua_gc(L,LUA_GCCOLLECT);
    userdata_counts(L,&ledger);
    external_keys(L);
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
