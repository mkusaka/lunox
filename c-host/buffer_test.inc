/* The same tests run against Lua and the client, including the stack
 * slot occupied by a growing buffer and its value-conversion rules. */
static int buffer_option(lua_State *L) {
    static const char *const options[] = {"first", "last", NULL};
    lua_pushinteger(L, luaL_checkoption(L, 1, "last", options));
    return 1;
}

static int buffer_to_text(lua_State *L) {
    luaL_tolstring(L, 1, NULL);
    return 1;
}

static void buffer_test(lua_State *L) {
    int top = lua_gettop(L);
    luaL_Buffer outer, inner;
    size_t len = 0;
    luaL_buffinit(L, &outer);
    assert(lua_islightuserdata(L,-1) && lua_touserdata(L,-1)==&outer);
    assert(lua_gettop(L) == top + 1);
    luaL_addlstring(&outer, NULL, 0);
    luaL_addlstring(&outer, "a\0b", 3);
    luaL_addchar(&outer, 'c');
    luaL_buffsub(&outer, 1);
    luaL_addstring(&outer, "d");
    luaL_addgsub(&outer, "A--B--", "--", "%s");
    lua_pushinteger(L, 42);
    luaL_addvalue(&outer);
    assert(lua_gettop(L) == top + 1 && luaL_bufflen(&outer) == 12);
    assert(!memcmp(luaL_buffaddr(&outer), "a\0bdA%sB%s42", 12));

    const size_t count = LUAL_BUFFERSIZE * 2 + 17;
    char *first = luaL_buffinitsize(L, &inner, count);
    assert(lua_type(L,-1)==LUA_TUSERDATA);
    assert(lua_rawlen(L,-1)==sizeof(void *)+sizeof(size_t));
    assert(inner.size==count+1);
    memset(first, 'z', count);
    luaL_addsize(&inner, count);
    char *second = luaL_prepbuffsize(&inner, count);
    assert(inner.size==2*count+1);
    char *allocation=luaL_buffaddr(&inner);
    memset(second, 'x', count);
    luaL_pushresultsize(&inner, count);
    assert(lua_tostring(L,-1)==allocation);
    assert(lua_gettop(L) == top + 2);
    luaL_addvalue(&outer);
    assert(lua_type(L,-1)==LUA_TUSERDATA);
    luaL_pushresult(&outer);
    assert(lua_gettop(L) == top + 1);
    const char *s = lua_tolstring(L, -1, &len);
    assert(len == 12 + 2 * count && !memcmp(s, "a\0bdA%sB%s42", 12));
    for (size_t i = 0; i < count; i++)
        assert(s[12 + i] == 'z' && s[12 + count + i] == 'x');
    lua_pop(L, 1);
    assert(!strcmp(luaL_gsub(L, "aaaaa", "aa", "*"), "**a"));
    lua_pop(L, 1);

    lua_newtable(L);
    lua_pushinteger(L, 7);
    lua_setfield(L, -2, "child");
    assert(!luaL_getsubtable(L, -1, "child"));
    assert(lua_istable(L, -1));
    assert(luaL_getsubtable(L, -2, "child"));
    assert(lua_rawequal(L, -1, -2));
    lua_pop(L, 3);

    lua_pushinteger(L, -42);
    assert(!strcmp(luaL_tolstring(L, -1, &len), "-42") && len == 3);
    assert(lua_isinteger(L, -2));
    lua_pop(L, 2);
    lua_pushboolean(L, 0);
    assert(!strcmp(luaL_tolstring(L, -1, NULL), "false"));
    lua_pop(L, 2);
    lua_pushnil(L);
    assert(!strcmp(luaL_tolstring(L, -1, NULL), "nil"));
    lua_pop(L, 2);

    assert(!luaL_dostring(L, "return setmetatable({}, {__name='Box'})"));
    assert(!strncmp(luaL_tolstring(L, -1, &len), "Box: ", 5) && len > 5);
    lua_pop(L, 2);
    assert(!luaL_dostring(L, "return setmetatable({}, {__tostring=function() return 'a\\0b' end})"));
    s = luaL_tolstring(L, -1, &len);
    assert(len == 3 && !memcmp(s, "a\0b", 3));
    lua_pop(L, 2);
    lua_pushcfunction(L, buffer_to_text);
    assert(!luaL_dostring(L, "return setmetatable({}, {__tostring=function() return {} end})"));
    assert(lua_pcall(L, 1, 1, 0) == LUA_ERRRUN);
    lua_pop(L, 1);

    lua_pushcfunction(L, buffer_option);
    lua_call(L, 0, 1);
    assert(lua_tointeger(L, -1) == 1);
    lua_pop(L, 1);
    lua_pushcfunction(L, buffer_option);
    lua_pushliteral(L, "first");
    lua_call(L, 1, 1);
    assert(lua_tointeger(L, -1) == 0);
    lua_pop(L, 1);
    lua_pushcfunction(L, buffer_option);
    lua_pushliteral(L, "%d");
    assert(lua_pcall(L, 1, 1, 0) == LUA_ERRRUN);
    assert(strstr(lua_tostring(L, -1), "invalid option"));
    lua_pop(L, 1);
    assert(lua_gettop(L) == top);
}
