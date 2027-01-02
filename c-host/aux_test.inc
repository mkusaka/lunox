#include <errno.h>
#include <unistd.h>

static const char *aux_format(lua_State *L, const char *fmt, ...) {
    va_list args;
    va_start(args, fmt);
    const char *result = lua_pushvfstring(L, fmt, args);
    va_end(args);
    return result;
}

static int aux_badtype(lua_State *L) {
    luaL_where(L, 1);
    assert(!strcmp(lua_tostring(L, -1), "aux:2: "));
    luaL_traceback(L, L, "trace", 0);
    const char *trace = lua_tostring(L, -1);
    assert(!strcmp(trace, "trace\nstack traceback:\n\t[C]: in global 'aux_badtype'"
                          "\n\taux:2: in main chunk"));
    lua_pop(L, 2);
    return luaL_typeerror(L, 1, "integer");
}

/* A lua_Debug token names the original live closure even as nested
   callbacks change the stack depth and the visible level. */
static int aux_inner_frame(lua_State *L) {
    lua_Debug *saved = lua_touserdata(L, lua_upvalueindex(1));
    lua_Debug current;
    assert(saved && lua_getstack(L, 2, &current));
    assert(lua_getinfo(L, "f", saved) && lua_getinfo(L, "f", &current));
    assert(lua_rawequal(L, -1, -2));
    lua_pop(L, 2);
    const char *local = lua_getlocal(L, saved, 1);
    assert(local && !strcmp(local, "marker") && !strcmp(lua_tostring(L, -1), "before"));
    lua_pop(L, 1);
    lua_pushliteral(L, "after");
    local = lua_setlocal(L, saved, 1);
    assert(local && !strcmp(local, "marker"));
    return 0;
}

static int aux_outer_frame(lua_State *L) {
    lua_Debug saved;
    assert(lua_getstack(L, 1, &saved));
    lua_pushlightuserdata(L, &saved);
    lua_pushcclosure(L, aux_inner_frame, 1);
    lua_call(L, 0, 0);
    const char *local = lua_getlocal(L, &saved, 1);
    assert(local && !strcmp(local, "marker") && !strcmp(lua_tostring(L, -1), "after"));
    return 0;
}

static void aux_frame_levels(lua_State *L) {
    const char source[] =
        "local probe=...; local function caller(marker) probe(); return marker end; "
        "return caller('before')";
    assert(luaL_loadbuffer(L, source, sizeof(source)-1, "=levels") == LUA_OK);
    lua_pushcfunction(L, aux_outer_frame);
    assert(lua_pcall(L, 1, 1, 0) == LUA_OK);
    assert(!strcmp(lua_tostring(L, -1), "after"));
    lua_pop(L, 1);
}

/* A Lua debugger and a C host must observe the same slots. A valid
   slot holding nil returns (nil, true), an invalid slot only nil. */
static void aux_debug_slots(lua_State *L) {
    const char code[] =
        "local x=...;local get,set=debug.getuservalue,debug.setuservalue; "
        "local a,exists=get(x,1);assert(a==nil and exists==true); "
        "assert(select('#',get(x,0))==1 and get(x,3)==nil); "
        "assert(set(x,42,4294967297)==x and get(x,1)==42); "
        "assert(set(x,'value',-4294967294)==x and get(x,2)=='value'); "
        "assert(set(x,'never',3)==nil);collectgarbage()";
    int base = lua_gettop(L);
    lua_newuserdatauv(L, 1, 2);
    assert(luaL_loadbuffer(L, code, sizeof(code)-1, "=debug-slots") == LUA_OK);
    lua_pushvalue(L, -2);
    assert(lua_pcall(L, 1, 0, 0) == LUA_OK);
    assert(lua_getiuservalue(L, -1, 1) == LUA_TNUMBER && lua_tointeger(L, -1) == 42);
    lua_pop(L, 1);
    assert(lua_getiuservalue(L, -1, 2) == LUA_TSTRING && !strcmp(lua_tostring(L, -1), "value"));
    lua_settop(L, base);
}

static int aux_binary_type(lua_State *L) {
    return luaL_typeerror(L, 1, "integer");
}

static int aux_badself(lua_State *L) {
    return luaL_argerror(L, 1, "expected widget");
}

/* A Lua tail return to a C callback still has a Lua caller, including
   when the receiver redirects through __call. Check both debug levels
   before luaL_argerror unwinds the callback. */
static int aux_tail_probe(lua_State *L) {
    lua_Debug ar;
    assert(lua_getstack(L, 0, &ar) && lua_getinfo(L, "nSt", &ar));
    assert(!strcmp(ar.what, "C") && !ar.istailcall && ar.name);
    assert(!strcmp(ar.namewhat, lua_tostring(L, -1)));
    assert(ar.extraargs == !strcmp(ar.name, "forwarded"));
    char prefix[128];
    int n = snprintf(prefix, sizeof prefix, "trace\nstack traceback:\n\t[C]: in %s '%s'\n",
                     ar.namewhat, ar.name);
    assert(n > 0 && (size_t)n < sizeof prefix);
    luaL_traceback(L, L, "trace", 0);
    assert(!strncmp(lua_tostring(L, -1), prefix, (size_t)n));
    lua_pop(L, 1);
    assert(lua_getstack(L, 1, &ar) && lua_getinfo(L, "St", &ar));
    assert(!strcmp(ar.what, "Lua") && !ar.istailcall);
    return aux_badself(L);
}

static void aux_tail_calls(lua_State *L) {
    const char src[] =
        "local function check() local m={copy=aux_probe}; local alias=aux_probe; "
        "local forwarded=setmetatable({},{__call=aux_probe}); "
        "local function attempt(f,msg) local ok,why=pcall(f); "
        "local expected='aux:1: '..msg..' (expected widget)'; assert(not ok and why==expected,why); "
        "ok,why=coroutine.resume(coroutine.create(f)); assert(not ok and why==expected,why) end; "
        "m['\\255xx']=aux_probe; "
        "attempt(function() m['\\255xx']('field') end, \"bad argument #1 to '\\255xx'\"); "
        "attempt(function() return m['\\255xx']('field') end, \"bad argument #1 to '\\255xx'\"); "
        "attempt(function() return aux_probe('global') end, \"bad argument #1 to 'aux_probe'\"); "
        "attempt(function() return alias('upvalue') end, \"bad argument #1 to 'alias'\"); "
        "attempt(function() return m.copy('field') end, \"bad argument #1 to 'copy'\"); "
        "attempt(function() return m:copy('method') end, \"calling 'copy' on bad self\"); "
        "attempt(function() return forwarded('upvalue') end, \"bad extra argument #1 to 'forwarded'\") "
        "end; check(); assert(load(string.dump(check)))()";
    lua_register(L, "aux_probe", aux_tail_probe);
    assert(luaL_loadbuffer(L, src, sizeof(src)-1, "=aux") == LUA_OK);
    assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
    lua_pushnil(L); lua_setglobal(L, "aux_probe");

    /* An anonymous protected call has no lexical name. Match the current
       loaded table, even when an alias contains non-UTF-8 bytes. */
    const char aliases[] =
        "local registry=debug.getregistry(); local saved=registry._LOADED; registry._LOADED={}; "
        "local callback=...; local function attempt(name) "
        "local ok,why=pcall(callback); "
        "assert(not ok and why==\"bad argument #1 to '\"..name..\"' (expected widget)\",why) end; "
        "attempt('?'); registry._LOADED.test_callback={renamed=callback}; "
        "attempt('test_callback.renamed'); "
        "registry._LOADED.test_callback={['\\255alias']=callback}; "
        "attempt('test_callback.\\255alias'); registry._LOADED.test_callback=nil; attempt('?'); registry._LOADED=saved";
    assert(luaL_loadbuffer(L, aliases, sizeof(aliases)-1, "=aux") == LUA_OK);
    lua_pushcfunction(L, aux_badself);
    assert(lua_pcall(L, 1, 0, 0) == LUA_OK);

    /* Distinct non-UTF-8 bytes in the source, alias and __name must
       survive luaL_where and luaL_typeerror through the same callback. */
    const char detail[] =
        "local t={['a\\254']=...};local arg=setmetatable({},{__name='x\\255y\\0z'}) "
        "return t['a\\254'](arg)";
    const char want[] = "chunk\375:1: bad argument #1 to 'a\376' (integer expected, got x\377y)";
    assert(luaL_loadbuffer(L, detail, sizeof(detail)-1, "=chunk\375") == LUA_OK);
    lua_pushcfunction(L, aux_binary_type);
    assert(lua_pcall(L, 1, 0, 0) == LUA_ERRRUN);
    size_t len;
    const char *error = lua_tolstring(L, -1, &len);
    assert(error && len == sizeof(want)-1 && !memcmp(want, error, len));
    lua_pop(L, 1);
}

/* Replacing __call in the entry hook cannot redirect the in-flight call.
   The same callback and its caller stay visible through a yield. */
static int aux_tail_phase;

static void aux_tail_frame(lua_State *L, int first, int count) {
    lua_Debug ar;
    assert(lua_getstack(L, 0, &ar) && lua_getinfo(L, "nStr", &ar));
    assert(!strcmp(ar.what, "C") && ar.extraargs == 1 && !ar.istailcall);
    assert(ar.name && !strcmp(ar.name, "via") && !strcmp(ar.namewhat, "global"));
    assert(ar.ftransfer == first && ar.ntransfer == count);
    assert(lua_getstack(L, 1, &ar) && lua_getinfo(L, "St", &ar));
    assert(!strcmp(ar.what, "main") && !ar.istailcall);
}

static void aux_tail_hook(lua_State *L, lua_Debug *ar) {
    assert(lua_getinfo(L, "S", ar));
    if (!strcmp(ar->what, "main")) {
        assert(ar->event == (aux_tail_phase ? LUA_HOOKRET : LUA_HOOKCALL));
        assert(aux_tail_phase == 0 || aux_tail_phase == 5);
    } else if (ar->event == LUA_HOOKCALL) {
        assert(aux_tail_phase == 1);
        aux_tail_frame(L, 1, 2);
        lua_getglobal(L, "via");
        lua_pushnil(L);
        lua_setmetatable(L, -2);
        lua_pop(L, 1);
        lua_gc(L, LUA_GCCOLLECT);
    } else {
        assert(ar->event == LUA_HOOKRET && aux_tail_phase == 4);
        aux_tail_frame(L, 4, 1);
        lua_Debug frame;
        assert(lua_getstack(L, 0, &frame));
        assert(lua_getlocal(L, &frame, 2) && lua_tointeger(L, -1) == 9);
        lua_pop(L, 1);
        assert(lua_getlocal(L, &frame, 4) && lua_tointeger(L, -1) == 17);
        lua_pop(L, 1);
    }
    aux_tail_phase++;
}

static int aux_tail_resume(lua_State *L, int status, lua_KContext context) {
    assert(status == LUA_YIELD && context == 31 && aux_tail_phase == 3);
    assert(lua_gettop(L) == 3 && lua_tointeger(L, 3) == 41);
    aux_tail_frame(L, 0, 0);
    aux_tail_phase++;
    lua_pushinteger(L, 17);
    return 1;
}

static int aux_tail_yield(lua_State *L) {
    assert(lua_gettop(L) == 2 && lua_istable(L, 1) && lua_tointeger(L, 2) == 9);
    assert(aux_tail_phase == 2 && !lua_getmetatable(L, 1));
    aux_tail_frame(L, 0, 0);
    aux_tail_phase++;
    lua_pushinteger(L, 13);
    return lua_yieldk(L, 1, 31, aux_tail_resume);
}

static void aux_tail_hooks(lua_State *L) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L, aux_tail_yield);
    lua_setfield(L, -2, "__call");
    lua_setmetatable(L, -2);
    lua_setglobal(L, "via");
    lua_State *thread = lua_newthread(L);
    const char src[] = "return via(9)";
    assert(luaL_loadbuffer(thread, src, sizeof(src)-1, "=aux") == LUA_OK);
    aux_tail_phase = 0;
    lua_sethook(thread, aux_tail_hook, LUA_MASKCALL | LUA_MASKRET, 0);
    int count = 0;
    assert(lua_resume(thread, L, 0, &count) == LUA_YIELD);
    assert(count == 1 && lua_tointeger(thread, -1) == 13 && aux_tail_phase == 3);
    aux_tail_frame(thread, 0, 0);
    lua_pop(thread, 1);
    lua_pushinteger(thread, 41);
    assert(lua_resume(thread, L, 1, &count) == LUA_OK);
    assert(count == 1 && lua_tointeger(thread, -1) == 17 && aux_tail_phase == 6);
    lua_pop(L, 1);
    lua_pushnil(L); lua_setglobal(L, "via");
}

static void aux_tail_count_yield(lua_State *L, lua_Debug *ar) {
    assert(ar->event == LUA_HOOKCOUNT);
    lua_sethook(L, NULL, 0, 0);
    (void)lua_yield(L, 0);
}

static void aux_tail_count(lua_State *L) {
    lua_State *co = lua_newthread(L);
    assert(luaL_loadstring(co, "return function(f,x) return f(x) end") == LUA_OK);
    lua_call(co, 0, 1);
    lua_getglobal(co, "math");
    lua_getfield(co, -1, "abs");
    lua_remove(co, -2);
    lua_pushinteger(co, -42);
    lua_sethook(co, aux_tail_count_yield, LUA_MASKCOUNT, 4);
    int n = 0;
    assert(lua_resume(co, L, 2, &n) == LUA_OK);
    assert(n == 1 && lua_tointeger(co, -1) == 42);
    lua_pop(L, 1);
}

static int aux_edited_tail_resume(lua_State *L, int status, lua_KContext context) {
    assert(status == LUA_YIELD && context == 42 && lua_gettop(L) == 4);
    return 3;  /* the resume arguments, including the nil */
}

static int aux_edited_tail_yield(lua_State *L) {
    assert(lua_gettop(L) == 1 && lua_tointeger(L, 1) == 5);
    lua_pushvalue(L, 1);
    return lua_yieldk(L, 1, 42, aux_edited_tail_resume);
}

/* Stack-index and named-slot writes must share the same cells even for
   call/return events, where yielding is not allowed. */
static int aux_transfer_phase;

static void aux_transfer_hook(lua_State *L, lua_Debug *ar) {
    assert(lua_getinfo(L, "Sr", ar));
    if (strcmp(ar->what, "C")) return;
    int returning = ar->event == LUA_HOOKRET;
    assert(aux_transfer_phase++ == returning);
    int slot = returning ? 2 : 1;
    assert(ar->ftransfer == slot && ar->ntransfer == 1);
    assert(lua_gettop(L) == slot);
    assert(lua_tointeger(L, slot) == (returning ? 44 : -3));
    lua_Debug frame;
    assert(lua_getstack(L, 0, &frame));
    assert(lua_getlocal(L, &frame, slot + 1) == NULL);
    lua_pushinteger(L, returning ? 71 : -42);
    lua_replace(L, slot);
    assert(lua_getlocal(L, &frame, slot));
    assert(lua_tointeger(L, -1) == (returning ? 71 : -42));
    lua_pop(L, 1);
    lua_pushinteger(L, returning ? 73 : -44);
    assert(lua_setlocal(L, &frame, slot));
    assert(lua_tointeger(L, slot) == (returning ? 73 : -44));
    if (returning) {
        lua_pushinteger(L, 79);
        lua_replace(L, slot);
    }
}

static void aux_native_transfers(lua_State *L) {
    const char src[] = "return math.abs(-3)";
    assert(luaL_loadbuffer(L, src, sizeof(src)-1, "=transfer") == LUA_OK);
    aux_transfer_phase = 0;
    lua_sethook(L, aux_transfer_hook, LUA_MASKCALL | LUA_MASKRET, 0);
    assert(lua_pcall(L, 0, 1, 0) == LUA_OK);
    lua_sethook(L, NULL, 0, 0);
    assert(aux_transfer_phase == 2 && lua_tointeger(L, -1) == 79);
    lua_pop(L, 1);
}

/* A binary conversion edits the consumed argument in place. Prefix
   edits must not replace the return values, while result edits must. */
static int aux_binary_phase;

static void aux_binary_hook(lua_State *L, lua_Debug *ar) {
    assert(lua_getinfo(L, "Sr", ar));
    if (strcmp(ar->what, "C")) return;
    const int phase = aux_binary_phase++;
    assert(phase < 3 && ar->event == LUA_HOOKRET);
    assert(ar->ftransfer == (phase ? 3 : 5));
    assert(ar->ntransfer == (phase ? 2 : 1));
    assert(lua_gettop(L) == (phase ? 4 : 5));
    if (!phase) {
        assert(lua_type(L, 3) == LUA_TSTRING && !strcmp(lua_tostring(L, 3), "12"));
        assert(lua_isnil(L, 4) && !strcmp(lua_tostring(L, 5), "A12"));
    } else if (phase == 1) {
        assert(lua_type(L, 2) == LUA_TSTRING && !strcmp(lua_tostring(L, 2), "123"));
        assert(lua_tointeger(L, 3) == 49 && lua_tointeger(L, 4) == 2);
    } else {
        assert(lua_tointeger(L, 1) == -2 && lua_tointeger(L, 2) == 5);
        assert(lua_tointeger(L, 3) == 6 && lua_tointeger(L, 4) == 7);
    }
    lua_Debug frame;
    assert(lua_getstack(L, 0, &frame));
    lua_pushnil(L);
    assert(lua_setlocal(L, &frame, 1));
    lua_pushinteger(L, 90 + phase);
    assert(lua_setlocal(L, &frame, ar->ftransfer));
}

static void aux_vararg_capacity(lua_State *L) {
    int original = lua_gettop(L);
    const char src[] = "return function(width,...values) values.n=width; return ... end";
    assert(luaL_loadbuffer(L, src, sizeof(src)-1, "=capacity") == LUA_OK);
    assert(lua_pcall(L, 0, 1, 0) == LUA_OK);
    /* The function, width and named table already occupy stack slots. */
    const lua_Integer widths[] = {999997, 1000000, 1073741823, 1073741824};
    for (size_t i = 0; i < sizeof(widths) / sizeof(widths[0]); ++i) {
        lua_pushvalue(L, -1);
        lua_pushinteger(L, widths[i]);
        assert(lua_pcall(L, 1, LUA_MULTRET, 0) == LUA_ERRRUN);
        const char *message = lua_tostring(L, -1);
        assert(message && strstr(message, widths[i] == 1073741824
            ? "vararg table has no proper 'n'" : "stack overflow"));
        lua_pop(L, 1);
    }
    lua_pop(L, 1);
    assert(lua_gettop(L) == original);
}

static void aux_binary_transfers(lua_State *L) {
    const char src[] = "local p=string.pack('Bc2',65,12); "
                       "local a,b=string.unpack('B',123); "
                       "return p,a,b,select(-2,5,6,7)";
    assert(luaL_loadbuffer(L, src, sizeof(src)-1, "=binary") == LUA_OK);
    aux_binary_phase = 0;
    lua_sethook(L, aux_binary_hook, LUA_MASKRET, 0);
    assert(lua_pcall(L, 0, 5, 0) == LUA_OK);
    lua_sethook(L, NULL, 0, 0);
    assert(aux_binary_phase == 3);
    assert(lua_tointeger(L, -5) == 90 && lua_tointeger(L, -4) == 91);
    assert(lua_tointeger(L, -3) == 2 && lua_tointeger(L, -2) == 92);
    assert(lua_tointeger(L, -1) == 7);
    lua_pop(L, 5);
}

/* A C target can replace protected-call temporaries. The message
   handler index and the success cell remain live through collection. */
static int aux_edited_handler(lua_State *L) {
    assert(lua_tointeger(L, 1) == 18);
    lua_pushinteger(L, 81);
    return 1;
}

static int aux_edit_protected(lua_State *L) {
    int pos = (int)lua_tointeger(L, 1);
    lua_Debug caller;
    assert(lua_getstack(L, 1, &caller));
    const char *label = lua_getlocal(L, &caller, pos);
    assert(label && !strcmp(label, "(C temporary)") && lua_toboolean(L, -1));
    lua_pop(L, 1);
    if (lua_toboolean(L, 2)) {
        lua_pushcfunction(L, aux_edited_handler);
        assert(lua_setlocal(L, &caller, 2));
        lua_gc(L, LUA_GCCOLLECT);
        lua_pushinteger(L, 18);
        return lua_error(L);
    }
    lua_createtable(L, 1, 0);
    lua_pushinteger(L, pos);
    lua_rawseti(L, -2, 1);
    assert(lua_setlocal(L, &caller, pos));
    lua_gc(L, LUA_GCCOLLECT);
    lua_pushinteger(L, 33);
    return 1;
}

static void aux_protected_slots(lua_State *L) {
    const char src[] = "local f=...; local a,b=pcall(f,1); "
                       "local c,d=xpcall(f,tostring,3); "
                       "local e,g=xpcall(f,tostring,3,true); "
                       "return a[1],b,c[1],d,e,g";
    assert(luaL_loadbuffer(L, src, sizeof(src)-1, "=protected") == LUA_OK);
    lua_pushcfunction(L, aux_edit_protected);
    assert(lua_pcall(L, 1, 6, 0) == LUA_OK);
    assert(lua_tointeger(L, -6) == 1 && lua_tointeger(L, -5) == 33);
    assert(lua_tointeger(L, -4) == 3 && lua_tointeger(L, -3) == 33);
    assert(lua_isboolean(L, -2) && !lua_toboolean(L, -2));
    assert(lua_tointeger(L, -1) == 81);
    lua_pop(L, 6);
}

static int aux_vararg_phase;

static void aux_vararg_hook(lua_State *L, lua_Debug *ar) {
    assert(lua_getinfo(L, "Sr", ar));
    if (strcmp(ar->what, "Lua")) return;
    assert(ar->event == LUA_HOOKCALL && ar->ftransfer == 1 && ar->ntransfer == 1);
    lua_Debug frame;
    assert(lua_getstack(L, 0, &frame));
    if (aux_vararg_phase == 0 || aux_vararg_phase == 2) {
        if (aux_vararg_phase == 2) {
            const char *name = lua_getlocal(L, &frame, 2);
            assert(name && !strcmp(name, "values") && lua_isnil(L, -1));
            lua_pop(L, 1);
        }
        assert(lua_getlocal(L, &frame, -1) && lua_tointeger(L, -1) == 3);
        lua_pop(L, 1);
        assert(lua_getlocal(L, &frame, -3) == NULL);
        lua_pushinteger(L, 81);
        assert(lua_setlocal(L, &frame, -1));
        lua_pushnil(L);
        assert(lua_setlocal(L, &frame, -2));
        assert(lua_getlocal(L, &frame, -2) && lua_isnil(L, -1));
        lua_pop(L, 1);
    } else {
        assert(aux_vararg_phase == 1 && lua_getlocal(L, &frame, -1) == NULL);
        const char *name = lua_getlocal(L, &frame, 2);
        assert(name && !strcmp(name, "values") && lua_istable(L, -1));
        lua_pushinteger(L, 91);
        lua_rawseti(L, -2, 1);
        lua_pop(L, 1);
    }
    ++aux_vararg_phase;
}

static void aux_vararg_transfers(lua_State *L) {
    const char src[] =
        "local function f(x,...) return ... end "
        "local function g(x,...values) return values,... end "
        "local function h(x,...values) local function noop() end; "
        "local t={}; t[1]=values[1]; return t[1],... end "
        "local a,b=f(1,3,5); local t,c,d=g(1,3,5); "
        "local e,u,v=h(1,3,5); return a,b,t,c,d,e,u,v";
    assert(luaL_loadbuffer(L, src, sizeof(src)-1, "=extras") == LUA_OK);
    aux_vararg_phase = 0;
    lua_sethook(L, aux_vararg_hook, LUA_MASKCALL, 0);
    assert(lua_pcall(L, 0, 8, 0) == LUA_OK);
    lua_sethook(L, NULL, 0, 0);
    assert(aux_vararg_phase == 3);
    assert(lua_tointeger(L, -3) == 81 && lua_tointeger(L, -2) == 81 && lua_isnil(L, -1));
    lua_pop(L, 3);
    assert(lua_tointeger(L, -5) == 81 && lua_isnil(L, -4));
    assert(lua_istable(L, -3) && lua_tointeger(L, -2) == 91 && lua_tointeger(L, -1) == 5);
    lua_pop(L, 5);
}

static int aux_failure(lua_State *L) {
    return luaL_error(L, "error %d (%s)", 42, lua_tostring(L, 1));
}

static void aux_warning(void *ud, const char *msg, int more) {
    static const char *const parts[] = {"one", "two", "A", "", "3", "@off",
        "error in ", "__gc", " (", "oops", ")"};
    static const int continuations[] = {1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0};
    int *n = ud;
    assert(*n >= 0 && *n < 11);
    assert(!strcmp(msg, parts[*n]) && more == continuations[*n]);
    ++*n;
}

static void nested_warning(void *ud, const char *msg, int more) {
    lua_State *L = ud;
    if (!strcmp(msg, "raise")) {
        lua_pushliteral(L, "warning error");
        lua_error(L);
    }
    if (!strcmp(msg, "nested")) {
        assert(!more && lua_gettop(L) == 1);
        lua_pushinteger(L, 42);
        lua_setglobal(L, "warning_result");
        return;
    }
    assert(lua_gettop(L) == 2);
    assert(lua_type(L, 2) == LUA_TSTRING);
    if (more) {
        assert(!strcmp(msg, "outer"));
        assert(!luaL_dostring(L, "warn('nested')"));
    } else {
        assert(!strcmp(msg, "17"));
    }
}

static int forced_cycle(lua_State *L) {
    for (int n=1;n<=64;++n)
        if (lua_gc(L,LUA_GCSTEP,(size_t)0)) return n;
    return 0;
}

static void nested_collector_steps(void) {
    /* The 19th link crosses a sweep boundary. The same root is also
     * reachable from the bottom and must be charged only once. */
    static const int cases[][3]={{8,18,32},{8,19,33},{96,19,9},{96,20,10}};
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,cases[i][0]);
        lua_createtable(L,1,0);
        for (int k=0;k<cases[i][1];++k) {
            lua_createtable(L,1,0);
            lua_pushvalue(L,-2);
            lua_rawseti(L,-2,1);
            lua_remove(L,-2);
        }
        lua_pushvalue(L,-1);
        for (int k=0;k<cases[i][1];++k) {
            lua_rawgeti(L,-1,1);
            lua_remove(L,-2);
        }
        lua_pushvalue(L,1);
        lua_rawseti(L,-2,1);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][2]);
        lua_close(L);
    }
}

static void global_collector_steps(void) {
    static const int cases[][3]={{8,2,15},{16,5,16},{56,19,16},{96,19,10}};
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,cases[i][0]);
        lua_createtable(L,1,0);
        for (int k=0;k<cases[i][1];++k) {
            lua_createtable(L,1,0);
            lua_pushvalue(L,-2);
            lua_rawseti(L,-2,1);
            lua_remove(L,-2);
        }
        lua_setglobal(L,"tree");
        assert(lua_gettop(L)==0);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][2]);
        assert(lua_getglobal(L,"tree")==LUA_TTABLE);
        lua_close(L);
    }
}

/* 21 references cross one sweep batch only for distinct strings.
 * lua_pushstring uses the API cache, lua_pushlstring bypasses it. */
static void string_collector_steps(void) {
    static const char text[]="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    for (int kind=0;kind<5;kind++) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
        lua_createtable(L,21,0);
        for (int k=1;k<=21;k++) {
            if (kind==0) lua_pushlstring(L,"aaa",3);
            else if (kind==1) lua_pushfstring(L,"aaa%d",k);
            else if (kind==2 && k>1) lua_rawgeti(L,-1,1);
            else if (kind==4) lua_pushstring(L,text);
            else lua_pushlstring(L,text,sizeof(text)-1);
            lua_rawseti(L,-2,k);
        }
        lua_setglobal(L,"tree");
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==(kind==1 || kind==3 ? 14 : 13));
        lua_close(L);
    }
}

static void userdata_collector_steps(void) {
    /* Step size, user slots, metatable, nested table, calls until pause. */
    static const int cases[][5]={
        {8,0,0,0,12},{8,0,1,0,13},{16,1,0,0,11},{16,2,0,0,12},
        {32,5,1,0,13},{40,2,0,1,11},{96,19,0,1,6},{8,21,1,1,15}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,cases[i][0]);
        lua_newuserdatauv(L,8,cases[i][1]);
        if (cases[i][2]) {
            lua_createtable(L,20,0);
            lua_setmetatable(L,-2);
        }
        if (cases[i][3]) {
            lua_createtable(L,5,0);
            assert(lua_setiuservalue(L,-2,cases[i][1]));
        }
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][4]);
        lua_close(L);
    }
}

static int gc_capture_noop(lua_State *L) {
    (void)L;
    return 0;
}

static void capture_collector_steps(void) {
    /* Step size, upvalues, table captures, calls until pause. */
    static const int cases[][4]={
        {8,0,0,12},{8,1,0,13},{16,2,0,12},{40,5,0,11},
        {8,1,1,14},{8,2,2,15},{32,5,2,14},{96,21,2,7}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,cases[i][0]);
        assert(lua_checkstack(L,cases[i][1]+2));
        for (int k=0;k<cases[i][1];k++) {
            if (k<cases[i][2]) lua_createtable(L,k==0 ? 20 : 5,0);
            else lua_pushnil(L);
        }
        lua_pushcclosure(L,gc_capture_noop,cases[i][1]);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][3]);
        lua_close(L);
    }
}

static void child_collector_steps(void) {
    /* Charge the visible top, not the child's reserved capacity. */
    static const int cases[][4]={
        {8,0,0,13},{16,0,0,11},{16,1,0,12},{32,5,0,12},
        {8,1,1,14},{8,2,2,15},{32,5,2,14},{96,21,2,7}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,cases[i][0]);
        lua_State *child=lua_newthread(L);
        assert(lua_checkstack(child,cases[i][1]+2));
        for (int k=0;k<cases[i][1];k++) {
            if (k<cases[i][2]) lua_createtable(child,k==0 ? 20 : 5,0);
            else lua_pushnil(child);
        }
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][3]);
        assert(lua_gettop(child)==cases[i][1]);
        lua_close(L);
    }
}

static void primitive_collector_steps(void) {
    /* Install in tag order. Shared metatables enter the gray list once. */
    static const int cases[][3]={{8,0,19},{16,0,18},{40,0,15},{96,0,8},
                                  {8,1,13},{32,1,11},{96,1,5}};
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,cases[i][0]);
        if (cases[i][1]) lua_createtable(L,1,0);
        for (int j=0;j<7;j++) {
            switch (j) {
                case 0: lua_pushnil(L); break;
                case 1: lua_pushboolean(L,1); break;
                case 2: lua_pushlightuserdata(L,L); break;
                case 3: lua_pushinteger(L,1); break;
                case 4: lua_pushliteral(L,"test"); break;
                case 5: lua_pushcfunction(L,gc_capture_noop); break;
                default: lua_pushthread(L); break;
            }
            if (cases[i][1]) lua_pushvalue(L,1);
            else lua_createtable(L,1+j*2,0);
            lua_setmetatable(L,-2);
            lua_pop(L,1);
        }
        lua_settop(L,0);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][2]);
        lua_close(L);
    }
}

static int prototype_total(lua_State *L) {
    lua_gc(L,LUA_GCCOLLECT);
    return lua_gc(L,LUA_GCCOUNT)*1024+lua_gc(L,LUA_GCCOUNTB);
}

static void loaded_prototype_bytes(void) {
    /* Distinct loads share the short source name, never the prototype.
     * A fixed chunk borrows its code, lines and absolute line records. */
    static const int delta[][2]={{261,234},{261,234},{251,224},{232,232},{224,224}};
    for (int mode=0;mode<5;mode++) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCSTOP);
        ConstructorChunk data={0};
        assert(!luaL_loadbuffer(L,"",0,"=a"));
        assert(!lua_dump(L,save_constructor,&data,mode>2));
        lua_pop(L,1);
        int prior=prototype_total(L);
        for (int j=0;j<2;j++) {
            if (!mode) assert(!luaL_loadbuffer(L,"",0,"=a"));
            else assert(!luaL_loadbufferx(L,data.bytes,data.used,"=a",mode%2?"b":"B"));
            int current=prototype_total(L);
            assert(current-prior==delta[mode][j]);
            prior=current;
        }
        lua_close(L);
    }
}

static void discarded_collector_steps(void) {
    /* With no newer live table the dead prefix is paid during atomic.
     * A live anchor leaves those tables for ordinary 20-object batches. */
    static const int cases[][2]={{9,15},{18,16},{38,17}};
    for (int anchor=0;anchor<=1;anchor++) {
        for (size_t i=0;i<sizeof cases/sizeof *cases;i++) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCINC);
            lua_gc(L,LUA_GCSTOP);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
            lua_gc(L,LUA_GCCOLLECT);
            for (int pass=0;pass<2;pass++) {
                for (int j=0;j<cases[i][0];j++) {
                    lua_newtable(L);
                    if (pass) {
                        lua_pushinteger(L,3);
                        lua_rawseti(L,-2,1);
                    }
                    lua_pop(L,1);
                }
                if (anchor) lua_newtable(L);
                assert(forced_cycle(L)==(anchor ? cases[i][1] : 14));
                lua_settop(L,0);
                lua_gc(L,LUA_GCCOLLECT);
            }
            lua_close(L);
        }
    }
}

static int step_callbacks;
static int step_callback(lua_State *L) {
    (void)L;
    ++step_callbacks;
    return 0;
}

static void finalizer_collector_steps(void) {
    /* The live and pending finalizer lists each have their own sweep
     * boundary. With one unit per request, run at most one callback. */
    static const int sizes[]={1,18,20,21,41};
    for (int dead=0;dead<=1;dead++) {
        for (size_t i=0;i<sizeof sizes/sizeof *sizes;i++) {
            int count=sizes[i];
            lua_State *L=luaL_newstate();
            assert(L && lua_checkstack(L,64));
            lua_gc(L,LUA_GCINC);
            lua_gc(L,LUA_GCSTOP);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
            lua_newtable(L);
            lua_pushcfunction(L,step_callback);
            lua_setfield(L,1,"__gc");
            for (int j=0;j<count;j++) {
                lua_newtable(L);
                lua_pushvalue(L,1);
                lua_setmetatable(L,-2);
            }
            lua_gc(L,LUA_GCCOLLECT);
            if (dead) lua_settop(L,1);
            step_callbacks=0;
            int steps=0;
            for (;;) {
                int previous=step_callbacks;
                int done=lua_gc(L,LUA_GCSTEP,(size_t)0);
                assert(step_callbacks-previous<=1 && ++steps<=64);
                if (done) break;
            }
            assert(steps==15+count+(count-1)/20);
            assert(step_callbacks==dead*count);
            lua_close(L);
        }
    }
}

static int sweep_noop(lua_State *L) { (void)L; return 0; }

static void library_sweep_steps(void) {
    /* Match the two command keys explicitly. The callback itself
     * is a light function, with no separately swept object. */
    lua_State *L=luaL_newstate();
    assert(L && lua_checkstack(L,64));
    luaL_openlibs(L);
    lua_getglobal(L,"io");
    lua_pushcfunction(L,sweep_noop);
    lua_setfield(L,-2,"popen");
    lua_pop(L,1);
    lua_getglobal(L,"os");
    lua_pushcfunction(L,sweep_noop);
    lua_setfield(L,-2,"execute");
    lua_pop(L,1);
    lua_gc(L,LUA_GCINC);
    lua_gc(L,LUA_GCSTOP);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
    for (int i=0;i<=20;i++) {
        if (i) lua_newuserdatauv(L,0,0);
        lua_gc(L,LUA_GCCOLLECT);
        int steps=1;
        while (!lua_gc(L,LUA_GCSTEP,(size_t)0)) { assert(steps<100); steps++; }
        assert(steps==46+(i==20));
    }
    lua_close(L);
}

static void numeric_sweep_steps(void) {
    /* A fresh numeric conversion interrupts the dead table run. An
     * interned conversion does not. Both operands of a concatenation
     * survive in allgc until the first sweep, including only one copy
     * of a repeated numeric string. */
    for (int kind=0;kind<4;kind++) {
        for (int count=15;count<=18;count++) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCINC);
            lua_gc(L,LUA_GCSTOP);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
            if (kind==1) lua_pushliteral(L,"237128");
            lua_gc(L,LUA_GCCOLLECT);
            for (int j=0;j<count;j++) { lua_newtable(L); lua_pop(L,1); }
            lua_pushinteger(L,237128);
            if (kind<2) {
                assert(!strcmp(lua_tostring(L,-1),"237128"));
            } else {
                lua_pushinteger(L,kind==2?381957:237128);
                lua_concat(L,2);
                assert(lua_rawlen(L,-1)==12);
            }
            int steps=1;
            while (!lua_gc(L,LUA_GCSTEP,(size_t)0)) { assert(steps<64); steps++; }
            const int boundary[]={18,INT_MAX,16,17};
            assert(steps==14+(count>=boundary[kind]));
            lua_close(L);
        }
    }
}

static void sweep_head_steps(void) {
    /* A live allocation above the dead run keeps it in sweep. A light
     * C function has no allocation, so entersweep skips the run. */
    for (int kind=0;kind<6;kind++) {
        for (int count=17;count<=38;count+=count==17?1:20) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCINC);
            lua_gc(L,LUA_GCSTOP);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
            lua_gc(L,LUA_GCCOLLECT);
            for (int i=0;i<count;i++) { lua_newtable(L); lua_pop(L,1); }
            switch (kind) {
            case 0: lua_pushliteral(L,"new seed abc"); break;
            case 1: lua_newthread(L); break;
            case 2: lua_pushnumber(L,5); lua_pushcclosure(L,sweep_noop,1); break;
            case 3: lua_newuserdatauv(L,1,0); break;
            case 4: lua_pushstring(L,"another seed"); break;
            case 5: lua_pushcfunction(L,sweep_noop); break;
            }
            int steps=1;
            while (!lua_gc(L,LUA_GCSTEP,(size_t)0)) { assert(steps<64); steps++; }
            assert(steps==14+(kind==1||kind==2)+(kind==5?0:(count+2)/20));
            lua_close(L);
        }
    }
}

static void loaded_collector_steps(void) {
    /* Constant caches and the scanner anchor are swept once per
     * successful text load, but do not survive a full collection. */
    static const char *const code[]={
        "return 1",
        "return function() return 1 end",
        "local a={} return function() return function() return a end end"
    };
    /* Source, repetitions, requests before/after a full collection. */
    static const int cases[][4]={
        {0,1,16,16},{0,4,23,22},{1,3,24,23},{2,2,23,22}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        for (int full=0;full<2;full++) {
            lua_State *L=luaL_newstate();
            assert(L);
            lua_gc(L,LUA_GCINC);
            lua_gc(L,LUA_GCSTOP);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
            lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
            lua_gc(L,LUA_GCCOLLECT);
            const char *chunk=code[cases[i][0]];
            for (int j=0;j<cases[i][1];j++)
                assert(!luaL_loadbuffer(L,chunk,strlen(chunk),"=input"));
            if (full) lua_gc(L,LUA_GCCOLLECT);
            assert(forced_cycle(L)==cases[i][2+full]);
            assert(lua_gettop(L)==cases[i][1]);
            lua_close(L);
        }
    }
}

static void small_collector_steps(void) {
    /* Lua 5.5.1 LP64. Each row covers the pause, re-entry from the
     * previous pause, and one additional gray array on the stack. */
    static const int cases[][3]={
        {1,1,1},{8,12,13},{16,11,12},{40,10,11},{56,9,10},
        {96,5,6},{192,4,5},{400,3,4},{800,2,2}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,cases[i][0]);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][1]);
        assert(forced_cycle(L)==cases[i][1]);
        lua_createtable(L,100,0);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==cases[i][2]);
        assert(lua_istable(L,-1) && !lua_gc(L,LUA_GCISRUNNING));
        lua_close(L);
    }
}

static void lua_collector_step(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    lua_gc(L,LUA_GCINC);
    lua_gc(L,LUA_GCSTOP);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
    lua_gc(L,LUA_GCCOLLECT);
    /* At one unit per request a premature pause leaves the value live. */
    assert(!luaL_dostring(L,
        "local w=setmetatable({}, {__mode='v'}) "
        "local function put() w[1]={} end put() "
        "for i=1,4096 do if collectgarbage('step',0) then "
        "assert(w[1]==nil) return end end error('no GC pause')"));
    assert(!lua_gc(L,LUA_GCISRUNNING));
    lua_close(L);
}

static int stack_gc_step(lua_State *L) {
    lua_pushboolean(L,lua_gc(L,LUA_GCSTEP,(size_t)0));
    return 1;
}

static int nested_gc_step(lua_State *L) {
    lua_pushinteger(L,7);
    lua_pushinteger(L,9);
    lua_pushcfunction(L,stack_gc_step);
    lua_call(L,0,1);
    return 1;
}

static void active_collector_steps(void) {
    /* The function retained below lua_pcall and the copied vararg
     * function each cost one slot. A new direct call overlaps only its
     * own function position. Keep both sides of the propagation cutoff. */
    static const char *const scripts[]={
        "local n=0 repeat n=n+1 until step() or n>100 return n",
        "return function() local n=0 repeat n=n+1 until step() or n>100 return n end",
        "return function(a,b,...) local n=0 repeat n=n+1 until step() or n>100 return n end"
    };
    static const int cases[][6]={
        /* script, parked count (negative for tables), args, nested, size, calls */
        {0,0,0,0,192,6},{0,0,0,0,200,5},{0,0,4,0,200,6},
        {0,3,0,0,200,6},{0,0,0,1,200,6},{1,0,4,0,200,5},
        {1,3,4,0,200,6},{2,0,0,0,88,12},{2,0,4,0,96,10},
        {0,-3,0,0,8,19},{0,-3,0,0,88,13},{0,-6,0,0,88,15}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        const int *c=cases[i];
        const char *s=scripts[c[0]];
        lua_State *L=luaL_newstate();
        assert(L);
        lua_pushcfunction(L,c[3]?nested_gc_step:stack_gc_step);
        lua_setglobal(L,"step");
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,c[4]);
        int parked=c[1]<0?-c[1]:c[1];
        for (int j=0;j<parked;++j) {
            if (c[1]<0) lua_createtable(L,j*3,0);
            else lua_pushinteger(L,42);
        }
        assert(!luaL_loadbuffer(L,s,strlen(s),"=slot"));
        if (c[0]) lua_call(L,0,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_pushvalue(L,-1);
        for (int j=0;j<c[2];++j) lua_pushinteger(L,77);
        assert(!lua_pcall(L,c[2],1,0));
        assert(lua_tointeger(L,-1)==c[5]);
        assert(lua_gettop(L)==parked+2 && lua_isfunction(L,-2));
        lua_close(L);
    }
}

static int resumed_gc_step(lua_State *L) {
    lua_pushinteger(L,forced_cycle(L));
    return 1;
}

static void resumed_collector_steps(void) {
    /* The child has a distinct gray row. The retained function prefix
     * contributes to its width, with one edge per retained table. */
    static const int cases[][5]={
        /* child, retained, tables, step size, calls */
        {0,0,0,8,14},{0,6,0,72,11},{0,3,1,8,17},{0,6,1,72,16},
        {1,0,0,8,15},{1,3,0,72,11},{1,3,1,8,18},{1,3,1,72,13},
        {1,6,1,8,21},{1,6,1,72,16}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        const int *c=cases[i];
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
        lua_State *T=c[0]?lua_newthread(L):L;
        for (int j=0;j<c[1];++j) {
            if (c[2]) lua_createtable(T,j*3,0);
            else lua_pushinteger(T,42);
        }
        lua_pushcfunction(T,resumed_gc_step);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,c[3]);
        lua_gc(L,LUA_GCCOLLECT);
        int n=0;
        assert(lua_resume(T,c[0]?L:NULL,0,&n)==LUA_OK);
        assert(n==c[1]+1 && lua_tointeger(T,-1)==c[4]);
        lua_close(L);
    }
}

static int park_gc_callback(lua_State *L) {
    if (lua_gettop(L)==0) return lua_yield(L,0);
    lua_pushinteger(L,1);
    lua_pushinteger(L,2);
    return lua_yield(L,2);
}

static void suspended_collector_steps(void) {
    /* At yield, the visible row can be empty while both the callback
     * and its pre-resume data remain in the suspended thread. */
    static const int cases[][5]={
        /* retained, tables, args, step size, calls */
        {0,0,0,144,10},{0,0,2,168,6},{3,0,0,72,11},{3,1,0,8,18},
        {3,1,2,72,13},{6,1,0,8,21},{6,1,2,168,8}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        const int *c=cases[i];
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
        lua_State *T=lua_newthread(L);
        for (int j=0;j<c[0];++j) {
            if (c[1]) lua_createtable(T,j*3,0);
            else lua_pushinteger(T,42);
        }
        lua_pushcfunction(T,park_gc_callback);
        for (int j=0;j<c[2];++j) lua_pushinteger(T,33);
        int n=0;
        assert(lua_resume(T,L,c[2],&n)==LUA_YIELD && n==c[2]);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,c[3]);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==c[4]);
        assert(lua_status(T)==LUA_YIELD && lua_gettop(T)==2*c[2]);
        lua_close(L);
    }
}

static void suspended_lua_collector_steps(void) {
    /* One-unit steps separate discovery of the suspended Lua closure
     * and its prototype from each table held below the yielding call. */
    static const char *const scripts[]={
        "return pause(...)",
        "local x=pause(...) return x+1",
        "local a,b,c={},{},{} local x=pause(...) return x,a,b,c"
    };
    static const int cases[][4]={
        /* script, retained tables, args, calls */
        {0,0,0,17},{1,0,2,17},{1,3,0,20},{2,0,0,20},{2,3,2,23}
    };
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        const int *c=cases[i];
        const char *s=scripts[c[0]];
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
        lua_State *T=lua_newthread(L);
        for (int j=0;j<c[1];++j) lua_createtable(T,j*3,0);
        lua_pushcfunction(L,park_gc_callback);
        lua_setglobal(L,"pause");
        assert(!luaL_loadbuffer(T,s,strlen(s),"=test"));
        for (int j=0;j<c[2];++j) lua_pushinteger(T,33);
        int n=0;
        assert(lua_resume(T,L,c[2],&n)==LUA_YIELD && n==c[2]);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==c[3]);
        assert(lua_status(T)==LUA_YIELD && lua_gettop(T)==2*c[2]);
        lua_close(L);
    }
}

static int parked_gc_return(lua_State *L, int status, lua_KContext ctx) {
    (void)L;
    (void)status;
    (void)ctx;
    return 0;
}

static int park_gc_parent(lua_State *L) {
    int protected_call=lua_gettop(L)==6;
    lua_pushcfunction(L,park_gc_callback);
    if (protected_call) {
        int status=lua_pcallk(L,0,0,0,0,parked_gc_return);
        return parked_gc_return(L,status,0);
    }
    lua_callk(L,0,0,0,parked_gc_return);
    return 0;
}

static void suspended_c_collector_steps(void) {
    /* The innermost callback exposes no slots. All table arguments
     * are still held by its parent across lua_callk or lua_pcallk. */
    for (int count=3;count<=6;count+=3) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
        lua_State *T=lua_newthread(L);
        lua_pushcfunction(T,park_gc_parent);
        for (int j=0;j<count;++j) lua_createtable(T,j*3,0);
        int n=0;
        assert(lua_resume(T,L,count,&n)==LUA_YIELD && !n);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==15+count);
        assert(lua_status(T)==LUA_YIELD && !lua_gettop(T));
        assert(lua_resume(T,L,0,&n)==LUA_OK && !n);
        lua_close(L);
    }
}

static int layer_depth, layer_count, layer_alias, layer_protected;

static int return_gc_layer(lua_State *L, int status, lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==layer_depth);
    --layer_depth;
    int n=lua_gettop(L);
    assert(n==3 || n==6);
    for (int i=1;i<=n;++i) assert(lua_istable(L,i));
    return 0;
}

static int park_gc_layer(lua_State *L) {
    if (layer_depth==layer_count) return lua_yield(L,0);
    ++layer_depth;
    int n=layer_depth==layer_count ? 0 : lua_gettop(L);
    lua_pushcfunction(L,park_gc_layer);
    for (int i=1;i<=n;++i) {
        if (layer_alias) lua_pushvalue(L,i);
        else lua_createtable(L,(i-1)*3,0);
    }
    if (layer_protected) lua_pcallk(L,n,0,0,layer_depth,return_gc_layer);
    else lua_callk(L,n,0,layer_depth,return_gc_layer);
    abort(); /* Every chain must suspend. */
}

static void suspended_parent_steps(void) {
    /* Lua 5.5.1 steps for one, two or three distinct sets of 3/6 tables.
     * Forwarding the same set walks all parents but marks each table once. */
    static const int charges[][2]={{18,21},{21,27},{24,34}};
    for (layer_count=2;layer_count<=3;++layer_count)
    for (layer_alias=0;layer_alias<=1;++layer_alias)
    for (layer_protected=0;layer_protected<=1;++layer_protected)
    for (int count=3;count<=6;count+=3) {
        lua_State *L=luaL_newstate();
        assert(L);
        lua_gc(L,LUA_GCINC);
        lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
        lua_State *T=lua_newthread(L);
        lua_pushcfunction(T,park_gc_layer);
        for (int j=0;j<count;++j) lua_createtable(T,j*3,0);
        int n=0;
        layer_depth=0;
        assert(lua_resume(T,L,count,&n)==LUA_YIELD && !n);
        lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
        lua_gc(L,LUA_GCCOLLECT);
        assert(forced_cycle(L)==charges[layer_alias ? 0 : layer_count-1][count==6]);
        assert(lua_status(T)==LUA_YIELD && !lua_gettop(T));
        assert(lua_resume(T,L,0,&n)==LUA_OK && !n && !layer_depth);
        lua_close(L);
    }
}

static void standard_yield_slots(void) {
    /* coroutine.yield leaves its results in editable C temporaries
     * above the suspended Lua caller without creating a continuation. */
    lua_State *L=luaL_newstate();
    assert(L);
    lua_gc(L,LUA_GCINC);
    lua_gc(L,LUA_GCSTOP);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,100);
    lua_State *T=lua_newthread(L);
    luaL_requiref(L,LUA_COLIBNAME,luaopen_coroutine,1);
    lua_pop(L,1);
    const char *s="local x=coroutine.yield(...) return x+1";
    assert(!luaL_loadbuffer(T,s,strlen(s),"=test"));
    lua_pushinteger(T,33);
    lua_pushinteger(T,33);
    int n=0;
    assert(lua_resume(T,L,2,&n)==LUA_YIELD && n==2);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,8);
    lua_gc(L,LUA_GCCOLLECT);
    assert(forced_cycle(L)==19);
    lua_Debug ar;
    assert(lua_getstack(T,0,&ar));
    const char *name=lua_getlocal(T,&ar,1);
    assert(name && !strcmp(name,"(C temporary)") && lua_tointeger(T,-1)==33);
    lua_pop(T,1);
    lua_pushinteger(T,77);
    name=lua_setlocal(T,&ar,2);
    assert(name && !strcmp(name,"(C temporary)") && lua_gettop(T)==2);
    assert(lua_tointeger(T,2)==77);
    lua_settop(T,0);
    lua_pushinteger(T,9);
    assert(lua_resume(T,L,1,&n)==LUA_OK && n==1 && lua_tointeger(T,-1)==10);
    lua_close(L);
}

static void collector_steps(void) {
    suspended_parent_steps();
    standard_yield_slots();
    suspended_c_collector_steps();
    suspended_lua_collector_steps();
    suspended_collector_steps();
    resumed_collector_steps();
    active_collector_steps();
    lua_collector_step();
    small_collector_steps();
    nested_collector_steps();
    global_collector_steps();
    string_collector_steps();
    userdata_collector_steps();
    capture_collector_steps();
    child_collector_steps();
    loaded_collector_steps();
    sweep_head_steps();
    numeric_sweep_steps();
    library_sweep_steps();
    finalizer_collector_steps();
    discarded_collector_steps();
    loaded_prototype_bytes();
    primitive_collector_steps();
    lua_State *L=luaL_newstate();
    assert(L);
    assert(lua_gc(L,LUA_GCINC)==LUA_GCINC);
    for (int stopped=0;stopped<=1;stopped++) {
        if (stopped) lua_gc(L,LUA_GCSTOP);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!lua_gc(L,LUA_GCSTEP,(size_t)1));
        int size=lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPSIZE,-1);
        assert(size==9600);
        assert(!lua_gc(L,LUA_GCSTEP,(size_t)size-1));
        assert(lua_gc(L,LUA_GCSTEP,(size_t)1));
        assert(!lua_gc(L,LUA_GCSTEP,(size_t)-1));
        assert(lua_gc(L,LUA_GCSTEP,(size_t)0));
        assert(lua_gc(L,LUA_GCISRUNNING)==!stopped);
    }
    assert(lua_gc(L,LUA_GCGEN)==LUA_GCINC);
    assert(!lua_gc(L,LUA_GCSTEP,(size_t)0));
    assert(lua_gc(L,LUA_GCINC)==LUA_GCGEN);
    lua_gc(L,LUA_GCPARAM,LUA_GCPSTEPMUL,0);
    assert(lua_gc(L,LUA_GCSTEP,(size_t)0));
    lua_close(L);
}

static void aux_controls(lua_State *L) {
    collector_steps();
    lua_setwarnf(L, nested_warning, L);
    assert(!luaL_dostring(L, "warn('outer', 17); assert(warning_result == 42); "
        "warning_result=nil; local ok,err=pcall(warn,'raise'); "
        "assert(not ok and err=='warning error')"));
    assert(!lua_gettop(L));
    int warnings = 0;
    lua_setwarnf(L, aux_warning, &warnings);
    lua_warning(L, "one", 1);
    lua_warning(L, "two", 0);
    assert(!luaL_dostring(L, "warn('A', '', 3); warn('@off'); assert(not pcall(warn, 'x', {}))"));
    assert(!luaL_dostring(L,
        "local o=setmetatable({}, {__gc=function() error('oops',0) end}); "
        "o=nil; collectgarbage()"));
    lua_setwarnf(L, NULL, NULL);
    lua_warning(L, "ignored", 0);
    assert(!luaL_dostring(L, "warn('ignored')"));
    assert(warnings == 11);

    int previous = lua_gc(L, LUA_GCINC);
    assert(previous == LUA_GCINC || previous == LUA_GCGEN);
    assert(lua_gc(L, LUA_GCGEN) == LUA_GCINC);
    assert(lua_gc(L, previous) == LUA_GCGEN);
    for (int i = 0; i < LUA_GCPN; ++i) {
        int old = lua_gc(L, LUA_GCPARAM, i, -1);
        assert(old >= 0);
        assert(lua_gc(L, LUA_GCPARAM, i, 70) == old);
        assert(lua_gc(L, LUA_GCPARAM, i, -1) == 68);
        assert(lua_gc(L, LUA_GCPARAM, i, old) == 68);
    }
    assert(!lua_gettop(L));
}

static int aux_check(lua_State *L) {
    static const char *const options[] = {"valid", NULL};
    switch (lua_tointeger(L, 1)) {
    case 1: luaL_checkinteger(L, 2); break;
    case 2: luaL_checknumber(L, 2); break;
    case 3: luaL_checkstring(L, 2); break;
    case 4: luaL_checktype(L, 2, LUA_TTABLE); break;
    case 5: luaL_checkany(L, 2); break;
    case 6: luaL_checkoption(L, 2, NULL, options); break;
    case 7: luaL_checkudata(L, 2, "widget"); break;
    case 8: luaL_optinteger(L, 2, 42); break;
    case 9: luaL_optnumber(L, 2, 0.5); break;
    case 10: luaL_optstring(L, 2, "ok"); break;
    case 11: luaL_checkstack(L, 2000000, "%s"); break;
    case 12: luaL_checkversion_(L, 504, LUAL_NUMSIZES); break;
    case 13: luaL_checkversion_(L, 505, 0); break;
    case 14: lua_pushinteger(L, luaL_len(L, 2)); return 1;
    case 15: luaL_tolstring(L, 2, NULL); return 1;
    }
    return 0;
}

static void aux_check_errors(lua_State *L) {
    static const struct { const char *args, *reason; } cases[] = {
        {"1, 1.25", "number has no integer representation"},
        {"1, '2.3'", "number has no integer representation"},
        {"1, false", "number expected, got boolean"},
        {"2", "number expected, got no value"},
        {"2, 'nan'", "number expected, got string"},
        {"3, nil", "string expected, got nil"},
        {"4, false", "table expected, got boolean"},
        {"5", "value expected"},
        {"6, '%n'", "invalid option '%n'"},
        {"7, setmetatable({}, {__name='named'})", "widget expected, got named"},
        {"8, '1.5'", "number has no integer representation"},
        {"9, true", "number expected, got boolean"},
        {"10, {}", "string expected, got table"},
    };
    lua_register(L, "aux_check", aux_check);
    for (size_t i = 0; i < sizeof(cases)/sizeof(*cases); ++i) {
        char code[128], expected[128];
        snprintf(code, sizeof(code), "aux_check(%s)", cases[i].args);
        snprintf(expected, sizeof(expected), "aux:1: bad argument #2 to 'aux_check' (%s)", cases[i].reason);
        assert(luaL_loadbuffer(L, code, strlen(code), "=aux") == LUA_OK);
        assert(lua_pcall(L, 0, 0, 0) == LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L, -1), expected));
        lua_pop(L, 1);
    }
    const char *messages[] = {
        "aux:1: stack overflow (%s)",
        "aux:1: version mismatch: app. needs 504.0, Lua core provides 505.0",
        "aux:1: core and library have incompatible numeric types"
    };
    for (int i = 0; i < 3; ++i) {
        char code[32];
        snprintf(code, sizeof(code), "aux_check(%d)", 11+i);
        assert(luaL_loadbuffer(L, code, strlen(code), "=aux") == LUA_OK);
        assert(lua_pcall(L, 0, 0, 0) == LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L, -1), messages[i]));
        lua_pop(L, 1);
    }
    assert(!luaL_dostring(L, "aux_check(5,nil); aux_check(8); aux_check(9,nil); aux_check(10)"));
    const char *metamethods[] = {
        "aux_check(14, setmetatable({}, {__len=function() return 1.5 end}))",
        "aux_check(15, setmetatable({}, {__tostring=function() return {} end}))"
    };
    const char *errors[] = {
        "aux:1: object length is not an integer",
        "aux:1: '__tostring' must return a string"
    };
    for (int i = 0; i < 2; ++i) {
        const char *src = metamethods[i];
        assert(luaL_loadbuffer(L, src, strlen(src), "=aux") == LUA_OK);
        assert(lua_pcall(L, 0, 0, 0) == LUA_ERRRUN);
        assert(!strcmp(lua_tostring(L, -1), errors[i]));
        lua_pop(L, 1);
    }
    assert(!luaL_dostring(L,
        "local t=setmetatable({}, {__len=function() return '42' end, "
        "__tostring=function() return 42 end}); "
        "assert(aux_check(14,t)==42 and aux_check(15,t)=='42')"));
    lua_pushnil(L); lua_setglobal(L, "aux_check");
    assert(lua_getfield(L, LUA_REGISTRYINDEX, LUA_LOADED_TABLE) == LUA_TTABLE);
    lua_newtable(L);
    lua_pushcfunction(L, aux_check); lua_setfield(L, -2, "check");
    lua_setfield(L, -2, "auxmod");
    lua_pop(L, 1);
    assert(!luaL_dostring(L,
        "local ok,msg=pcall(package.loaded.auxmod.check, 5); "
        "assert(not ok and msg==[[bad argument #2 to 'auxmod.check' (value expected)]]) "
        "local fn=package.loaded.auxmod.check; package.loaded.auxmod=nil; "
        "package.loaded['_G.direct']=fn; ok,msg=pcall(fn, 5); "
        "assert(not ok and msg==[[bad argument #2 to 'direct' (value expected)]]) "
        "package.loaded['_G.direct']=nil; package.loaded['prefix\\0tail']={check=fn}; "
        "ok,msg=pcall(fn, 5); "
        "assert(not ok and msg==[[bad argument #2 to 'prefix' (value expected)]]) "
        "package.loaded['prefix\\0tail']=nil"));
}

typedef struct {
    const char *bytes;
    size_t size, split;
    int calls;
} ModeReader;

static const char *mode_part(lua_State *L, void *ud, size_t *len) {
    ModeReader *r=ud;
    assert(!lua_isyieldable(L));
    ++r->calls;
    if (r->calls==1) {
        *len=r->split;
        return r->bytes;
    }
    if (r->calls==2 && r->split<r->size) {
        *len=r->size-r->split;
        return r->bytes+r->split;
    }
    luaL_error(L,"unexpected reader call");
    return NULL;
}

static void fixed_dump_flags(lua_State *L) {
    static ConstructorChunk original;
    ConstructorChunk fixed={0}, ordinary={0};
    if (!original.used) {
        assert(!luaL_loadstring(L,"return function(a) return a*3 end"));
        assert(!lua_dump(L,save_constructor,&original,0));
        lua_pop(L,1);
    }
    assert(!luaL_loadbufferx(L,original.bytes,original.used,"=fixed","B"));
    assert(!lua_dump(L,save_constructor,&fixed,0));
    assert(original.used==fixed.used);
    int flags=0;
    for (size_t i=0;i<fixed.used;i++) {
        if (original.bytes[i]==fixed.bytes[i]) continue;
        assert((original.bytes[i]^fixed.bytes[i])==4);
        ++flags;
    }
    assert(flags==2);
    lua_getglobal(L,"string");
    lua_getfield(L,-1,"dump");
    lua_pushvalue(L,-3);
    lua_call(L,1,1);
    size_t n;
    const char *guest=lua_tolstring(L,-1,&n);
    assert(guest && n==fixed.used && !memcmp(guest,fixed.bytes,n));
    lua_pop(L,3);
    assert(!luaL_loadbufferx(L,fixed.bytes,fixed.used,"=ordinary","b"));
    assert(!lua_dump(L,save_constructor,&ordinary,0));
    assert(original.used==ordinary.used && !memcmp(original.bytes,ordinary.bytes,ordinary.used));
    lua_pop(L,1);
}

static void load_modes(lua_State *L) {
    fixed_dump_flags(L);
    /* A fixed buffer stays live for the lifetime of its functions. */
    static ConstructorChunk chunk;
    static const char payload[]="abcdefghijklmnopqrstuvwxyz0123456789ABCDEF";
    if (!chunk.used) {
        assert(!luaL_loadstring(L,"return 'abcdefghijklmnopqrstuvwxyz0123456789ABCDEF'"));
        assert(!lua_dump(L,save_constructor,&chunk,0));
        lua_pop(L,1);
    }
    size_t at=0;
    while (at+sizeof(payload)<=chunk.used && memcmp(chunk.bytes+at,payload,sizeof(payload))) ++at;
    assert(at+sizeof(payload)<=chunk.used);
    assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=fixed","B"));
    lua_call(L,0,1);
    assert(lua_tostring(L,-1)==chunk.bytes+at);
    assert(!strcmp(lua_tostring(L,-1),payload));
    lua_pop(L,1);
    ModeReader r={chunk.bytes,chunk.used,1,0};
    assert(!lua_load(L,mode_part,&r,"=split","tB") && r.calls==2);
    lua_call(L,0,1);
    assert(lua_tostring(L,-1)==chunk.bytes+at);
    assert(!strcmp(lua_tostring(L,-1),payload));
    lua_pop(L,1);
    r.calls=0;
    assert(lua_load(L,mode_part,&r,"=binary","t")==LUA_ERRSYNTAX && r.calls==1);
    assert(!strcmp(lua_tostring(L,-1),"attempt to load a binary chunk (mode is 't')"));
    lua_pop(L,1);
    /* The header may cross a reader boundary. An addressable long
     * string in fixed mode must fit in one reader block. */
    r.calls=0;
    r.split=at+4;
    assert(lua_load(L,mode_part,&r,"=split","B")==LUA_ERRSYNTAX && r.calls==1);
    assert(!strcmp(lua_tostring(L,-1),"split: bad binary format (truncated fixed buffer)"));
    lua_pop(L,1);
    /* Ordinary binary loads can split a literal. Neither mode needs an
     * EOF callback after a complete prototype. */
    r.calls=0;
    assert(!lua_load(L,mode_part,&r,"=split","b") && r.calls==2);
    lua_call(L,0,1);
    assert(!strcmp(lua_tostring(L,-1),payload));
    lua_pop(L,1);
    r.calls=0;
    r.split=chunk.used;
    assert(!lua_load(L,mode_part,&r,"=binary",NULL) && r.calls==1);
    lua_pop(L,1);
    r=(ModeReader){"\x1b???",4,2,0};
    assert(lua_load(L,mode_part,&r,"@reader","b")==LUA_ERRSYNTAX && r.calls==2);
    assert(!strcmp(lua_tostring(L,-1),"reader: bad binary format (not a binary chunk)"));
    lua_pop(L,1);
    assert(luaL_loadbufferx(L,LUA_SIGNATURE,4,NULL,NULL)==LUA_ERRSYNTAX);
    assert(!strcmp(lua_tostring(L,-1),"?: bad binary format (truncated chunk)"));
    lua_pop(L,1);
    r=(ModeReader){"return 7",8,1,0};
    assert(lua_load(L,mode_part,&r,"=text","B")==LUA_ERRSYNTAX && r.calls==1);
    assert(!strcmp(lua_tostring(L,-1),"attempt to load a text chunk (mode is 'B')"));
    lua_pop(L,1);
    assert(!luaL_dostring(L,
        "local n=0; local function reader() n=n+1; assert(n==1); return 'return 7' end; "
        "assert(not pcall(load,reader,'=test','B') and n==0); "
        "local f,err=load(reader,'=test','b'); assert(not f and n==1); "
        "assert(load('return 7','=test','t\\0B')()==7)"));
}

typedef struct {
    const char *source;
    size_t length;
    int part;
} DepthReader;

static const char *depth_part(lua_State *L, void *ud, size_t *length) {
    DepthReader *input = ud;
    assert(!lua_isyieldable(L));
    size_t split = input->length / 2;
    switch (input->part++) {
    case 0: *length = split; return input->source;
    case 1: *length = input->length - split; return input->source + split;
    default: *length = 0; return NULL;
    }
}

static int aux_parser_depth(lua_State *L) {
    static const struct {
        const char *start, *step, *end;
        int boundary;
    } rows[] = {
        {"return ", "x..", "x", 199},
        {"return f(", "x..", "x)", 198},
        {"return function() return ", "x..", "x end", 197},
        {"do return ", "x..", "x end", 198},
        {"return ", "x..", "x+1", 198},
        {"", "x,", "x=1", 199},
        {"global ", "x,", "x=1", 198},
        {"return {", "x..", "x}", 198},
    };
    int base = lua_gettop(L);
    /* A callback entered from lua_pcall already occupies one C frame. */
    int extra = lua_toboolean(L, 1);
    for (size_t i = 0; i < sizeof(rows)/sizeof(rows[0]); ++i) {
        for (int overflow = 0; overflow <= 1; ++overflow) {
            char source[700];
            int count = rows[i].boundary - extra - 1 + overflow;
            strcpy(source, rows[i].start);
            for (int j = 1; j < count; ++j) strcat(source, rows[i].step);
            strcat(source, rows[i].end);
            DepthReader input = {source, strlen(source), 0};
            int status;
            switch (i % 3) {
            case 0: status = luaL_loadbufferx(L, source, input.length, "=depth", "t"); break;
            case 1: status = lua_load(L, depth_part, &input, "=depth", "t"); break;
            default: status = luaL_loadstring(L, source); break;
            }
            assert(lua_gettop(L) == base + 1);
            if (overflow) {
                assert(status == LUA_ERRRUN);
                assert(!strcmp(lua_tostring(L, -1), "C stack overflow"));
            } else {
                assert(status == LUA_OK && lua_isfunction(L, -1));
            }
            lua_pop(L, 1);
        }
    }
    assert(luaL_loadstring(L, "x =") == LUA_ERRSYNTAX);
    lua_pop(L, 1);
    return 0;
}

static void aux_load_depth(lua_State *L) {
    assert(!lua_gettop(L));
    aux_parser_depth(L);
    lua_pushcfunction(L, aux_parser_depth);
    lua_pushboolean(L, 1);
    assert(lua_pcall(L, 1, 0, 0) == LUA_OK);
    assert(!lua_gettop(L));
    /* luaL_dostring enters one native frame. Each protected guest
     * call adds another. Overflow goes through the current handler. */
    assert(!luaL_dostring(L,
        "local s='return '..('x..'):rep(196)..'x'; "
        "assert(load(s)); local f,e=load(s..'..x'); "
        "assert(not f and e=='C stack overflow'); "
        "local ok; ok,f,e=pcall(load,s); "
        "assert(ok and not f and e=='C stack overflow'); "
        "local n=0; ok,f,e=xpcall(load,function(m) n=n+1; return 'handled '..m end,s); "
        "assert(ok and not f and e=='handled C stack overflow' and n==1); "
        "assert(load(s))"));
    assert(!lua_gettop(L));
}

static int missing_type_argument(lua_State *L) {
    return luaL_typeerror(L,(int)lua_tointeger(L,1),"sample");
}

static void missing_type_names(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    const char *const names[]={"no value","word","number","boolean","table"};
    for (int mode=0; mode<5; ++mode) {
        lua_pushnil(L);
        lua_newtable(L);
        switch (mode) {
        case 0: lua_pushnil(L); break;
        case 1: lua_pushliteral(L,"word\0tail"); break;
        case 2: lua_pushinteger(L,123); break;
        case 3: lua_pushboolean(L,0); break;
        default: lua_newtable(L); break;
        }
        lua_setfield(L,-2,"__name");
        lua_setmetatable(L,-2);
        lua_pop(L,1);
        for (int arg=2; arg<=3; ++arg) {
            lua_pushcfunction(L,missing_type_argument);
            lua_pushinteger(L,arg);
            assert(lua_pcall(L,1,0,0)==LUA_ERRRUN);
            const char *actual=arg==2 || mode==1 ? names[mode] : "no value";
            char expected[96];
            snprintf(expected,sizeof(expected),"bad argument #%d to '?' (sample expected, got %s)",arg,actual);
            assert(!strcmp(lua_tostring(L,-1),expected));
            lua_pop(L,1);
        }
    }
    lua_close(L);
}

static void aux_test(lua_State *L) {
    missing_type_names();
    load_modes(L);
    aux_load_depth(L);
    aux_check_errors(L);
    aux_controls(L);
    assert(!lua_gettop(L));
    char number[LUA_N2SBUFFSZ];
    assert(lua_stringtonumber(L, " -0x2a ") == sizeof(" -0x2a "));
    assert(lua_isinteger(L, -1) && lua_tointeger(L, -1) == -42);
    assert(lua_numbertocstring(L, -1, number) == sizeof("-42"));
    assert(!strcmp(number, "-42") && lua_isinteger(L, -1));
    lua_pop(L, 1);
    assert(lua_stringtonumber(L, "1.25e2") == sizeof("1.25e2"));
    assert(lua_numbertocstring(L, -1, number) == sizeof("125.0"));
    assert(!strcmp(number, "125.0") && lua_type(L, -1) == LUA_TNUMBER);
    lua_pop(L, 1);
    assert(lua_stringtonumber(L, "123bad") == 0 && !lua_gettop(L));
    lua_pushliteral(L, "42");
    assert(lua_numbertocstring(L, -1, number) == 0);
    lua_pop(L, 1);

    const char *result = aux_format(L, "%d/%I/%s/%f/%c/%U/%%/%q", -7,
        (lua_Integer)4294967297LL, (const char *)NULL, 2.5, 'x', 0x1f314UL);
    assert(!strcmp(result, "-7/4294967297/(null)/2.5/x/\xf0\x9f\x8c\x94/%/%q"));
    lua_pop(L, 1);
    result = lua_pushfstring(L, "%c%U%U%s", 0, 0x7ffUL, 0x7fffffffUL, "%s%n");
    assert(lua_rawlen(L, -1) == 13);
    assert(!memcmp(result, "\0\xdf\xbf\xfd\xbf\xbf\xbf\xbf\xbf%s%n", 13));
    lua_pop(L, 1);
    char addr[64];
    snprintf(addr, sizeof(addr), "%p", (void *)L);
    assert(!strcmp(lua_pushfstring(L, "%p", (void *)L), addr));
    lua_pop(L, 1);

    luaL_where(L, 0);
    assert(!strcmp(lua_tostring(L, -1), ""));
    lua_pop(L, 1);
    luaL_traceback(L, L, NULL, 0);
    assert(!strcmp(lua_tostring(L, -1), "stack traceback:"));
    lua_pop(L, 1);

    lua_State *co = lua_newthread(L);
    const char co_src[] = "coroutine.yield(7)";
    assert(luaL_loadbuffer(co, co_src, sizeof(co_src)-1, "=co") == LUA_OK);
    int results = 0;
    assert(lua_resume(co, L, 0, &results) == LUA_YIELD && results == 1);
    luaL_traceback(L, co, "co", 0);
    assert(!strcmp(lua_tostring(L, -1), "co\nstack traceback:\n\t[C]: in field 'yield'"
                                       "\n\tco:1: in main chunk"));
    assert(lua_gettop(co) == 1 && lua_tointeger(co, -1) == 7);
    assert(lua_closethread(co, L) == LUA_OK);
    lua_pop(L, 2);

    aux_frame_levels(L);
    aux_debug_slots(L);
    aux_tail_calls(L);
    aux_tail_hooks(L);
    aux_tail_count(L);
    assert(luaL_loadfile(L, "tests/lua/native-tail-departure.lua") == LUA_OK);
    lua_pushcfunction(L, aux_edited_tail_yield);
    assert(lua_pcall(L, 1, 0, 0) == LUA_OK);
    aux_native_transfers(L);
    aux_vararg_capacity(L);
    aux_binary_transfers(L);
    aux_protected_slots(L);
    aux_vararg_transfers(L);
    lua_register(L, "aux_badtype", aux_badtype);
    lua_register(L, "aux_failure", aux_failure);
    const char type_src[] = "local t = setmetatable({}, {__name='widget'})\naux_badtype(t)";
    assert(luaL_loadbuffer(L, type_src, sizeof(type_src)-1, "=aux") == LUA_OK);
    assert(lua_pcall(L, 0, 0, 0) == LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L, -1),
        "aux:2: bad argument #1 to 'aux_badtype' (integer expected, got widget)"));
    lua_pop(L, 1);
    const char error_src[] = "aux_failure('%n')";
    assert(luaL_loadbuffer(L, error_src, sizeof(error_src)-1, "=aux") == LUA_OK);
    assert(lua_pcall(L, 0, 0, 0) == LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L, -1), "aux:1: error 42 (%n)"));
    lua_pop(L, 1);
    const char method_src[] = "local t = { f=... }; t:f()";
    assert(luaL_loadbuffer(L, method_src, sizeof(method_src)-1, "=aux") == LUA_OK);
    lua_pushcfunction(L, aux_badself);
    assert(lua_pcall(L, 1, 0, 0) == LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L, -1), "aux:1: calling 'f' on bad self (expected widget)"));
    lua_pop(L, 1);
    const char call_src[] = "local t = setmetatable({}, {__call=...}); t()";
    assert(luaL_loadbuffer(L, call_src, sizeof(call_src)-1, "=aux") == LUA_OK);
    lua_pushcfunction(L, aux_badself);
    assert(lua_pcall(L, 1, 0, 0) == LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L, -1), "aux:1: bad extra argument #1 to 't' (expected widget)"));
    lua_pop(L, 1);
    lua_pushnil(L); lua_setglobal(L, "aux_badtype");
    lua_pushnil(L); lua_setglobal(L, "aux_failure");

    assert(luaL_fileresult(L, 1, NULL) == 1 && lua_toboolean(L, -1));
    lua_pop(L, 1);
    errno = ENOENT;
    assert(luaL_fileresult(L, 0, "aux") == 3);
    assert(lua_isnil(L, -3) && lua_tointeger(L, -1) == ENOENT);
    assert(!strncmp(lua_tostring(L, -2), "aux: ", 5));
    lua_pop(L, 3);
    errno = 0;
    assert(luaL_execresult(L, 0) == 3);
    assert(lua_toboolean(L, -3) && !strcmp(lua_tostring(L, -2), "exit"));
    assert(lua_tointeger(L, -1) == 0);
    lua_pop(L, 3);
    errno = EACCES;
    assert(luaL_execresult(L, -1) == 3);
    assert(lua_isnil(L, -3) && lua_tointeger(L, -1) == EACCES);
    lua_pop(L, 3);

    char name[64];
    snprintf(name, sizeof(name), "lunox-aux-%ld.lua", (long)getpid());
    FILE *file = fopen(name, "wx");
    assert(file);
    assert(fputs("\xef\xbb\xbf#!/usr/bin/env lua\nreturn 42", file) >= 0);
    assert(!fclose(file));
    int status = luaL_loadfilex(L, name, "t");
    assert(!remove(name));
    assert(status == LUA_OK && lua_pcall(L, 0, 1, 0) == LUA_OK);
    assert(lua_tointeger(L, -1) == 42);
    lua_pop(L, 1);
    for (int n = 198; n <= 199; ++n) {
        file = fopen(name, "wx");
        assert(file && fputs("#!lua\nreturn ", file) >= 0);
        for (int i = 1; i < n; ++i) assert(fputs("x..", file) >= 0);
        assert(fputs("x", file) >= 0 && !fclose(file));
        status = luaL_loadfilex(L, name, "t");
        assert(!remove(name));
        assert(lua_gettop(L) == 1);
        if (n == 198) assert(status == LUA_OK && lua_isfunction(L, -1));
        else {
            assert(status == LUA_ERRRUN);
            assert(!strcmp(lua_tostring(L, -1), "C stack overflow"));
        }
        lua_pop(L, 1);
    }
    ConstructorChunk binary={0};
    assert(!luaL_loadstring(L,"return 53"));
    assert(!lua_dump(L,save_constructor,&binary,0));
    lua_pop(L,1);
    file=fopen(name,"wbx");
    assert(file && fputs("\xef\xbb\xbf#!lunox\n",file)>=0);
    assert(fwrite(binary.bytes,1,binary.used,file)==binary.used && !fclose(file));
    status=luaL_loadfilex(L,name,"b");
    assert(!remove(name));
    assert(status==LUA_OK && !lua_pcall(L,0,1,0));
    assert(lua_tointeger(L,-1)==53);
    lua_pop(L,1);
    /* With only one signature byte in a pipe the reopened path yields
     * an empty text chunk. The first byte must not be replayed. */
    int fds[2];
    assert(!pipe(fds));
    assert(write(fds[1],LUA_SIGNATURE,1)==1 && !close(fds[1]));
    char path[64];
    snprintf(path,sizeof(path),"/proc/self/fd/%d",fds[0]);
    status=luaL_loadfilex(L,path,"t");
    assert(!close(fds[0]));
    assert(status==LUA_OK && !lua_pcall(L,0,0,0));
    errno = EACCES;
    assert(luaL_loadfile(L, ".") == LUA_ERRFILE);
    assert(!strcmp(lua_tostring(L, -1), "cannot read ."));
    lua_pop(L, 1);
    assert(luaL_loadfile(L, name) == LUA_ERRFILE);
    assert(strstr(lua_tostring(L, -1), name));
    lua_pop(L, 1);
    assert(!lua_gettop(L));
}
