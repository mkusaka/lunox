#include <stdint.h>

static int inspect_frame(lua_State *L) {
    lua_Debug ar;
    assert(lua_getstack(L,0,&ar));
    assert(lua_getinfo(L,"Suf",&ar));
    assert(!strcmp(ar.what,"C") && ar.isvararg);
    assert(lua_tocfunction(L,-1)==inspect_frame);
    lua_pop(L,1);
    assert(lua_getstack(L,1,&ar));
    assert(lua_getinfo(L,"Slu",&ar));
    assert(ar.currentline>0 && ar.srclen==strlen(ar.source));
    assert(!strcmp(lua_getlocal(L,&ar,1),"x"));
    assert(lua_tointeger(L,-1)==40);
    lua_pop(L,1);
    lua_pushinteger(L,42);
    assert(!strcmp(lua_setlocal(L,&ar,1),"x"));
    assert(!lua_getstack(L,999,&ar));
    return 0;
}

static int captured(lua_State *L) {
    lua_pushvalue(L,lua_upvalueindex(1));
    return 1;
}

static int hook_hits[5];
static void inspect_event(lua_State *L, lua_Debug *ar) {
    assert(ar->event>=0 && ar->event<5);
    if (ar->event==LUA_HOOKLINE) assert(ar->currentline>=1);
    if (ar->event==LUA_HOOKLINE && ar->currentline==2) {
        assert(!strcmp(lua_getlocal(L,ar,1),"x"));
        assert(lua_tointeger(L,-1)==1);
        lua_pop(L,1);
    }
    assert(lua_getinfo(L,"S",ar));
    assert(!strcmp(ar->what,"main"));
    ++hook_hits[ar->event];
}

static int nested_hook_seen;
static void nested_hook(lua_State *L,lua_Debug *ar) {
    assert(ar->event==LUA_HOOKLINE);
    if (nested_hook_seen) return;
    nested_hook_seen=1;
    /* A native hook executes in the interrupted frame. */
    assert(!luaL_dostring(L,"assert(debug.getinfo(2,'S').what=='main' and not debug.getinfo(3))"));
}

static void replace_hook(lua_State *L) {
    nested_hook_seen=0;
    lua_sethook(L,nested_hook,LUA_MASKLINE,13);
    assert(!luaL_dostring(L,
        "local f,m,n=debug.gethook(); assert(f=='external hook' and m=='l' and n==13); "
        "debug.sethook(function() end,'cr',7)"));
    assert(nested_hook_seen);
    lua_Hook guest=lua_gethook(L);
    assert(guest && guest!=nested_hook);
    assert(lua_gethookmask(L)==(LUA_MASKCALL|LUA_MASKRET|LUA_MASKCOUNT));
    assert(lua_gethookcount(L)==7);
    lua_sethook(L,nested_hook,LUA_MASKLINE,17);
    lua_State *T=lua_newthread(L);
    assert(lua_gethook(T)==nested_hook && lua_gethookmask(T)==LUA_MASKLINE && lua_gethookcount(T)==17);
    lua_sethook(T,NULL,0,0);
    assert(!lua_gethook(T) && lua_gethook(L)==nested_hook);
    lua_pop(L,1);
    lua_sethook(L,guest,LUA_MASKRET,3);
    assert(!luaL_dostring(L,
        "local f,m,n=debug.gethook(); assert(type(f)=='function' and m=='r' and n==3); "
        "debug.sethook()"));
    assert(!lua_gethook(L) && !lua_gethookmask(L) && !lua_gethookcount(L));
    lua_sethook(L,NULL,0,41);
    assert(!lua_gethook(L) && !lua_gethookmask(L) && lua_gethookcount(L)==41);
    T=lua_newthread(L);
    assert(!lua_gethook(T) && !lua_gethookmask(T) && lua_gethookcount(T)==41);
    lua_pop(L,1);
    const int masks[]={0,256,-256,-1,257,16};
    for (size_t i=0;i<sizeof(masks)/sizeof(*masks);++i) {
        lua_sethook(L,nested_hook,masks[i],-10);
        assert(lua_gethook(L)==(masks[i] ? nested_hook : NULL));
        assert(lua_gethookmask(L)==(unsigned char)masks[i]);
        assert(lua_gethookcount(L)==-10);
        lua_sethook(L,NULL,masks[i],0);
        assert(!lua_gethook(L) && !lua_gethookmask(L));
    }
    lua_sethook(L,NULL,0,0);
}

static int resume_marked(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && lua_gettop(L)==4 && lua_tointeger(L,1)==4);
    assert(lua_tointeger(L,4)==ctx);
    if (ctx==18) {
        lua_pushliteral(L,"again");
        lua_replace(L,4);
        return lua_yieldk(L,1,19,resume_marked);
    }
    assert(ctx==19);
    lua_closeslot(L,3);
    lua_pushinteger(L,42);
    return 1;
}

static int marked_slots(lua_State *L) {
    int mode=(int)lua_tointeger(L,1);
    lua_toclose(L,2);
    lua_toclose(L,-1);
    if (mode==4) {
        lua_pushliteral(L,"paused");
        return lua_yieldk(L,1,18,resume_marked);
    }
    if (mode==3) {
        lua_pushliteral(L,"paused");
        return lua_yield(L,1);
    }
    if (mode==1) {
        lua_closeslot(L,3);
        assert(lua_isnil(L,3));
        lua_settop(L,1);
    }
    if (mode==2) {
        lua_pushliteral(L,"failed");
        return lua_error(L);
    }
    lua_createtable(L,0,1);
    lua_pushinteger(L,42);
    lua_setfield(L,-2,"answer");
    return 1;
}

static int pauses, resumed, mode;
static void pause_hook(lua_State *L, lua_Debug *ar) {
    assert(ar->event == mode && lua_isyieldable(L));
    assert(lua_status(L) == LUA_OK && lua_gettop(L) >= 2);
    if (++pauses == 1) {
        assert(lua_yield(L, 0) == 0);
        assert(lua_status(L) == LUA_YIELD);
        resumed = 1; /* lua_yield returns to the hook before suspension */
    }
}

static void hook_yields(lua_State *L) {
    for (int test=0; test<2; ++test) {
        lua_State *t = lua_newthread(L);
        assert(!luaL_loadstring(t, "local a=1\na=a+1\nreturn a"));
        pauses = resumed = 0;
        mode = test ? LUA_HOOKLINE : LUA_HOOKCOUNT;
        lua_sethook(t, pause_hook, 1<<mode, test ? 0 : 1);
        int n = -1;
        assert(lua_resume(t, L, 0, &n) == LUA_YIELD && n == 0);
        assert(resumed && pauses == 1 && lua_status(t) == LUA_YIELD);
        lua_gc(L, LUA_GCCOLLECT);
        lua_pushinteger(t, 99);
        assert(lua_resume(t, L, 1, &n) == LUA_OK && n == 1);
        assert(lua_tointeger(t, -1) == 2);
        assert(pauses > 1 && (!test || pauses == 3));
        lua_pop(L, 1);
    }
}

static void second_line(lua_State *L, lua_Debug *ar) {
    if (ar->currentline == 2) lua_yield(L, 0);
}

static void suspended_debug(lua_State *L) {
    lua_State *t = lua_newthread(L);
    static const char source[] = "local x=1\nx=x+1\nreturn x";
    assert(!luaL_loadbuffer(t, source, sizeof(source)-1, "@held.lua"));
    lua_sethook(t, second_line, LUA_MASKLINE, 0);
    int n = -1;
    assert(lua_resume(t, L, 0, &n) == LUA_YIELD && !n);
    lua_Debug ar;
    assert(lua_getstack(t, 0, &ar));
    assert(lua_getinfo(t, "Sl", &ar));
    assert(ar.currentline == 2);
    assert(!strcmp(lua_getlocal(t, &ar, 1), "x") && lua_tointeger(t, -1) == 1);
    lua_pop(t, 1);
    lua_pushinteger(t, 41);
    assert(!strcmp(lua_setlocal(t, &ar, 1), "x"));
    lua_gc(L, LUA_GCCOLLECT);
    assert(!strcmp(ar.source, "@held.lua") && !strcmp(ar.what, "main"));
    assert(lua_resume(t, L, 0, &n) == LUA_OK && n == 1);
    assert(lua_tointeger(t, -1) == 42);
    lua_pop(L, 1);
}

static void change_register(lua_State *L, lua_Debug *ar) {
    if (ar->currentline != 2) return;
    assert(lua_tointeger(L, 1) == 3);
    lua_pushinteger(L, 39);
    lua_replace(L, 1);
    assert(!strcmp(lua_getlocal(L, ar, 1), "x") && lua_tointeger(L, -1) == 39);
    lua_pop(L, 1);
    lua_pushinteger(L, 41);
    assert(!strcmp(lua_setlocal(L, ar, 1), "x") && lua_tointeger(L, 1) == 41);
}

static void hook_registers(lua_State *L) {
    lua_State *t = lua_newthread(L);
    assert(!luaL_loadstring(t, "local x=3\nx=x+1\nreturn x"));
    lua_sethook(t, change_register, LUA_MASKLINE, 0);
    int n = -1;
    assert(lua_resume(t, L, 0, &n) == LUA_OK && n == 1);
    assert(lua_tointeger(t, -1) == 42);
    lua_pop(L, 1);
}

#include <signal.h>
#include <stdatomic.h>
#include <sys/time.h>

static _Atomic(lua_State *) interrupted;
static void interrupt_loop(lua_State *L, lua_Debug *ar) {
    assert(ar->event == LUA_HOOKCOUNT);
    lua_sethook(L, NULL, 0, 0);
    lua_pushinteger(L, 73);
    lua_error(L);
}
static void install_interrupt(int sig) {
    (void)sig;
    lua_sethook(atomic_load(&interrupted), interrupt_loop, LUA_MASKCOUNT, 1);
}

typedef struct { unsigned char chunk[2048]; size_t used; } LoopDump;
static int save_loop(lua_State *L, const void *ptr, size_t size, void *ud) {
    (void)L;
    LoopDump *dump = ud;
    assert(size <= sizeof(dump->chunk) - dump->used);
    if (size) memcpy(dump->chunk + dump->used, ptr, size);
    dump->used += size;
    return 0;
}

static void asynchronous_hooks(lua_State *L) {
    assert(atomic_is_lock_free(&interrupted));
    atomic_store(&interrupted, L);
    for (int binary=0; binary<2; ++binary) {
        assert(!luaL_loadstring(L,
            "local n=0 for i=1,0x7fffffffffffffff do n=n+i end return n"));
        if (binary) {
            LoopDump dump = {0};
            assert(!lua_dump(L, save_loop, &dump, 0));
            lua_pop(L, 1);
            assert(!luaL_loadbuffer(L, (const char *)dump.chunk, dump.used, "@loop"));
        }
        void (*previous)(int) = signal(SIGALRM, install_interrupt);
        assert(previous != SIG_ERR);
        struct itimerval alarm = {.it_value.tv_usec=50000};
        assert(!setitimer(ITIMER_REAL, &alarm, NULL));
        int status = lua_pcall(L, 0, 1, 0);
        assert(signal(SIGALRM, previous) != SIG_ERR);
        assert(status == LUA_ERRRUN && lua_tointeger(L, -1) == 73);
        assert(!lua_gethook(L));
        lua_pop(L, 1);
    }
    atomic_store(&interrupted, NULL);
}

static void held_watch(lua_State *L, int index) {
    lua_getfield(L, LUA_REGISTRYINDEX, "held");
    lua_pushvalue(L, index < 0 ? index - 1 : index);
    lua_rawseti(L, -2, 1);
    lua_pop(L, 1);
}

static int held_live(lua_State *L) {
    lua_getfield(L, LUA_REGISTRYINDEX, "held");
    int live = lua_rawgeti(L, -1, 1) != LUA_TNIL;
    lua_pop(L, 2);
    return live;
}

static int held_after(lua_State *L, int status, lua_KContext ctx) {
    lua_Debug ar;
    assert(status == LUA_YIELD && ctx == 3 && lua_getstack(L, 0, &ar));
    assert(!strcmp(lua_getlocal(L, &ar, 1), "(C temporary)") && lua_tointeger(L, -1) == 7);
    lua_pop(L, 1);
    assert(!lua_getlocal(L, &ar, 2));
    assert(!held_live(L));
    return 0;
}

// The fresh argument leaves the stack before the call suspends.
static int held_call(lua_State *L) {
    int protect = (int)lua_tointeger(L, lua_upvalueindex(1));
    held_watch(L, 1);
    lua_pushinteger(L, 7);
    lua_replace(L, 1);
    if (protect) lua_pcallk(L, 0, 0, 0, 3, held_after);
    else lua_callk(L, 0, 0, 3, held_after);
    return held_after(L, LUA_YIELD, 3);
}

// A to-be-closed slot that yields parks the frame during its return.
static int held_close(lua_State *L) {
    lua_createtable(L, 0, 0);
    held_watch(L, -1);
    lua_insert(L, 1);
    lua_toclose(L, 2);
    lua_toclose(L, 3);
    lua_pushliteral(L, "res");
    return 1;
}

// Where the watched local is cleared. 0 keeps it.
enum { HELD_PARKED = 1, HELD_CLOSING };
static int held_edit, held_returns, held_closed;

// Runs after the frame was parked and resumed.
static int held_second(lua_State *L) {
    lua_Debug ar;
    assert(lua_getstack(L, 1, &ar) && lua_getlocal(L, &ar, 1));
    assert(lua_type(L, -1) == (held_edit == HELD_PARKED ? LUA_TNIL : LUA_TTABLE));
    lua_pop(L, 1);
    if (held_edit == HELD_CLOSING) {
        lua_pushnil(L);
        assert(lua_setlocal(L, &ar, 1));
        lua_gc(L, LUA_GCCOLLECT);
        assert(!held_live(L));
    }
    ++held_closed;
    return 0;
}

static void held_return(lua_State *L, lua_Debug *ar) {
    assert(lua_getinfo(L, "f", ar));
    lua_CFunction function = lua_tocfunction(L, -1);
    lua_pop(L, 1);
    if (function != held_close) return;
    ++held_returns;
    assert(lua_getlocal(L, ar, 1));
    assert(lua_type(L, -1) == (held_edit ? LUA_TNIL : LUA_TTABLE));
    lua_pop(L, 1);
}

static void held_allocate(lua_State *L) {
    lua_gc(L, LUA_GCCOLLECT);
    lua_gc(L, LUA_GCCOLLECT);
    assert(!luaL_dostring(L, "local keep={} for i=1,200 do keep[i]={} end"));
}

// Values that only a parked C frame saw must not come back with it.
static void held_frames(lua_State *L) {
    const int top = lua_gettop(L);
    lua_newtable(L);
    lua_createtable(L, 0, 1);
    lua_pushliteral(L, "v");
    lua_setfield(L, -2, "__mode");
    lua_setmetatable(L, -2);
    lua_setfield(L, LUA_REGISTRYINDEX, "held");
    for (int protect = 0; protect < 2; ++protect) {
        lua_State *t = lua_newthread(L);
        lua_pushinteger(t, protect);
        lua_pushcclosure(t, held_call, 1);
        lua_newtable(t);
        assert(!luaL_dostring(t, "return function() coroutine.yield() end"));
        int n = -1;
        assert(lua_resume(t, L, 2, &n) == LUA_YIELD && !n);
        held_allocate(L);
        assert(!held_live(L));
        assert(lua_resume(t, L, 0, &n) == LUA_OK && !n);
        lua_pop(L, 1);
    }
    for (held_edit = 0; held_edit <= HELD_CLOSING; ++held_edit) {
        lua_State *t = lua_newthread(L);
        lua_pushcfunction(t, held_close);
        lua_createtable(t, 0, 0);
        lua_createtable(t, 0, 1);
        lua_pushcfunction(t, held_second);
        lua_setfield(t, -2, "__close");
        lua_setmetatable(t, -2);
        assert(!luaL_dostring(t,
            "return setmetatable({}, {__close=function() coroutine.yield() end})"));
        lua_sethook(t, held_return, LUA_MASKRET, 0);
        int n = -1;
        assert(lua_resume(t, L, 2, &n) == LUA_YIELD && !n);
        lua_Debug ar;
        int level = 0;
        for (;; ++level) {
            assert(lua_getstack(t, level, &ar) && lua_getinfo(t, "f", &ar));
            lua_CFunction function = lua_tocfunction(t, -1);
            lua_pop(t, 1);
            if (function == held_close) break;
        }
        if (held_edit == HELD_PARKED) {
            lua_pushnil(t);
            assert(lua_setlocal(t, &ar, 1));
        }
        held_allocate(L);
        assert(held_live(L) == (held_edit != HELD_PARKED));
        held_returns = held_closed = 0;
        assert(lua_resume(t, L, 0, &n) == LUA_OK && n == 1);
        assert(held_returns == 1 && held_closed == 1);
        assert(!strcmp(lua_tostring(t, -1), "res"));
        lua_pop(L, 1);
    }
    lua_pushnil(L);
    lua_setfield(L, LUA_REGISTRYINDEX, "held");
    assert(lua_gettop(L) == top);
}

static void debug_test(lua_State *L) {
    asynchronous_hooks(L);
    hook_registers(L);
    hook_yields(L);
    suspended_debug(L);
    held_frames(L);
    const int top=lua_gettop(L);
    lua_Debug ar;
    lua_pushcfunction(L,marked_slots);
    lua_setglobal(L,"marked_slots");
    assert(!luaL_dostring(L,
        "local log='' "
        "local function object(tag) return setmetatable({}, {__close=function(_,e) "
        "collectgarbage(); log=log..tag..(e or '') end}) end "
        "for mode=0,2 do log=''; "
        "local ok,result=pcall(marked_slots,mode,object('a'),object('b')); "
        "if mode<2 then assert(ok and result.answer==42 and log=='ba') "
        "else assert(not ok and result=='failed' and log=='bfailedafailed') end end "
        "for mode=0,1 do log=''; local co=coroutine.create(marked_slots); "
        "local ok,r=coroutine.resume(co,3,object('a'),object('b')); "
        "assert(ok and r=='paused' and log==''); collectgarbage(); "
        "if mode==0 then assert(coroutine.close(co)) else "
        "local done,v=coroutine.resume(co,19); assert(done and v==19) end "
        "assert(log=='ba') end "
        "log=''; local co=coroutine.create(marked_slots); "
        "local ok,r=coroutine.resume(co,4,object('a'),object('b')); "
        "assert(ok and r=='paused' and log==''); collectgarbage(); "
        "ok,r=coroutine.resume(co,18); assert(ok and r=='again' and log==''); collectgarbage(); "
        "ok,r=coroutine.resume(co,19); assert(ok and r==42 and log=='ba'); "
        "assert(not pcall(marked_slots,0,{},nil)); marked_slots=nil"));
    assert(lua_status(L)==LUA_OK && !lua_isyieldable(L));
    assert(!lua_getstack(L,0,&ar));
    replace_hook(L);
    int mask=LUA_MASKCALL | LUA_MASKRET | LUA_MASKLINE | LUA_MASKCOUNT;
    memset(hook_hits,0,sizeof(hook_hits));
    assert(!luaL_loadstring(L,"local x=1;\nx=x+2;\nreturn x"));
    lua_sethook(L,inspect_event,mask,1);
    assert(lua_gethook(L)==inspect_event);
    assert(lua_gethookmask(L)==mask && lua_gethookcount(L)==1);
    lua_call(L,0,1);
    lua_sethook(L,NULL,0,0);
    assert(!lua_gethook(L) && !lua_gethookmask(L) && !lua_gethookcount(L));
    assert(hook_hits[LUA_HOOKCALL]==1 && hook_hits[LUA_HOOKRET]==1);
    assert(hook_hits[LUA_HOOKLINE]==3 && hook_hits[LUA_HOOKCOUNT]==3);
    assert(lua_tointeger(L,-1)==3);
    lua_pop(L,1);
    lua_newtable(L);
    const void *id=lua_topointer(L,-1);
    lua_pushvalue(L,-1);
    assert(id && id==lua_topointer(L,-1));
    lua_newtable(L);
    assert(id!=lua_topointer(L,-1));
    lua_settop(L,top);
    lua_pushthread(L);
    assert(lua_topointer(L,-1)==L);
    lua_State *child=lua_newthread(L);
    assert(lua_topointer(L,-1)==child);
    static const char same[]="identical buffer";
    lua_pushexternalstring(L,same,sizeof(same)-1,NULL,NULL);
    lua_pushexternalstring(L,same,sizeof(same)-1,NULL,NULL);
    assert(lua_rawequal(L,-1,-2));
    assert(lua_tostring(L,-1)==lua_tostring(L,-2));
    assert(lua_topointer(L,-1)!=lua_topointer(L,-2));
    const char *normal=lua_pushstring(L,same);
    assert(lua_topointer(L,-1)!=normal);
    assert(lua_topointer(L,-1)!=lua_topointer(L,-2));
    lua_settop(L,top);
    lua_pushcfunction(L,captured);
    const void *light=lua_topointer(L,-1);
    assert(light==(const void *)(uintptr_t)captured);
    lua_pop(L,1);
    lua_pushinteger(L,7);
    lua_pushcclosure(L,captured,1);
    assert(lua_topointer(L,-1)!=light);
    assert(!strcmp(lua_getupvalue(L,-1,1),""));
    assert(lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    lua_pushinteger(L,8);
    assert(!strcmp(lua_setupvalue(L,-2,1),""));
    lua_call(L,0,1);
    assert(lua_tointeger(L,-1)==8 && !lua_topointer(L,-1));
    lua_pop(L,1);
    assert(!luaL_dostring(L,
        "local a,b=5,11; return function(p) return a+p end,function() return b end"));
    int f=top+1,g=top+2;
    assert(!strcmp(lua_getupvalue(L,f,1),"a"));
    assert(lua_tointeger(L,-1)==5);
    lua_pop(L,1);
    assert(lua_getupvalue(L,f,2)==NULL && lua_gettop(L)==g);
    lua_pushinteger(L,9);
    assert(!lua_setupvalue(L,f,7) && lua_gettop(L)==g+1);
    assert(!lua_getlocal(L,NULL,1));
    lua_pop(L,1);
    assert(lua_upvalueid(L,f,1)!=lua_upvalueid(L,g,1));
    lua_getglobal(L,"debug");
    lua_getfield(L,-1,"upvalueid");
    lua_pushvalue(L,f);
    lua_pushinteger(L,1);
    lua_call(L,2,1);
    void *slot=lua_upvalueid(L,f,1);
    assert(slot && lua_islightuserdata(L,-1));
    assert(lua_touserdata(L,-1)==slot && lua_topointer(L,-1)==slot);
    lua_pushlightuserdata(L,slot);
    assert(lua_rawequal(L,-1,-2));
    lua_pushlightuserdata(L,&ar);
    assert(!lua_rawequal(L,-1,-2));
    lua_pop(L,4);
    lua_upvaluejoin(L,f,1,g,1);
    assert(lua_upvalueid(L,f,1)==lua_upvalueid(L,g,1));
    lua_pushinteger(L,12);
    assert(!strcmp(lua_setupvalue(L,f,1),"a"));
    lua_pushvalue(L,f);
    assert(!strcmp(lua_getlocal(L,NULL,1),"p"));
    assert(lua_getinfo(L,">SufL",&ar));
    assert(!strcmp(ar.what,"Lua") && ar.nups==1 && ar.nparams==1 && !ar.isvararg);
    assert(lua_istable(L,-1) && lua_rawequal(L,f,-2));
    lua_pop(L,2);
    lua_call(L,0,1);
    assert(lua_tointeger(L,-1)==12);
    lua_pop(L,1);
    lua_pushinteger(L,30);
    lua_call(L,1,1);
    assert(lua_tointeger(L,-1)==42);
    lua_pop(L,1);
    lua_pushcfunction(L,inspect_frame);
    lua_setglobal(L,"inspect_frame");
    assert(!luaL_dostring(L,"local x=40; inspect_frame(); return x"));
    assert(lua_tointeger(L,-1)==42);
    lua_settop(L,top);
    lua_pushnil(L);
    lua_setglobal(L,"inspect_frame");
}
