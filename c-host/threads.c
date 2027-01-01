#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static int pause_once(lua_State *L) {
    assert(lua_isyieldable(L));
    assert(lua_gettop(L)==1);
    lua_pushinteger(L,luaL_checkinteger(L,1)+1);
    return lua_yield(L,1);
}
static int finish(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==987);
    assert(lua_tointeger(L,lua_upvalueindex(1))==20);
    assert(lua_tointeger(L,-1)==8);
    lua_pushinteger(L,lua_tointeger(L,-1)+20);
    return 1;
}
static int pause_k(lua_State *L) {
    lua_pushinteger(L,6);
    return lua_yieldk(L,1,987,finish);
}
static void run(lua_State *L,const char *chunk,int result) {
    int n;
    lua_State *T=lua_newthread(L);
    assert(lua_tothread(L,-1)==T);
    assert(!lua_pushthread(T) && lua_tothread(T,-1)==T);
    lua_pop(T,1);
    assert(!luaL_loadstring(L,chunk));
    lua_pushinteger(L,5);
    lua_xmove(L,T,2);
    int status=lua_resume(T,L,1,&n);
    if(status!=LUA_YIELD) fprintf(stderr,"first resume %d: %s\n",status,lua_tostring(T,-1));
    assert(status==LUA_YIELD && lua_status(T)==status && n==1);
    lua_xmove(T,L,n);
    assert(lua_tointeger(L,-1)==6);
    lua_pop(L,1);
    lua_pushinteger(T,8);
    status=lua_resume(T,L,1,&n);
    if(status) fprintf(stderr,"second resume %d: %s\n",status,lua_tostring(T,-1));
    assert(!status && lua_status(T)==LUA_OK && n==1);
    assert(lua_tointeger(T,-1)==result);
    assert(lua_closethread(T,L)==LUA_OK && lua_gettop(T)==0);
    lua_pop(L,1);
}
static int after_call(lua_State *L,int status,lua_KContext ctx) {
    assert(ctx==123 || ctx==456);
    if(status==LUA_ERRRUN) {
        assert(ctx==456 && lua_tointeger(L,-1)==99);
        lua_pushinteger(L,27);
    } else {
        assert(status==LUA_YIELD);
        lua_pushinteger(L,luaL_checkinteger(L,-1)+3);
    }
    return 1;
}
static int forward(lua_State *L) {
    lua_callk(L,0,1,123,after_call);
    lua_pushinteger(L,luaL_checkinteger(L,-1)+1);
    return 1;
}
static int protect(lua_State *L) {
    int status=lua_pcallk(L,0,1,0,456,after_call);
    if(status) return lua_error(L);
    lua_pushinteger(L,luaL_checkinteger(L,-1)+2);
    return 1;
}
static int after_multi(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==99 && lua_gettop(L)==3);
    assert(lua_tointeger(L,1)==7 && lua_isnil(L,2) && lua_tointeger(L,3)==8);
    lua_pushinteger(L,98);return 1;
}
static int forward_all(lua_State *L){
    lua_callk(L,0,LUA_MULTRET,99,after_multi);
    return luaL_error(L,"wrong route");
}
static int handle_error(lua_State *L){
    int status=lua_pcallk(L,0,0,1,456,after_call);
    if(status) return lua_error(L);
    return 0;
}
static void continuations(lua_State *L) {
    lua_register(L,"forward",forward);
    lua_register(L,"protect",protect);
    lua_register(L,"forward_all",forward_all);
    lua_register(L,"handle_error",handle_error);
    run(L,"return protect(function() return forward(function() coroutine.yield(6);error(99) end) end)",27);
    run(L,"return forward_all(function() return 7,nil,coroutine.yield(6) end)",98);
    run(L,"return handle_error(function(x) return x+92 end,function() coroutine.yield(6);collectgarbage();error(7) end)",27);
    run(L,"local function probe() "
          "assert(debug.getinfo(2,'S').what=='C' and debug.getinfo(3,'S').what=='main'); "
          "assert(not debug.getinfo(4)); local n=coroutine.yield(6); "
          "assert(debug.getinfo(3,'S').what=='main' and not debug.getinfo(4)); return n end "
          "local n=forward(probe);return n",11);
    run(L,"return forward(function() return coroutine.yield(6) end)",11);
    run(L,"return protect(function() return forward(function() return coroutine.yield(6) end) end)",14);
    run(L,"return protect(function() coroutine.yield(6); error(99) end)",27);
    run(L,"return protect(function() return pause_k(5) end)",31);
    run(L,"assert(protect(function() error(99) end)==27); "
          "assert(forward(function() return 21 end)==22); "
          "assert(protect(function() return 21 end)==23); return coroutine.yield(6)",8);
}
static void load_chunk(lua_State *T,const char *source,int binary) {
    assert(luaL_loadstring(T,source)==LUA_OK);
    if (!binary) return;
    lua_getglobal(T,"string");
    lua_getfield(T,-1,"dump");
    lua_remove(T,-2);
    lua_insert(T,1);
    lua_call(T,1,1);
    size_t size;
    const char *chunk=lua_tolstring(T,1,&size);
    assert(chunk && luaL_loadbufferx(T,chunk,size,"=thread fixture","b")==LUA_OK);
    lua_remove(T,1);
}
static int guard_closed;
static int guard_closer(lua_State *L) {
    (void)L;
    ++guard_closed;
    return 0;
}
static int guard_throw(lua_State *L) {
    lua_newtable(L);
    lua_newtable(L);
    lua_pushcfunction(L,guard_closer);
    lua_setfield(L,-2,"__close");
    lua_setmetatable(L,-2);
    lua_toclose(L,-1);
    lua_pushinteger(L,47);
    return lua_error(L);
}
static int guard_continuation(lua_State *L,int status,lua_KContext ctx) {
    (void)ctx;
    assert(status==LUA_ERRRUN);
    assert(guard_closed==1 && lua_tointeger(L,-1)==47);
    return 1;
}
static int guard_protect(lua_State *L) {
    lua_pushcfunction(L,guard_throw);
    int status=lua_pcallk(L,0,0,0,0,guard_continuation);
    return guard_continuation(L,status,0);
}
static void protected_stack_guards(lua_State *L) {
    lua_register(L,"guard_protect",guard_protect);
    for(int binary=0;binary<2;++binary) {
        guard_closed=0;
        lua_State *T=lua_newthread(L);
        load_chunk(T,"return guard_protect()",binary);
        int n;
        assert(lua_resume(T,L,0,&n)==LUA_OK && n==1 && lua_tointeger(T,-1)==47);
        assert(lua_closethread(T,L)==LUA_OK);
        lua_pop(L,1);
    }
}
static int reset_order;
static int record_reset(lua_State *L) {
    lua_getfield(L,1,"order");
    reset_order=10*reset_order+(int)luaL_checkinteger(L,-1);
    return 0;
}
static void base_marker_order(lua_State *L) {
    lua_register(L,"record_reset",record_reset);
    for(int binary=0;binary<2;++binary) {
        reset_order=0;
        lua_State *T=lua_newthread(L);
        load_chunk(T,"local g <close> = setmetatable({order=2}, {__close=record_reset}); "
            "coroutine.yield()",binary);
        lua_newtable(T);
        lua_pushinteger(T,1);
        lua_setfield(T,-2,"order");
        lua_newtable(T);
        lua_pushcfunction(T,record_reset);
        lua_setfield(T,-2,"__close");
        lua_setmetatable(T,-2);
        lua_insert(T,1);
        lua_toclose(T,1);
        int n;
        assert(lua_resume(T,L,0,&n)==LUA_YIELD && n==0);
        assert(lua_closethread(T,L)==LUA_OK);
        assert(reset_order==21);
        lua_pop(L,1);
    }
}
static void failed_call_rows(lua_State *L) {
    const char *const chunks[]={
        "local f=false; f(7,nil,9); return 91",
        "local function args() return 7,nil,9 end; local f=false; f(args()); return 91",
        "local function args() return 7,nil,9 end; local f=false; return f(args())",
        "local x=true; local f=false; f(...); return x"
    };
    for (int run=0; run<8; ++run) {
        int i=run%4;
        lua_State *T=lua_newthread(L);
        load_chunk(T,chunks[i],run>=4);
        if (i==3) {
            lua_pushinteger(T,7);
            lua_pushnil(T);
            lua_pushinteger(T,9);
        }
        int n;
        assert(lua_resume(T,L,i==3 ? 3 : 0,&n)==LUA_ERRRUN);
        assert(n==(i==0 ? 8 : 9) && lua_gettop(T)==n);
        assert(lua_isboolean(T,-7) && !lua_toboolean(T,-7));
        assert(lua_tointeger(T,-6)==7 && lua_isnil(T,-5) && lua_tointeger(T,-4)==9);
        assert(lua_type(T,-3)==LUA_TSTRING && !strcmp(lua_tostring(T,-3)," (local 'f')"));
        assert(lua_type(T,-1)==LUA_TSTRING && lua_rawequal(T,-2,-1));
        assert(strstr(lua_tostring(T,-1),"attempt to call a boolean value (local 'f')"));
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_pop(L,1);
    }
    /* Expanding open arguments must not replace an already captured cell. */
    for (int binary=0; binary<2; ++binary) {
        lua_State *T=lua_newthread(L);
        load_chunk(T,"local x=9; function read_failed_x() return x end; "
            "local function args() return 7,nil,9 end; local f=false; f(args()); return x",binary);
        int n;
        assert(lua_resume(T,L,0,&n)==LUA_ERRRUN);
        lua_Debug frame;
        assert(lua_getstack(T,0,&frame));
        lua_pushinteger(T,44);
        assert(lua_setlocal(T,&frame,1));
        lua_getglobal(L,"read_failed_x");
        lua_call(L,0,1);
        assert(lua_tointeger(L,-1)==44);
        lua_pop(L,1);
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_pop(L,1);
    }
}
int main(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(lua_pushthread(L) && lua_tothread(L,-1)==L);
    lua_pop(L,1);
    lua_pushcfunction(L,pause_once);
    lua_setglobal(L,"pause_once");
    lua_pushinteger(L,20);
    lua_pushcclosure(L,pause_k,1);
    lua_setglobal(L,"pause_k");
    run(L,"local x=...; return coroutine.yield(x+1)*2",16);
    run(L,"return pause_once(...)+2",10);
    run(L,"return pause_k(...)+2",30);
    continuations(L);
    failed_call_rows(L);
    protected_stack_guards(L);
    base_marker_order(L);
    lua_close(L);
    puts("threads ok");
}
