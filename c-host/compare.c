/* Compile this consumer once and link it unchanged to both libraries. */
#include <assert.h>
#include <stdint.h>
#include <sys/resource.h>
#include <unistd.h>
#include <stdio.h>
#include <string.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static int finalized;
static int closing(lua_State *L) {
    assert(lua_gc(L,LUA_GCISRUNNING)==-1);
    ++finalized;
    return 0;
}
static int add(lua_State *L) {
    lua_Integer n = luaL_checkinteger(L,1);
    lua_Integer delta = luaL_checkinteger(L,lua_upvalueindex(1));
    lua_pushinteger(L,delta+1);
    lua_replace(L,lua_upvalueindex(1));
    lua_pushinteger(L,n+delta);
    return 1;
}

static int nested(lua_State *L) {
    luaL_checktype(L,1,LUA_TFUNCTION);
    lua_pushinteger(L,40);
    lua_call(L,1,1);
    return 1;
}

static int reject(lua_State *L) { lua_pushvalue(L,1); return lua_error(L); }
static int ended;
static int save(lua_State *L,const void *p,size_t len,void *ud) {
    if (!p && !len) { ++ended;lua_pushnil(L);return 0; }
    return len && fwrite(p,1,len,(FILE *)ud)!=len;
}
static const char *reader(lua_State *L,void *ud,size_t *len) {
    (void)L;
    int *step=ud;
    const char *parts[]={"return ","21","*2"};
    if (*step==3) return NULL;
    const char *s=parts[(*step)++];
    *len=strlen(s);return s;
}
static void extra(lua_State *L) {
    int step=0;
    assert(!lua_load(L,reader,&step,"=chunks","t"));
    lua_call(L,0,1);
    assert(luaL_checkinteger(L,-1)==42);
    lua_pop(L,1);
    lua_pushlightuserdata(L,&step);
    lua_rawsetp(L,LUA_REGISTRYINDEX,&step);
    assert(lua_rawgetp(L,LUA_REGISTRYINDEX,&step)==LUA_TLIGHTUSERDATA);
    assert(lua_touserdata(L,-1)==&step);
    lua_pop(L,1);
    assert(luaL_newmetatable(L,"demo")==1);
    lua_newtable(L);
    lua_pushinteger(L,99);lua_setfield(L,-2,"value");
    lua_setfield(L,-2,"__index");
    lua_pop(L,1);
    lua_newtable(L);
    luaL_setmetatable(L,"demo");
    assert(lua_getfield(L,-1,"value")==LUA_TNUMBER);
    assert(lua_tointeger(L,-1)==99);
    lua_pop(L,2);
    lua_pushstring(L,"one");
    lua_pushstring(L,"two");
    lua_concat(L,2);
    assert(luaL_len(L,1)==6 && !strcmp(lua_tostring(L,1),"onetwo"));
    lua_settop(L,0);
    const luaL_Reg lib[]={{"nested",nested},{"reject",reject},{NULL,NULL}};
    luaL_newlib(L,lib);lua_setglobal(L,"lib");
    assert(luaL_dostring(L,"assert(lib.nested(function(x) return x+2 end)==42)")==LUA_OK);
    assert(lua_gettop(L)==0);
}
static void objects(lua_State *L) {
    assert(luaL_newmetatable(L,"number.box"));
    lua_pop(L,1);
    int *p=lua_newuserdatauv(L,sizeof(*p),2);
    *p=123;
    luaL_setmetatable(L,"number.box");
    assert(lua_rawlen(L,-1)==sizeof(*p));
    assert(luaL_testudata(L,-1,"missing")==NULL);
    assert(luaL_checkudata(L,-1,"number.box")==p);
    lua_newtable(L);
    lua_pushinteger(L,42);lua_setfield(L,-2,"answer");
    assert(lua_setiuservalue(L,-2,2));
    lua_gc(L,LUA_GCCOLLECT);
    assert(lua_getiuservalue(L,1,2)==LUA_TTABLE);
    lua_getfield(L,-1,"answer");
    assert(lua_tointeger(L,-1)==42);
    assert(lua_getiuservalue(L,1,3)==LUA_TNONE && lua_isnil(L,-1));
    lua_settop(L,1);
    lua_setglobal(L,"box");
    assert(!luaL_dostring(L,"assert(type(box)=='userdata' and debug.getuservalue(box,2).answer==42)"));
    lua_getglobal(L,"box");assert(*(int*)lua_touserdata(L,-1)==123);lua_pop(L,1);
}
static void selected(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_LOADLIBK,LUA_MATHLIBK|LUA_TABLIBK);
    lua_getfield(L,LUA_REGISTRYINDEX,LUA_PRELOAD_TABLE);
    lua_getfield(L,-1,"math");
    lua_getfield(L,-2,"table");
    assert(lua_tocfunction(L,-2)==luaopen_math);
    assert(lua_tocfunction(L,-1)==luaopen_table);
    assert(!lua_rawequal(L,-2,-1));
    lua_pop(L,3);
    assert(!luaL_dostring(L,"package.preload.alias=package.preload.table;"
                            "assert(require('alias').concat({'a','b'})=='ab')"));
    assert(luaL_dostring(L,"assert(not string and not math); assert(require('math').abs(-2)==2)")==0);
    luaL_requiref(L,"string",luaopen_string,1);
    assert(lua_istable(L,-1));lua_pop(L,1);
    assert(luaL_dostring(L,"assert(string.upper('abc')=='ABC')")==0);
    lua_close(L);
}
#include "buffer_test.inc"
#include "debug_test.inc"
#include "alloc_test.inc"
#include "aux_test.inc"
static void run(lua_State *L) {
    luaL_checkversion(L);
    assert(lua_type(L,1)==LUA_TNONE);
    assert(lua_getglobal(L,"math")==LUA_TNIL);
    lua_pop(L,1);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,"_LOADED")==LUA_TNIL);
    lua_pop(L,1);
    luaL_openlibs(L);
    aux_test(L);
    buffer_test(L);
    debug_test(L);
    lua_getglobal(L,"print");
    assert(lua_iscfunction(L,-1));
    lua_pop(L,1);
    assert(luaL_dostring(L,"return function() error('nested') end,function() return 'error in error handling' end")==0);
    for(int i=1;i<=2;i++) {
        assert(!luaL_loadstring(L,"error('input')"));
        assert(lua_pcall(L,0,0,i)==(i==1?LUA_ERRERR:LUA_ERRRUN));
        lua_pop(L,1);
    }
    lua_settop(L,0);
    extra(L);
    objects(L);
    lua_pushinteger(L,2);
    lua_pushcclosure(L,add,1);
    assert(lua_tocfunction(L,-1)==add);
    lua_setglobal(L,"add");
    lua_pushcfunction(L,nested);lua_pushcfunction(L,nested);
    assert(lua_rawequal(L,1,2));
    lua_pop(L,2);
    lua_gc(L,LUA_GCSTEP,(size_t)1);
    lua_register(L,"closing",closing);
    assert(luaL_dostring(L,"hold=setmetatable({},{__gc=closing})")==0);
    lua_register(L,"nested",nested);
    lua_register(L,"reject",reject);
    assert(luaL_dostring(L,
      "local t={} local ok,v=pcall(reject,t); assert(not ok and v==t);"
      "assert(not pcall(add,{})); collectgarbage();"
      "return nested(add),nil,add(40),42.5")==0);
    assert(lua_gettop(L)==4 && lua_tointeger(L,1)==42 && lua_isnil(L,2));
    assert(lua_isinteger(L,3)&&lua_tointeger(L,3)==43 && lua_tonumber(L,-1)==42.5);
    lua_settop(L,0);
    lua_newtable(L);
    lua_pushlstring(L,"a\0b",3);
    lua_setfield(L,-2,"x");
    lua_pushinteger(L,19);
    lua_rawseti(L,-2,1);
    assert(lua_rawlen(L,-1)==1);
    int ref=luaL_ref(L,LUA_REGISTRYINDEX);
    lua_gc(L,LUA_GCCOLLECT);
    assert(lua_rawgeti(L,LUA_REGISTRYINDEX,ref)==LUA_TTABLE);
    luaL_unref(L,LUA_REGISTRYINDEX,ref);
    lua_getfield(L,-1,"x");
    size_t len;
    const char *s=lua_tolstring(L,-1,&len);
    assert(len==3 && !memcmp(s,"a\0b",3));
    lua_pop(L,1);
    int count=0;
    lua_pushnil(L);
    while(lua_next(L,-2)){++count;lua_pop(L,1);}
    assert(count==2);
    lua_rawgeti(L,1,1);
    lua_pushinteger(L,23);lua_arith(L,LUA_OPADD);
    assert(lua_tointeger(L,-1)==42);
    lua_settop(L,0);
    assert(luaL_loadstring(L,"bad =")==LUA_ERRSYNTAX);
    lua_pop(L,1);
    assert(!luaL_loadstring(L,"return 21*2"));
    FILE *f=tmpfile();
    ended=0;
    assert(f && !lua_dump(L,save,f,1));
    assert(ended==1 && lua_gettop(L)==1);
    rewind(f);
    char buffer[4096]; size_t n=fread(buffer,1,sizeof(buffer),f);
    assert(feof(f));fclose(f);
    lua_pop(L,1);
    assert(!luaL_loadbufferx(L,buffer,n,"=reload","b"));
    assert(!lua_pcall(L,0,2,0));
    assert(lua_tointeger(L,1)==42 && lua_isnil(L,2));
    printf("ok %d %d %lld\n",count,lua_gettop(L),(long long)lua_tointeger(L,1));
}
/* Run in a fresh process before pthread stack caching. Bound address
 * space only during creation to force one of the fallback sizes. Restore
 * the original limit before exercising callbacks and continuations. */
static void fallback_limit(unsigned long headroom,const char *only) {
    struct rlimit saved;
    assert(!getrlimit(RLIMIT_AS,&saved));
    FILE *statm=fopen("/proc/self/statm","r");
    unsigned long pages;
    assert(statm && fscanf(statm,"%lu",&pages)==1);
    fclose(statm);
    long page=sysconf(_SC_PAGESIZE);
    assert(page>0 && pages<=(UINT64_MAX-headroom)/(unsigned long)page);
    struct rlimit limit=saved;
    limit.rlim_cur=pages*(unsigned long)page+headroom;
    assert(limit.rlim_cur<=saved.rlim_cur && !setrlimit(RLIMIT_AS,&limit));
    lua_State *L=luaL_newstate();
    assert(!setrlimit(RLIMIT_AS,&saved));
    assert(L);
    if (!only) {
        check_peer_limit(L,199);
        assert(lua_gettop(L)==0);
        check_mixed_peer_limit(L);
    }
    check_callback_depths(L,only);
    if (!only) check_peer_continuations(L,1);
    lua_close(L);
}

int main(int argc,char **argv) {
    if (argc>=2 && !strcmp(argv[1],"fallback-limit")) {
        fallback_limit(24u<<20,argc>=3 ? argv[2] : NULL);
        return 0;
    }
    if (argc>=2 && !strcmp(argv[1],"fallback-limit-small")) {
        fallback_limit(12u<<20,argc>=3 ? argv[2] : NULL);
        return 0;
    }
    if (argc>=2 && !strcmp(argv[1],"alloc-callbacks")) {
        check_callback_allocations(argc>=3 ? argv[2] : NULL);
        return 0;
    }
    alloc_test();
    lua_State *a=luaL_newstate(),*b=luaL_newstate();
    assert(a && b);
    selected();
    run(a);run(b);
    lua_close(a);lua_close(b);
    assert(finalized==2);
}
