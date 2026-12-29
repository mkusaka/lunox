/* Compile this consumer once and link it unchanged to both libraries. */
#include <assert.h>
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
static void run(lua_State *L) {
    luaL_checkversion(L);
    assert(lua_type(L,1)==LUA_TNONE);
    assert(lua_getglobal(L,"math")==LUA_TNIL);
    lua_pop(L,1);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,"_LOADED")==LUA_TNIL);
    lua_pop(L,1);
    luaL_openlibs(L);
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
int main(void) {
    lua_State *a=luaL_newstate(),*b=luaL_newstate();
    assert(a && b);
    run(a);run(b);
    lua_close(a);lua_close(b);
    assert(finalized==2);
}
