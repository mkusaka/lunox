/* The host and the VM must observe one shared standard input position. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#ifdef __GLIBC__
#include <stdio_ext.h>
#endif
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static void run(lua_State *L,const char *source) {
    if (luaL_dostring(L,source)!=LUA_OK) {
        fprintf(stderr,"%s\n",lua_tostring(L,-1));
        assert(0);
    }
}

static void check_description(lua_State *L) {
    luaL_Stream *stream=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    char expected[64];
    if (stream->closef) snprintf(expected,sizeof(expected),"file (%p)",(void *)stream->f);
    else strcpy(expected,"file (closed)");
    assert(!strcmp(luaL_tolstring(L,-1,NULL),expected));
    lua_pop(L,1);
}

static void line_boundaries(lua_State *L) {
    run(L,"assert(io.stdout:setvbuf('line'))");
#ifdef __GLIBC__
    assert(__flbf(stdout));
#endif
    run(L,"local path=os.tmpname(); local f=assert(io.open(path,'w')); "
          "assert(f:setvbuf('line')); f:write('alpha\\nbeta'); "
          "local r=assert(io.open(path)); local before=r:read('a'); r:close(); "
          "f:flush(); r=assert(io.open(path)); local after=r:read('a'); r:close(); "
          "f:close(); assert(os.remove(path)); "
          "assert(before=='alpha\\n' and after=='alpha\\nbeta')");
    run(L,"local f=assert(io.tmpfile()); f:write('xy'); f:seek('set'); "
          "local nextline=f:lines(1,'?'); assert(not pcall(nextline)); "
          "assert(f:seek()==1 and f:read(1)=='y'); "
          "assert(f:read(1,'?')==nil); assert(nextline()==nil); "
          "assert(f:close()); assert(not pcall(nextline)); "
          "return io.stdout:lines('l')");
    assert(lua_tocfunction(L,-1));
    assert(lua_getupvalue(L,-1,4) && !strcmp(lua_tostring(L,-1),"l"));
    lua_pop(L,2);
    run(L,"local f=assert(io.tmpfile()); f:write('ab'); f:seek('set'); "
          "local iter=f:lines(1); f=nil; collectgarbage(); "
          "assert(iter()=='a'); collectgarbage(); assert(iter()=='b' and iter()==nil)");
}

static void line_closures(lua_State *L) {
    run(L,"source=assert(io.tmpfile()); source:write('abcdef'); source:seek('set'); "
          "return source:lines(1),source:lines(2)");
    lua_CFunction read=lua_tocfunction(L,1);
    assert(read && read==lua_tocfunction(L,2) && !lua_rawequal(L,1,2));
    for (int i=1;i<=4;++i) {
        const char *name=lua_getupvalue(L,1,i);
        assert(name && !*name);
    }
    assert(!lua_getupvalue(L,1,5));
    assert(luaL_checkudata(L,3,LUA_FILEHANDLE) && lua_tointeger(L,4)==1);
    assert(lua_isboolean(L,5) && !lua_toboolean(L,5) && lua_tointeger(L,6)==1);
    lua_pushcclosure(L,read,4);
    lua_pushinteger(L,3);
    assert(lua_setupvalue(L,1,4));
    lua_pushvalue(L,1);
    lua_call(L,0,1);
    assert(!strcmp(lua_tostring(L,-1),"abc"));
    lua_pop(L,1);
    lua_pushvalue(L,3);
    lua_call(L,0,1);
    assert(!strcmp(lua_tostring(L,-1),"d"));
    lua_pop(L,1);
    lua_pushvalue(L,2);
    lua_call(L,0,1);
    assert(!strcmp(lua_tostring(L,-1),"ef"));
    lua_pop(L,1);
    lua_call(L,0,LUA_MULTRET);
    assert(lua_gettop(L)==2);
    lua_settop(L,0);
    run(L,"assert(source:close()); source=nil");
}

static void virtual_streams(lua_State *L) {
    run(L,"local t=assert(io.tmpfile()); t:write('abc'); t:seek('set'); "
          "assert(t:read(1025)=='abc' and t:read(2048)==nil); t:close()");
    run(L,"tmp=assert(io.tmpfile()); assert(tmp:write('abc')); assert(tmp:seek('set')==0)");
    lua_getglobal(L,"tmp");
    luaL_Stream *s=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    assert(lua_rawlen(L,-1)==sizeof(*s) && s->f && s->closef);
    check_description(L);
    char pair[2];
    assert(fread(pair,1,2,s->f)==2 && !memcmp(pair,"ab",2));
    run(L,"assert(tmp:read(1)=='c')");
    assert(ftell(s->f)==3 && fseek(s->f,0,SEEK_END)==0);
    assert(fwrite("\0xyz",1,4,s->f)==4 && !fflush(s->f));
    run(L,"assert(tmp:seek('set')==0); assert(tmp:read('a')=='abc\\0xyz')");
    assert(fseek(s->f,-2,SEEK_END)==0 && getc(s->f)=='y');
    run(L,"assert(tmp:read(1)=='z'); assert(tmp:close())");
    assert(!s->closef);
    check_description(L);
    lua_pop(L,1);
    run(L,"tmp=assert(io.tmpfile())");
    lua_getglobal(L,"tmp");
    s=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    lua_pushcfunction(L,s->closef);
    s->closef=NULL;
    lua_pushvalue(L,-2);
    lua_call(L,1,1);
    assert(lua_toboolean(L,-1));
    lua_pop(L,2);
    run(L,"assert(io.type(tmp)=='closed file'); tmp=nil; collectgarbage(); "
          "do local f=assert(io.tmpfile()) end; collectgarbage(); tmp=assert(io.tmpfile())");
}

int main(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    line_boundaries(L);
    run(L,"return io.stderr");
    check_description(L);
    lua_pop(L,1);
    run(L,"path=os.tmpname(); file=assert(io.open(path,'w+b'))");
    lua_getglobal(L,"file");
    luaL_Stream *file=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    assert(file && file->f && file->closef && fputs("line\n",file->f)>=0);
    run(L,"assert(file:seek('set')==0); assert(file:read('l')=='line'); "
          "assert(file:close()); iter,_,_,reader=io.lines(path)");
    assert(!file->closef);
    lua_pop(L,1);
    lua_getglobal(L,"reader");
    file=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    assert(file->closef);
    run(L,"assert(iter()=='line' and iter()==nil); assert(os.remove(path))");
    assert(!file->closef);
    lua_pop(L,1);
    line_closures(L);
    virtual_streams(L);
    assert(getc(stdin)=='!');
    run(L,
        "assert(io.read(0)==''); "
        "local a,b=io.read('n','n'); assert(a==25 and b==6); "
        "assert(io.stdout:write('out',a) and io.stdout:flush()); "
        "assert(io.stderr:write('err',b) and io.stderr:flush())");
    assert(getc(stdin)=='%');
    run(L,
        "assert(io.read('L')=='tail\\n'); "
        "local s=io.stdin:read('l'); assert(#s==2048); "
        "local line=io.lines(); assert(line()=='via lines'); "
        "assert(io.read(1024)==string.rep('0',1024)); "
        "assert(io.read(2)=='01'); assert(io.read('a')=='a\\0b'); "
        "assert(io.read(2048)==nil and io.read(0)==nil and io.read('l')==nil and io.read('a')=='')");
    lua_close(L);
    puts(" streams ok");
    return 0;
}
