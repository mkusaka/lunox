/* The host and the VM must observe one shared standard input position. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static void run(lua_State *L,const char *source) {
    if (luaL_dostring(L,source)!=LUA_OK) {
        fprintf(stderr,"%s\n",lua_tostring(L,-1));
        assert(0);
    }
}

static void virtual_streams(lua_State *L) {
    run(L,"tmp=assert(io.tmpfile()); assert(tmp:write('abc')); assert(tmp:seek('set')==0)");
    lua_getglobal(L,"tmp");
    luaL_Stream *s=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    assert(lua_rawlen(L,-1)==sizeof(*s) && s->f && s->closef);
    char pair[2];
    assert(fread(pair,1,2,s->f)==2 && !memcmp(pair,"ab",2));
    run(L,"assert(tmp:read(1)=='c')");
    assert(ftell(s->f)==3 && fseek(s->f,0,SEEK_END)==0);
    assert(fwrite("\0xyz",1,4,s->f)==4 && !fflush(s->f));
    run(L,"assert(tmp:seek('set')==0); assert(tmp:read('a')=='abc\\0xyz')");
    assert(fseek(s->f,-2,SEEK_END)==0 && getc(s->f)=='y');
    run(L,"assert(tmp:read(1)=='z'); assert(tmp:close())");
    assert(!s->closef);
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
        "assert(io.read(0)==nil and io.read('l')==nil and io.read('a')=='')");
    lua_close(L);
    puts(" streams ok");
    return 0;
}
