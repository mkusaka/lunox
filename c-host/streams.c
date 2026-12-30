/* The host and the VM must observe one shared standard input position. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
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

typedef struct {
    luaL_Stream file;
    int raises;
} CallerStream;

static int closes;
static int close_caller_file(lua_State *L) {
    CallerStream *s=luaL_checkudata(L,1,LUA_FILEHANDLE);
    assert(!s->file.closef && s->file.f);
    ++closes;
    lua_getglobal(L,"io");
    lua_getfield(L,-1,"type");
    lua_pushvalue(L,1);
    lua_call(L,1,1);
    assert(!strcmp(lua_tostring(L,-1),"closed file"));
    lua_pop(L,2);
    assert(!fclose(s->file.f));
    s->file.f=NULL;
    if (s->raises) return luaL_error(L,"caller close");
    lua_pushboolean(L,1);
    lua_pushinteger(L,91);
    return 2;
}

static void caller_file(lua_State *L,int mode) {
    CallerStream *s=lua_newuserdatauv(L,sizeof(*s),1);
    *s=(CallerStream){0};
    if (mode==1) {
        luaL_getmetatable(L,LUA_FILEHANDLE);
        assert(lua_setmetatable(L,-2));
    } else luaL_setmetatable(L,LUA_FILEHANDLE);
    s->file.f=tmpfile();
    assert(s->file.f);
    s->file.closef=close_caller_file;
    s->raises=mode==1;
    assert(fputs("2.5 ab\n",s->file.f)>=0 && !fseek(s->file.f,0,SEEK_SET));
    check_description(L);
    lua_setglobal(L,"caller");
}

static void caller_files(lua_State *L) {
    caller_file(L,0);
    run(L,"assert(io.type(caller)=='file'); assert(caller:read('n')==2.5); "
          "assert(caller:lines()()==' ab'); assert(caller:seek('end')==7); "
          "assert(caller:write('c\\0d')); assert(caller:flush())");
    lua_getglobal(L,"caller");
    CallerStream *s=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    char bytes[3];
    assert(!fseek(s->file.f,7,SEEK_SET) && fread(bytes,1,3,s->file.f)==3);
    assert(!memcmp(bytes,"c\0d",3));
    run(L,"local ok,n=caller:close(); assert(ok and n==91); "
          "assert(io.type(caller)=='closed file'); assert(not pcall(caller.close,caller))");
    assert(closes==1 && !s->file.closef);
    lua_pop(L,1);
    caller_file(L,1);
    run(L,"local ok,msg=pcall(io.close,caller); assert(not ok and msg:find('caller close')); "
          "assert(io.type(caller)=='closed file')");
    assert(closes==2);
    caller_file(L,2);
    run(L,"caller=nil; collectgarbage(); collectgarbage()");
    assert(closes==3);
    caller_file(L,3);
    run(L,"do local f <close> = caller end; assert(io.type(caller)=='closed file')");
    assert(closes==4);
}

static int temporary_descriptor(lua_State *L) {
    run(L,"fdfile=assert(io.tmpfile()); assert(fdfile:setvbuf('no')); return fdfile");
    luaL_Stream *s=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    int fd=fileno(s->f);
    assert(fd>=0);
    lua_pop(L,1);
    return fd;
}

static void check_closed(int fd) {
    errno=0;
    assert(fcntl(fd,F_GETFD)==-1 && errno==EBADF);
}

static void descriptor_lifetimes(lua_State *L) {
    int fd=temporary_descriptor(L);
    assert(write(fd,"abc",3)==3);
    run(L,"assert(fdfile:seek('set')==0); assert(fdfile:read(2)=='ab')");
    assert(lseek(fd,0,SEEK_CUR)==2);
    char c;
    assert(read(fd,&c,1)==1 && c=='c');
    run(L,"assert(fdfile:seek('end')==3); assert(fdfile:write('!')); assert(fdfile:flush())");
    assert(pread(fd,&c,1,3)==1 && c=='!');
    assert(lseek(fd,1,SEEK_SET)==1);
    run(L,"assert(fdfile:read(1)=='b')");
    lua_State *other=luaL_newstate();
    assert(other);
    luaL_openlibs(other);
    int second=temporary_descriptor(other);
    assert(fd!=second && lseek(second,0,SEEK_END)==0);
    lua_close(other);
    check_closed(second);
    run(L,"fdline=fdfile:lines(1); fdfile=nil; collectgarbage()");
    assert(fcntl(fd,F_GETFD)>=0);
    run(L,"assert(fdline()=='c'); fdline=nil; collectgarbage(); collectgarbage()");
    check_closed(fd);
    fd=temporary_descriptor(L);
    run(L,"assert(fdfile:close())");
    check_closed(fd);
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

/* The adapter bounds guest file data. A native descriptor remains under
 * the embedding application's control. Exercise both sides separately. */
static void descriptor_limits(lua_State *L) {
    /* Changing the Lua metatable alone must not grant the worker
     * permission to interpret arbitrary bytes as host pointers. */
    CallerStream *s=lua_newuserdatauv(L,sizeof(*s),0);
    *s=(CallerStream){{tmpfile(),close_caller_file},0};
    assert(s->file.f);
    lua_pushvalue(L,-1);
    lua_setglobal(L,"unregistered");
    run(L,"debug.setmetatable(unregistered,debug.getmetatable(io.stdout)); "
          "assert(io.type(unregistered)==nil); "
          "assert(not pcall(unregistered.read,unregistered,1)); "
          "debug.setmetatable(unregistered,nil)");
    assert(!closes && !fclose(s->file.f));
    lua_pop(L,1);
    int fd=temporary_descriptor(L);
    const off_t limit=64*1024*1024;
    run(L,"assert(fdfile:seek('set',64*1024*1024)); "
          "local ok,_,err=fdfile:write('x'); assert(not ok and err==27)");
    assert(lseek(fd,0,SEEK_END)==0);
    assert(ftruncate(fd,limit+1)==0);
    run(L,"assert(fdfile:seek('set')==0); "
          "local ok,_,err=fdfile:read(1); assert(not ok and err==27)");
    assert(lseek(fd,0,SEEK_CUR)==0);
    assert(ftruncate(fd,0)==0);
    run(L,"assert(fdfile:write('ok')); assert(fdfile:close())");
    check_closed(fd);
}

int main(int argc,char **argv) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    if (argc==2 && !strcmp(argv[1],"limits")) {
        descriptor_limits(L);
        lua_close(L);
        return 0;
    }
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
    caller_files(L);
    descriptor_lifetimes(L);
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
    caller_file(L,4);
    lua_close(L);
    assert(closes==5);
    puts(" streams ok");
    return 0;
}
