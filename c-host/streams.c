/* The host and the VM must observe one shared standard input position. */
#define _GNU_SOURCE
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

static void numeric_lookahead(lua_State *L) {
    run(L,"local zeros=string.rep('0',200); local path=os.tmpname(); "
          "local cases={{'  -023Z',-23,'Z'},{' +0x1.fp+2!',7.75,'!'},"
          "{'+.5e-2:',0.005,':'},{'0x.p+1',nil,'p+1'},{'1e+?',nil,'?'},"
          "{'0xF.Ep-?',nil,'?'},{'.e2',nil,'e2'},{'-+4',nil,'+4'},"
          "{'000x2',0,'x2'},{'1.2.3',1.2,'.3'},{'0x.8P2 ',2.0,' '},"
          "{zeros..'!',0,'!'},{zeros..'0!',nil,'0!'},{zeros..'.!',nil,'.!'},"
          "{zeros..'e1',nil,'e1'},{'0x1e+3',30,'+3'},{'7\\0!',7,'\\0!'}}; "
          "for mode=1,2 do for i=1,#cases do local t=cases[i]; "
          "local f=assert(mode==1 and io.tmpfile() or io.open(path,'w+b')); "
          "assert(f:write(t[1]) and f:seek('set')==0); "
          "assert(f:read('n')==t[2],i); assert(f:read('a')==t[3],i); "
          "assert(f:close()) end end; assert(os.remove(path))");
}

static void invalid_arguments(lua_State *L) {
    static const struct { const char *call,*error; } cases[]={
        {"coroutine.create()","bad argument #1 to 'create' (function expected, got no value)"},
        {"coroutine.create(nil)","bad argument #1 to 'create' (function expected, got nil)"},
        {"coroutine.wrap(23)","bad argument #1 to 'wrap' (function expected, got number)"},
        {"coroutine.resume(false)","bad argument #1 to 'resume' (thread expected, got boolean)"},
        {"coroutine.isyieldable(nil)","bad argument #1 to 'isyieldable' (thread expected, got nil)"},
        {"coroutine.status()","bad argument #1 to 'status' (thread expected, got no value)"},
        {"coroutine.close({})","bad argument #1 to 'close' (thread expected, got table)"},
        {"coroutine.close()","cannot close main thread"},
        {"local t={x=coroutine.wrap};t:x()","calling 'x' on bad self (function expected, got table)"},
        {"local t=setmetatable({},{__name='sample',__call=coroutine.create});t()","bad extra argument #1 to 't' (function expected, got sample)"},
        {"local m=coroutine.running();local w=coroutine.wrap(function() coroutine.close(m) end); w()","stream:1: cannot close a normal coroutine"},
        {"f:lines('?')()","bad argument #2 to '?' (invalid format)"},
        {"local it=f:lines('?'); it()","bad argument #2 to 'it' (invalid format)"},
        {"local it=f:lines(false); it()","bad argument #2 to 'it' (string expected, got boolean)"},
        {"local it=f:lines(1.25); it()","bad argument #2 to 'it' (number has no integer representation)"},
        {"for x in f:lines('?') do end","bad argument #2 to 'for iterator' (invalid format)"},
        {"local t={};for i=1,251 do t[i]='l' end; f:lines(table.unpack(t))","bad argument #251 to 'lines' (too many arguments)"},
        {"local t={};for i=1,251 do t[i]='l' end; io.lines(nil,table.unpack(t))","bad argument #252 to 'lines' (too many arguments)"},
        {"local it=closed_iter; it()","file is already closed"},
        {"closed:lines()","attempt to use a closed file"},
        {"closed:read(1)","attempt to use a closed file"},
        {"closed:write('x')","attempt to use a closed file"},
        {"closed:seek('set')","attempt to use a closed file"},
        {"closed:flush()","attempt to use a closed file"},
        {"closed:setvbuf('line')","attempt to use a closed file"},
        {"closed:close()","attempt to use a closed file"},
        {"io.close(closed)","attempt to use a closed file"},
        {"io.input(closed)","attempt to use a closed file"},
        {"io.output(closed)","attempt to use a closed file"},
        {"io.lines(false)","bad argument #1 to 'lines' (string expected, got boolean)"},
        {"io.lines({})","bad argument #1 to 'lines' (string expected, got table)"},
        {"io.open({})","bad argument #1 to 'open' (string expected, got table)"},
        {"io.open('abc',{})","bad argument #2 to 'open' (string expected, got table)"},
        {"io.open('abc','rwb')","bad argument #2 to 'open' (invalid mode)"},
        {"io.type()","bad argument #1 to 'type' (value expected)"},
        {"io.close(false)","bad argument #1 to 'close' (FILE* expected, got boolean)"},
        {"io.input(false)","bad argument #1 to 'input' (FILE* expected, got boolean)"},
        {"io.output(false)","bad argument #1 to 'output' (FILE* expected, got boolean)"},
        {"io.open()","bad argument #1 to 'open' (string expected, got no value)"},
        {"io.open(false,{})","bad argument #1 to 'open' (string expected, got boolean)"},
        {"io.close(nil)","bad argument #1 to 'close' (FILE* expected, got nil)"},
        {"io.stdout.read(false)","bad argument #1 to 'read' (FILE* expected, got boolean)"},
        {"io.stdout.write()","bad argument #1 to 'write' (FILE* expected, got no value)"},
        {"io.stdout.setvbuf('x')","bad argument #1 to 'setvbuf' (FILE* expected, got string)"},
        {"io.stdout:read('?')","bad argument #1 to 'read' (invalid format)"},
        {"io.stdout:read(false)","bad argument #1 to 'read' (string expected, got boolean)"},
        {"f:read(1.5)","bad argument #1 to 'read' (number has no integer representation)"},
        {"io.read('?')","bad argument #1 to 'read' (invalid format)"},
        {"f:seek('bad')","bad argument #1 to 'seek' (invalid option 'bad')"},
        {"f:seek(23)","bad argument #1 to 'seek' (invalid option '23')"},
        {"f:seek({})","bad argument #1 to 'seek' (string expected, got table)"},
        {"f:seek(nil,{})","bad argument #2 to 'seek' (number expected, got table)"},
        {"io.stdout:setvbuf()","bad argument #1 to 'setvbuf' (string expected, got no value)"},
        {"f:setvbuf(nil)","bad argument #1 to 'setvbuf' (string expected, got nil)"},
        {"f:setvbuf('bad')","bad argument #1 to 'setvbuf' (invalid option 'bad')"},
        {"f:setvbuf('line',1.5)","bad argument #2 to 'setvbuf' (number has no integer representation)"},
        {"io.stdout:write({})","bad argument #1 to 'write' (string expected, got table)"},
        {"io.write({})","bad argument #1 to 'write' (string expected, got table)"},
        {"f:write({})","bad argument #1 to 'write' (string expected, got table)"},
        {"io.stdin:seek(nil,'a')","bad argument #2 to 'seek' (number expected, got string)"}
    };
    run(L,"f=assert(io.tmpfile()); closed=assert(io.tmpfile()); "
          "closed_iter=closed:lines(); assert(closed:close())");
    for (size_t i=0;i<sizeof(cases)/sizeof(*cases);++i) {
        char expected[180];
        snprintf(expected,sizeof(expected),"stream:1: %s",cases[i].error);
        const char *call=cases[i].call;
        assert(luaL_loadbuffer(L,call,strlen(call),"=stream")==LUA_OK);
        assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
        const char *message=lua_tostring(L,-1);
        if (!message || strcmp(message,expected)) {
            fprintf(stderr,"%s returned %s, expected %s\n",call,message ? message : "(null)",expected);
            assert(0);
        }
        lua_pop(L,1);
    }
    run(L,"assert(f:close()); f=nil; closed=nil; closed_iter=nil; "
          "local modes=os.tmpname(); local g=assert(io.open(modes,'w+bbb')); "
          "assert(g:write('k') and g:seek('set')==0 and g:read('a')=='k'); "
          "assert(g:close()); "
          "for _,mode in ipairs{'r','w+','a+bb','abbb','rb\\0tail','r+\\0x'} do "
          "assert(assert(io.open(modes,mode)):close()) end; "
          "for _,mode in ipairs{'','+','b','rb+','r++','wr','a+x','r b','\\0w'} do "
          "assert(not pcall(io.open,modes,mode)) end; assert(os.remove(modes)); "
          "local path=os.tmpname(); local f=assert(io.open(path,'w+b')); "
          "assert(not pcall(f.write,f,'a',23,{},'later')); "
          "assert(f:seek()==3 and f:seek('set')==0 and f:read('a')=='a23'); "
          "assert(f:close()); assert(os.remove(path))");
}

static void direction_errors(lua_State *L) {
    run(L,"local path=os.tmpname(); local f=assert(io.open(path,'w')); "
          "assert(f:write('abc')); "
          "for _,format in ipairs{0,1,'a','n','l'} do "
          "local ok,msg,n=f:read(format); assert(not ok and n==9 and msg=='Bad file descriptor') end; "
          "assert(not pcall(f.read,f,'?')); assert(not pcall(f.read,f,'a','?')); "
          "assert(f:read(1,'?')==nil); assert(not pcall(f:lines())); assert(f:close()); "
          "f=assert(io.open(path..'\\0ignored','r')); assert(f:read('a')=='abc'); "
          "assert(f:write()==f and f:write('')==f); "
          "local ok,msg,n,count=f:write('','x',{}); "
          "assert(not ok and n==9 and count==0 and msg=='Bad file descriptor'); "
          "assert(not pcall(f.write,f,'',{})); assert(f:close()); assert(os.remove(path)); "
          "local ok,msg,n=io.open(path); "
          "assert(not ok and n==2 and msg==path..': No such file or directory'); "
          "for _,open in ipairs{io.input,io.lines} do "
          "local ok,msg=pcall(open,path); "
          "assert(not ok and msg:find(path,1,true) and msg:find('No such file or directory',1,true)) end");
}

static void line_boundaries(lua_State *L) {
    run(L,"local f=assert(io.tmpfile()); assert(f:setvbuf('no',math.mininteger)); "
          "assert(f:write('ok')); assert(f:close()); "
          "assert(io.stdout:setvbuf('line',-1))");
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

typedef struct {
    lua_Alloc alloc;
    void *context;
    size_t rejected;
    int attempts;
} LineQuota;

static void *line_alloc(void *ud,void *ptr,size_t old,size_t size) {
    LineQuota *quota=ud;
    if (ptr && size==quota->rejected) {
        ++quota->attempts;
        return NULL;
    }
    return quota->alloc(quota->context,ptr,old,size);
}

/* A fresh thread has 40 slots. Start the iterator above three caller
 * values, then deny first the formats and then the result reservation. */
static void line_quota(lua_State *L) {
    run(L,"source=assert(io.tmpfile()); source:write('abc'); source:seek('set'); "
          "return source:lines(1)");
    lua_pushinteger(L,100);
    assert(lua_setupvalue(L,1,2));
    lua_State *t=lua_newthread(L);
    for (int i=0;i<3;i++) lua_pushnil(t);
    for (int i=0;i<2;i++) {
        lua_pushvalue(L,1);
        lua_xmove(L,t,1);
        LineQuota quota={0};
        quota.alloc=lua_getallocf(L,&quota.context);
        quota.rejected=(size_t)(1+3+1+1+(i ? 220 : 100)+5)*16;
        lua_setallocf(L,line_alloc,&quota);
        int rc=lua_pcall(t,0,1,0);
        lua_setallocf(L,quota.alloc,quota.context);
        assert(rc==LUA_ERRRUN && quota.attempts==1);
        assert(!strcmp(lua_tostring(t,-1),"stack overflow (too many arguments)"));
        lua_pop(t,1);
    }
    lua_settop(L,0);
    run(L,"assert(source:seek()==0); assert(source:close()); source=nil");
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
    run(L,"source=assert(io.tmpfile()); source:write('a1\\nb2\\nc3\\nd4'); "
          "source:seek('set'); return source:lines(1)");
    for (int i=0;i<4;++i) {
        if (i==0) lua_pushnil(L);
        else if (i==1) lua_pushnumber(L,1.5);
        else if (i==2) lua_pushinteger(L,4294967296LL);
        else lua_pushliteral(L,"1");
        assert(lua_setupvalue(L,1,2));
        lua_pushvalue(L,1);
        lua_call(L,0,1);
        const char *expected[]={"a1","b2","c3","d"};
        assert(!strcmp(lua_tostring(L,-1),expected[i]));
        lua_pop(L,1);
    }
    /* Increasing the count exposes missing upvalues as nil, only
     * after prior reads succeed. A short read may instead hit EOF. */
    lua_pushinteger(L,2);
    assert(lua_setupvalue(L,1,2));
    lua_pushvalue(L,1);
    assert(lua_pcall(L,0,1,0)==LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L,-1),"bad argument #3 to '?' (string expected, got nil)"));
    lua_pop(L,1);
    lua_pushvalue(L,1);
    lua_call(L,0,LUA_MULTRET);
    assert(lua_gettop(L)==1);
    lua_pushinteger(L,1000001);
    assert(lua_setupvalue(L,1,2));
    lua_pushvalue(L,1);
    assert(lua_pcall(L,0,1,0)==LUA_ERRRUN);
    assert(!strcmp(lua_tostring(L,-1),"stack overflow (too many arguments)"));
    lua_pop(L,2);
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

typedef struct {
    lua_State *L;
    luaL_Stream *view;
    size_t written, reads, seeks;
    const char *external;
} NestedIO;

static void nested_api(NestedIO *state) {
    lua_State *L=state->L;
    int top=lua_gettop(L);
    assert(top>=1 && lua_touserdata(L,1)==state->view);
    assert(lua_getglobal(L,"stdio_tick")==LUA_TFUNCTION);
    assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
    assert(strstr(lua_tostring(L,-1),"stdio callback"));
    lua_pop(L,1);
    assert(lua_gettop(L)==top);
}

static ssize_t nested_write(void *cookie,const char *data,size_t length) {
    NestedIO *state=cookie;
    nested_api(state);
    assert(length==2051 && data[0]=='q' && data[2050]=='q');
    size_t stored=0;
    assert(lua_tolstring(state->L,2,&stored)==data && stored==length);
    if (state->external) assert(data==state->external && data[1024]==0);
    state->written+=length;
    return (ssize_t)length;
}

static ssize_t nested_read(void *cookie,char *data,size_t length) {
    NestedIO *state=cookie;
    nested_api(state);
    if (!length || state->reads) return 0;
    ++state->reads;
    data[0]='7';
    return 1;
}

static int nested_seek(void *cookie,off64_t *offset,int whence) {
    NestedIO *state=cookie;
    nested_api(state);
    ++state->seeks;
    if (whence==SEEK_CUR) *offset=0;
    return 0;
}

static int nested_close(lua_State *L) {
    luaL_Stream *view=luaL_checkudata(L,1,LUA_FILEHANDLE);
    assert(!fclose(view->f));
    view->f=NULL;
    lua_pushboolean(L,1);
    return 1;
}

/* At EOF the close decision and the file both come from the live
 * iterator cells. A stdio callback may change them during the read. */
static ssize_t change_owner(void *cookie,char *data,size_t length) {
    (void)data;
    (void)length;
    lua_State *L=cookie;
    int top=lua_gettop(L);
    assert(lua_getglobal(L,"owner")==LUA_TUSERDATA);
    lua_copy(L,-1,lua_upvalueindex(1));
    lua_pop(L,1);
    lua_pushboolean(L,1);
    lua_copy(L,-1,lua_upvalueindex(3));
    lua_pop(L,1);
    assert(lua_gettop(L)==top);
    return 0;
}

static void late_owner(lua_State *L) {
    luaL_Stream *view=lua_newuserdatauv(L,sizeof(*view),0);
    *view=(luaL_Stream){0};
    luaL_setmetatable(L,LUA_FILEHANDLE);
    view->f=fopencookie(L,"r",(cookie_io_functions_t){.read=change_owner});
    assert(view->f);
    view->closef=nested_close;
    lua_setglobal(L,"original");
    run(L,"owner=assert(io.tmpfile()); local it=original:lines('n'); "
          "assert(select('#',it())==0); assert(io.type(owner)=='closed file'); "
          "assert(io.type(original)=='file'); assert(original:close()); "
          "original=nil; owner=nil");
}

/* C streams can signal a failure without an accompanying errno. */
static ssize_t silent_read(void *cookie,char *data,size_t size) {
    (void)cookie;
    (void)data;
    (void)size;
    errno=0;
    return -1;
}

static ssize_t silent_write(void *cookie,const char *data,size_t size) {
    (void)cookie;
    (void)data;
    errno=0;
    return (ssize_t)(size/2);
}

static int silent_seek(void *cookie,off64_t *off,int whence) {
    (void)cookie;
    (void)off;
    (void)whence;
    errno=0;
    return -1;
}

static void silent_errors(lua_State *L) {
    const char *cases[]={"read(1)","read('n')","seek('set')","write('test')",
                         "write(string.rep('x',2050))"};
    for (int i=0;i<5;++i) {
        luaL_Stream *view=lua_newuserdatauv(L,sizeof(*view),0);
        *view=(luaL_Stream){0};
        luaL_setmetatable(L,LUA_FILEHANDLE);
        view->f=fopencookie(NULL,"w+",(cookie_io_functions_t){
            .read=silent_read,.write=silent_write,.seek=silent_seek
        });
        assert(view->f && !setvbuf(view->f,NULL,_IONBF,0));
        view->closef=nested_close;
        lua_setglobal(L,"silent");
        char code[96];
        snprintf(code,sizeof(code),"return silent:%s",cases[i]);
        int top=lua_gettop(L);
        run(L,code);
        assert(lua_gettop(L)==top+(i<3 ? 3 : 4));
        assert(lua_isnil(L,top+1));
        assert(!strcmp(lua_tostring(L,top+2),"(no extra info)"));
        assert(lua_isinteger(L,top+3) && lua_tointeger(L,top+3)==0);
        if (i>=3) assert(lua_tointeger(L,top+4)==(i==3 ? 2 : 1025));
        lua_settop(L,top);
        run(L,"assert(silent:close()); silent=nil");
    }
}

typedef struct {
    lua_State *L;
    int step;
    const char *payload;
} PrintIO;

static ssize_t print_write(void *cookie,const char *data,size_t length) {
    PrintIO *p=cookie;
    lua_State *L=p->L;
    int step=p->step++;
    assert(step<6);
    int top=step==5 ? 0 : step==3 ? 2 : 3;
    assert(lua_gettop(L)==top);
    if (step==2) {
        assert(length==2051 && data==p->payload && data[1024]==0);
    } else {
        assert(length==1 && *data=="A\t?\nD\n"[step]);
    }
    if (top==3) {
        size_t n;
        const char *s=lua_tolstring(L,-1,&n);
        if (step==1 || step==2) assert(n==2051 && s==p->payload);
        else assert(n==1 && *s==*data);
    }
    assert(lua_getglobal(L,"print_tick")==LUA_TFUNCTION);
    assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
    lua_pop(L,1);
    assert(lua_gettop(L)==top);
    return (ssize_t)length;
}

static void nested_print(lua_State *L) {
    static char payload[2052];
    memset(payload,'B',2051);
    payload[1024]=0;
    lua_pushexternalstring(L,payload,2051,NULL,NULL);
    lua_setglobal(L,"print_payload");
    PrintIO state={.L=L,.payload=payload};
    FILE *saved=stdout;
    FILE *cookie=fopencookie(&state,"w",(cookie_io_functions_t){.write=print_write});
    assert(cookie && !setvbuf(cookie,NULL,_IONBF,0));
    stdout=cookie;
    run(L,"local out=io.output(); local f=assert(io.tmpfile()); io.output(f); "
          "local ticks=0; function print_tick() ticks=ticks+1; collectgarbage(); error('tick') end; "
          "local good=setmetatable({},{__tostring=function() assert(ticks==1); "
          "local s=print_payload; print_payload=nil; return s end}); "
          "print('A',good); assert(ticks==4); "
          "local bad=setmetatable({},{__tostring=function() error('bad') end}); "
          "assert(not pcall(print,'D',bad)); assert(ticks==5); print(); assert(ticks==6); "
          "assert(io.write('z')); io.output(out); "
          "assert(f:seek('set')==0 and f:read('a')=='z' and f:close()); print_tick=nil");
    stdout=saved;
    assert(state.step==6 && !fclose(cookie));
}


typedef struct { lua_State *parent,*child; int step; } ChildIO;

static int capture_child(lua_State *L) {
    ChildIO *state=lua_touserdata(L,lua_upvalueindex(1));
    state->child=L;
    return 0;
}

static ssize_t observe_parent(void *cookie,const char *data,size_t n) {
    ChildIO *state=cookie;
    lua_State *L=state->child,*parent=state->parent;
    int step=state->step++;
    assert(step<6 && n==(step==1 ? 1100 : 1) && *data=="qxwWce"[step]);
    assert(L && L!=parent && lua_gettop(L)==3);
    int wrapped=step==2 || step==3 || step==5;
    int expected=step==4 ? 2 : step<2 || step==5;
    assert(lua_gettop(parent)==expected);
    if (wrapped) assert(lua_tothread(parent,lua_upvalueindex(1))==L);
    else {
        assert(lua_type(parent,lua_upvalueindex(1))==LUA_TNONE);
        assert(lua_tothread(parent,1)==L);
    }
    if (step==4) assert(lua_tointeger(parent,2)==42);
    if (step==5) assert(strstr(lua_tostring(parent,1),"oops"));
    lua_getglobal(L,"child_tick");
    assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(lua_gettop(parent)==expected && lua_gettop(L)==3);
    return (ssize_t)n;
}

static int wrap_value(lua_State *L,int index,int arg) {
    lua_pushvalue(L,index);
    lua_pushinteger(L,arg);
    assert(lua_pcall(L,1,1,0)==LUA_OK);
    int result=(int)luaL_checkinteger(L,-1);
    lua_pop(L,1);
    return result;
}

static void wrap_closures(lua_State *L) {
    int top=lua_gettop(L),first=top+1,second=top+2,alias=top+3;
    run(L,"local function f(x) return coroutine.yield(x+1)+2 end; "
          "local function g(x) return coroutine.yield(x+10)+20 end; "
          "return coroutine.wrap(f),coroutine.wrap(g)");
    lua_CFunction entry=lua_tocfunction(L,first);
    assert(entry && lua_iscfunction(L,first) && entry==lua_tocfunction(L,second));
    assert(!lua_rawequal(L,first,second));
    const char *name=lua_getupvalue(L,first,1);
    assert(name && !*name && lua_isthread(L,-1));
    lua_State *a=lua_tothread(L,-1);
    lua_pushcclosure(L,entry,1);
    assert(entry==lua_tocfunction(L,alias) && !lua_getupvalue(L,alias,2));
    void *cell=lua_upvalueid(L,first,1);
    assert(cell && cell!=lua_upvalueid(L,alias,1));
    /* Redirect the first closure before either thread has run. */
    assert(lua_getupvalue(L,second,1));
    lua_State *b=lua_tothread(L,-1);
    assert(a!=b && lua_setupvalue(L,first,1));
    assert(wrap_value(L,first,3)==13 && lua_status(b)==LUA_YIELD);
    assert(wrap_value(L,alias,4)==5 && lua_status(a)==LUA_YIELD);
    lua_gc(L,LUA_GCCOLLECT);
    /* Redirect a suspended closure and resume both from different aliases. */
    assert(lua_getupvalue(L,alias,1) && lua_tothread(L,-1)==a);
    assert(lua_setupvalue(L,first,1) && lua_upvalueid(L,first,1)==cell);
    assert(wrap_value(L,first,7)==9 && lua_status(a)==LUA_OK);
    assert(wrap_value(L,second,8)==28 && lua_status(b)==LUA_OK);
    lua_pushvalue(L,alias);
    assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
    assert(strstr(lua_tostring(L,-1),"dead coroutine"));
    lua_settop(L,top);
}


static void child_streams(lua_State *L) {
    ChildIO state={.parent=L};
    luaL_Stream *f=lua_newuserdatauv(L,sizeof(*f),0);
    *f=(luaL_Stream){0};
    luaL_setmetatable(L,LUA_FILEHANDLE);
    f->f=fopencookie(&state,"w",(cookie_io_functions_t){.write=observe_parent});
    assert(f->f && !setvbuf(f->f,NULL,_IONBF,0));
    f->closef=nested_close;
    lua_setglobal(L,"child_sink");
    lua_pushlightuserdata(L,&state);
    lua_pushcclosure(L,capture_child,1);
    lua_setglobal(L,"capture_child");
    run(L,"function child_tick() error('nested') end; "
          "local s=coroutine.create(function() capture_child(); child_sink:write('q'); "
          "coroutine.yield(); child_sink:write(string.rep('x',1100)) end); "
          "assert(coroutine.resume(s,42)); assert(coroutine.resume(s,17,33)); "
          "local w=coroutine.wrap(function() capture_child(); child_sink:write('w'); "
          "coroutine.yield(); child_sink:write('W') end); w(1); w(2,3); "
          "local function closer(c) return setmetatable({},{__close=function() "
          "child_sink:write(c) end}) end; "
          "s=coroutine.create(function() capture_child(); local t <close> = closer('c'); "
          "coroutine.yield() end); assert(coroutine.resume(s)); assert(coroutine.close(s,42)); "
          "w=coroutine.wrap(function() capture_child(); local t <close> = closer('e'); "
          "error('oops') end); assert(not pcall(w)); assert(child_sink:close()); "
          "capture_child=nil; child_tick=nil; child_sink=nil");
    assert(state.step==6);
}


static void nested_file(lua_State *L) {
    luaL_Stream *view=lua_newuserdatauv(L,sizeof(*view),0);
    *view=(luaL_Stream){0};
    luaL_setmetatable(L,LUA_FILEHANDLE);
    NestedIO state={.L=L,.view=view};
    cookie_io_functions_t callbacks={
        .read=nested_read,.write=nested_write,.seek=nested_seek
    };
    view->f=fopencookie(&state,"w+",callbacks);
    assert(view->f && !setvbuf(view->f,NULL,_IONBF,0));
    view->closef=nested_close;
    lua_setglobal(L,"nested");
    run(L,"ticks=0; function stdio_tick() ticks=ticks+1; "
          "if ticks==1 then collectgarbage() end; error('stdio callback') end; "
          "assert(nested:write(string.rep('q',2051))); assert(nested:seek('set')==0); "
          "assert(nested:read('n')==7); assert(nested:close()); assert(ticks>=3)");
    assert(state.written==2051 && state.reads==1 && state.seeks>=1);
}

static void nested_standard(lua_State *L) {
    NestedIO state={.L=L};
    cookie_io_functions_t callbacks={
        .read=nested_read,.write=nested_write,.seek=nested_seek
    };
    FILE *saved=stdout;
    FILE *cookie=fopencookie(&state,"w+",callbacks);
    assert(cookie && !setvbuf(cookie,NULL,_IONBF,0));
    stdout=cookie;
    assert(luaopen_io(L)==1);
    stdout=saved;
    lua_getfield(L,-1,"stdout");
    state.view=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    lua_setglobal(L,"captured");
    lua_pop(L,1);
    assert(luaopen_io(L)==1);
    lua_pop(L,1);
    static char payload[2052];
    memset(payload,'q',2051);
    payload[1024]=0;
    state.external=payload;
    lua_pushexternalstring(L,payload,2051,NULL,NULL);
    lua_setglobal(L,"write_payload");
    run(L,"ticks=0; assert(captured:write(write_payload)); write_payload=nil; "
          "assert(captured:seek('set')==0); assert(captured:read('n')==7); "
          "assert(ticks>=3); captured=nil; collectgarbage()");
    assert(state.written==2051 && state.reads==1 && state.seeks>=1);
    assert(!fclose(cookie));
}

typedef struct {
    lua_State *L;
    luaL_Stream *view;
    int mode, position, writes;
    void *box;
} InspectIO;

static ssize_t inspect_write(void *cookie,const char *data,size_t length) {
    InspectIO *state=cookie;
    lua_State *L=state->L;
    assert(lua_gettop(L)==2);
    assert(!strcmp(lua_tostring(L,1),"q") && lua_touserdata(L,2)==state->view);
    assert(length==1 && *data=='q');
    state->writes++;
    return 1;
}

static ssize_t inspect_read(void *cookie,char *data,size_t length) {
    InspectIO *state=cookie;
    lua_State *L=state->L;
    if (state->mode>=3) {
        int pos=state->position;
        if (pos==0 || pos==1024 || pos==2048) {
            assert(lua_gettop(L)==3 && lua_touserdata(L,2)==state->view);
            if (state->mode==4 && !pos) {
                assert(lua_type(L,-1)==LUA_TLIGHTUSERDATA);
            } else {
                assert(lua_type(L,-1)==LUA_TUSERDATA);
                assert(lua_rawlen(L,-1)==sizeof(void *)+sizeof(size_t));
                void *box=lua_touserdata(L,-1);
                if (!state->box) {
                    state->box=box;
                    assert(lua_getmetatable(L,-1));
                    luaL_getmetatable(L,"_UBOX*");
                    assert(lua_rawequal(L,-1,-2));
                    lua_pop(L,2);
                    lua_pushvalue(L,-1);
                    lua_setglobal(L,"readbox");
                }
                assert(state->box==box);
                void *data;
                size_t capacity;
                memcpy(&data,box,sizeof(data));
                memcpy(&capacity,(char *)box+sizeof(data),sizeof(capacity));
                assert(data && capacity>(size_t)pos);
                if (pos) assert(((char *)data)[pos-1]=='x');
                lua_gc(L,LUA_GCCOLLECT);
                assert(lua_touserdata(L,-1)==box);
            }
        }
        if (!length || pos>=2050) return 0;
        *data='x';
        state->position++;
        return 1;
    }
    if (state->mode==2) {
        int top=lua_gettop(L);
        assert(top==(state->position ? 5 : 4));
        assert(lua_type(L,-1)==LUA_TLIGHTUSERDATA);
        luaL_Buffer *buffer=lua_touserdata(L,-1);
        assert(buffer && buffer->L==L && buffer->b==buffer->init.b);
        assert(buffer->size==LUAL_BUFFERSIZE && !buffer->n);
        assert(lua_touserdata(L,3)==state->view);
        if (state->position) assert(!strcmp(lua_tostring(L,4),"x"));
        lua_pushlightuserdata(L,buffer);
        assert(lua_rawequal(L,-1,-2));
        lua_pop(L,1);
        lua_getglobal(L,"stdio_tick");
        assert(lua_pcall(L,0,0,0)==LUA_ERRRUN);
        lua_pop(L,1);
        assert(lua_gettop(L)==top && lua_touserdata(L,-1)==buffer);
        if (!length || state->position>=3) return 0;
        *data="xy\n"[state->position++];
        return 1;
    }
    if (state->mode==0) {
        assert(lua_gettop(L)==(state->position<2 ? 3 : 4));
        assert(!strcmp(lua_tostring(L,1),"n") && !strcmp(lua_tostring(L,2),"n"));
        assert(lua_touserdata(L,3)==state->view);
        if (state->position>=2) assert(lua_tointeger(L,4)==7);
    } else {
        assert(lua_gettop(L)==2 && !strcmp(lua_tostring(L,1),"control"));
        assert(!strcmp(lua_tostring(L,2),"n"));
        assert(lua_touserdata(L,lua_upvalueindex(1))==state->view);
    }
    if (!length || state->position>=5) return 0;
    *data="7 8 9"[state->position++];
    return 1;
}

static void inspect_io(lua_State *L) {
    InspectIO state={.L=L};
    FILE *in=stdin,*out=stdout;
    FILE *cookie=fopencookie(&state,"w+",(cookie_io_functions_t){
        .read=inspect_read, .write=inspect_write
    });
    assert(cookie && !setvbuf(cookie,NULL,_IONBF,0));
    stdin=stdout=cookie;
    assert(luaopen_io(L)==1);
    stdin=in;
    stdout=out;
    lua_getfield(L,-1,"stdout");
    state.view=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    lua_pop(L,1);
    run(L,"assert(io.write('q') and io.flush())");
    assert(state.writes==1);
    lua_getfield(L,-1,"stdin");
    state.view=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    lua_pop(L,2);
    run(L,"local a,b=io.read('n','n'); assert(a==7 and b==8)");
    state.mode=1;
    run(L,"local iter=io.input():lines('n'); assert(iter('control')==9)");
    assert(state.position==5);
    state.mode=2;
    state.position=0;
    run(L,"local a,b=io.read(1,'l'); assert(a=='x' and b=='y')");
    assert(state.position==3);
    for (state.mode=3;state.mode<=4;++state.mode) {
        state.position=0;
        state.box=NULL;
        run(L,state.mode==3 ? "assert(io.read(2050)==string.rep('x',2050))" :
                             "assert(io.read('a')==string.rep('x',2050))");
        assert(state.position==2050 && state.box);
        lua_getglobal(L,"readbox");
        assert(lua_touserdata(L,-1)==state.box);
        void *data;
        size_t size;
        memcpy(&data,state.box,sizeof(data));
        memcpy(&size,(char *)state.box+sizeof(data),sizeof(size));
        assert(!data && !size);
        lua_pop(L,1);
        run(L,"readbox=nil; collectgarbage(); collectgarbage()");
    }
    /* The active coroutine can be different from the C caller. */
    run(L,"sub=coroutine.create(function() "
          "local a,b=io.read(1,'l'); assert(a=='x' and b=='y'); "
          "coroutine.yield(); "
          "assert(io.read(2050)==string.rep('x',2050)) end)");
    lua_getglobal(L,"sub");
    state.L=lua_tothread(L,-1);
    assert(state.L && state.L!=L);
    lua_pop(L,1);
    state.mode=2;
    state.position=0;
    run(L,"assert(coroutine.resume(sub))");
    assert(state.position==3);
    state.mode=3;
    state.position=0;
    state.box=NULL;
    run(L,"assert(coroutine.resume(sub)); sub=nil");
    assert(state.position==2050 && state.box);
    run(L,"readbox=nil; collectgarbage()");
    assert(luaopen_io(L)==1);
    lua_pop(L,1);
    assert(!fclose(cookie));
}

static ssize_t short_write(void *cookie,const char *data,size_t length) {
    size_t *room=cookie;
    (void)data;
    if (length>*room) {
        length=*room;
        errno=ENOSPC;
    }
    *room-=length;
    return (ssize_t)length;
}

static void write_failures(lua_State *L) {
    /* Lua writes each argument before converting the next one. */
    run(L,"local f=assert(io.tmpfile()); assert(not pcall(f.write,f,'first',{})); "
          "assert(f:seek('set')==0 and f:read('a')=='first'); assert(f:close())");
    size_t room=1031;
    CallerStream *s=lua_newuserdatauv(L,sizeof(*s),0);
    *s=(CallerStream){0};
    luaL_setmetatable(L,LUA_FILEHANDLE);
    s->file.f=fopencookie(&room,"w",(cookie_io_functions_t){.write=short_write});
    assert(s->file.f && !setvbuf(s->file.f,NULL,_IONBF,0));
    s->file.closef=close_caller_file;
    lua_setglobal(L,"sink");
    run(L,"local ok,msg,n,count=sink:write('ab',23,string.rep('x',2050),{}); "
          "assert(not ok and count==1031); return msg,n");
    assert(!room && lua_tointeger(L,-1)==ENOSPC);
    assert(!strcmp(lua_tostring(L,-2),strerror(ENOSPC)));
    lua_pop(L,2);
    run(L,"assert(sink:close())");
    assert(closes==5);

    int backup=dup(STDOUT_FILENO), descriptors[2];
    assert(backup>=0 && !pipe(descriptors) && !fflush(stdout));
    assert(!setvbuf(stdout,NULL,_IONBF,0));
    assert(dup2(descriptors[0],STDOUT_FILENO)==STDOUT_FILENO);
    close(descriptors[0]);
    close(descriptors[1]);
    run(L,"local ok,msg,n,count=io.stdout:write('x'); "
          "assert(not ok and count==0); return msg,n");
    assert(dup2(backup,STDOUT_FILENO)==STDOUT_FILENO);
    close(backup);
    clearerr(stdout);
    assert(lua_tointeger(L,-1)==EBADF && !strcmp(lua_tostring(L,-2),strerror(EBADF)));
    lua_pop(L,2);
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

static int detach_wrapper(lua_State *L) {
    luaL_Stream *alias=luaL_checkudata(L,1,LUA_FILEHANDLE);
    assert(alias->f && !alias->closef);
    alias->f=NULL;
    lua_pushboolean(L,1);
    return 1;
}

static void shared_file(lua_State *L) {
    int base=lua_gettop(L);
    run(L,"shared_path=os.tmpname(); return assert(io.open(shared_path,'w+b'))");
    luaL_Stream *original=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    luaL_Stream *alias=lua_newuserdatauv(L,sizeof(*alias),1);
    *alias=(luaL_Stream){original->f,detach_wrapper};
    luaL_setmetatable(L,LUA_FILEHANDLE);
    lua_pushvalue(L,-2);
    assert(lua_setiuservalue(L,-2,1));
    lua_setglobal(L,"wrapper");
    lua_pop(L,1);
    run(L,"collectgarbage(); assert(io.type(wrapper)=='file'); "
          "assert(wrapper:write('one\\n',string.rep('z',1025))); "
          "assert(wrapper:seek('set')==0); assert(wrapper:lines()()=='one'); "
          "assert(wrapper:read(3)=='zzz'); assert(wrapper:seek('end',-1)==1028)");
    assert(getc(original->f)=='z');
    run(L,"assert(wrapper:seek()==1029 and wrapper:close()); "
          "assert(io.type(wrapper)=='closed file')");
    lua_getglobal(L,"wrapper");
    assert(lua_getiuservalue(L,-1,1)==LUA_TUSERDATA);
    lua_setglobal(L,"original");
    lua_pop(L,1);
    run(L,"wrapper=nil; collectgarbage(); assert(original:seek('set')==0); "
          "assert(original:read(3)=='one'); assert(original:close()); "
          "assert(os.remove(shared_path)); original=nil; shared_path=nil");
    assert(lua_gettop(L)==base);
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

#ifdef __GLIBC__
/* Bind the standard file wrappers to update streams before opening IO. */
static void redirected_streams(void) {
    FILE *in=stdin,*out=stdout,*err=stderr;
    stdin=tmpfile();
    stdout=tmpfile();
    stderr=tmpfile();
    assert(stdin && stdout && stderr);
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    FILE *bound_in=stdin,*bound_out=stdout,*bound_err=stderr;
    stdin=in;
    stdout=out;
    stderr=err;
    assert(luaopen_io(L)==1);
    lua_setglobal(L,"second");
    run(L,"assert(io.stdin~=second.stdin and io.input()==second.stdin); "
          "assert(io.stdout~=second.stdout and io.output()==second.stdout); "
          "assert(io.stdout:setvbuf('line')); "
          "assert(io.stdin:write('in',42) and io.stdin:flush()); "
          "assert(io.stdin:seek('set')==0 and io.stdin:read(2)=='in'); "
          "assert(io.stdout:write('13 hello\\n') and io.stdout:seek('set')==0); "
          "assert(io.stdout:read('n')==13 and io.stdout:lines()()==' hello'); "
          "assert(io.stderr:write('err') and io.stderr:seek('set')==0); "
          "assert(io.stderr:read('a')=='err')");
    assert(__flbf(bound_out));
    rewind(bound_in);
    char text[4];
    assert(fread(text,1,4,bound_in)==4 && !memcmp(text,"in42",4));
    lua_close(L);
    assert(!fclose(bound_in) && !fclose(bound_out) && !fclose(bound_err));
}
#endif

int main(int argc,char **argv) {
#ifdef __GLIBC__
    redirected_streams();
#endif
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    if (argc==2 && !strcmp(argv[1],"limits")) {
        descriptor_limits(L);
        lua_close(L);
        return 0;
    }
    run(L,"local ok,msg,code,count=io.stdin:write('x'); "
          "assert(not ok and count==0); return msg,code");
    assert(lua_tointeger(L,-1)==EBADF && !strcmp(lua_tostring(L,-2),strerror(EBADF)));
    lua_pop(L,2);
    clearerr(stdin);
    run(L,"local ok,msg,code=io.stdout:read(1); assert(not ok); return msg,code");
    assert(lua_tointeger(L,-1)==EBADF && !strcmp(lua_tostring(L,-2),strerror(EBADF)));
    lua_pop(L,2);
    clearerr(stdout);
    numeric_lookahead(L);
    invalid_arguments(L);
    /* resume reports the child's site without adding the wrapper site. */
    run(L,"assert(load([[local parent=coroutine.running()\n"
          "local child=coroutine.create(function()\n"
          "  coroutine.close(parent)\n"
          "end)\n"
          "local ok,why=coroutine.resume(child)\n"
          "assert(not ok and why=='parent:3: cannot close a normal coroutine',why)"
          "]],'=parent'))()");
    direction_errors(L);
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
    line_quota(L);
    caller_files(L);
    descriptor_lifetimes(L);
    virtual_streams(L);
    shared_file(L);
    run(L,"assert(io.stdin:seek('set',1)==1 and io.stdin:read(1)==' '); "
          "assert(io.stdin:seek('cur',-2)==0 and io.stdin:flush())");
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
    run(L,"assert(io.stdin:seek('set')==0 and io.stdin:read(1)=='!'); "
          "local f=assert(io.tmpfile()); local ok,msg,code=f:seek('set',-1); "
          "assert(not ok and f:close()); return msg,code");
    assert(lua_tointeger(L,-1)==EINVAL && !strcmp(lua_tostring(L,-2),strerror(EINVAL)));
    lua_pop(L,2);
    int descriptors[2];
    assert(pipe(descriptors)==0 && fflush(stdin)==0);
    assert(dup2(descriptors[0],STDIN_FILENO)==STDIN_FILENO);
    close(descriptors[0]);
    close(descriptors[1]);
    run(L,"local ok,msg,code=io.stdin:seek('set'); assert(not ok); return msg,code");
    assert(lua_tointeger(L,-1)==ESPIPE && !strcmp(lua_tostring(L,-2),strerror(ESPIPE)));
    lua_pop(L,2);
    late_owner(L);
    silent_errors(L);
    wrap_closures(L);
    child_streams(L);
    nested_print(L);
    nested_file(L);
    nested_standard(L);
    inspect_io(L);
    write_failures(L);
    caller_file(L,4);
    lua_close(L);
    assert(closes==6);
    puts(" streams ok");
    return 0;
}
