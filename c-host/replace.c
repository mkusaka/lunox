/* Linked only once, against the official shared library. */
#define _GNU_SOURCE
#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static lua_CFunction open_module;
static _Thread_local int cookie;
static int inspect(lua_State *L) {
    assert(lua_touserdata(L,lua_upvalueindex(1))==&cookie);
    lua_pushinteger(L,++cookie);
    return 1;
}
static void *client(void *arg) {
    (void)arg;
    for (int i=0;i<8;i++) {
        lua_State *L=luaL_newstate();
        assert(L);
        int *v=lua_getextraspace(L);
        *v=1234;
        luaL_openlibs(L);
        lua_State *T=lua_newthread(L);
        assert(T && *(int *)lua_getextraspace(T)==1234);
        lua_pop(L,1);
        luaL_requiref(L,"increment",open_module,1);
        lua_pop(L,1);
        lua_pushlightuserdata(L,&cookie);
        lua_pushcclosure(L,inspect,1);
        lua_setglobal(L,"inspect");
        assert(luaL_dostring(L,"return require('increment')(40),inspect()")==LUA_OK);
        assert(lua_tointeger(L,1)==42 && lua_tointeger(L,2)==i+1);
        // A worker process would leave a waitable child in this host.
        errno=0;
        assert(waitpid(-1,NULL,WNOHANG)==-1 && errno==ECHILD);
        lua_close(L);
    }
    return NULL;
}

int main(int argc,char **argv) {
    assert(argc==3);
    Dl_info info;
    assert(dladdr((void *)lua_newstate,&info) && strstr(info.dli_fname,argv[2]));
    void *module=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
    assert(module);
    open_module=(lua_CFunction)dlsym(module,"luaopen_increment");
    assert(open_module);
    // Exercise lengths beyond the former process protocol limit.
    lua_State *L=luaL_newstate();
    assert(L);
    size_t length=(1u<<24)+1;
    luaL_Buffer b;
    char *p=luaL_buffinitsize(L,&b,length);
    memset(p,0,length);
    p[0]='a';
    p[length-1]='b';
    luaL_pushresultsize(&b,length);
    size_t size=0;
    const char *s=lua_tolstring(L,-1,&size);
    assert(size==length && s[0]=='a' && !s[1] && s[size-1]=='b');
    static const char binary[]={'s','\0','t'};
    const char *short_string=lua_pushlstring(L,binary,sizeof(binary));
    assert(lua_checkstack(L,1024));
    for (int i=0;i<1024;++i) lua_pushinteger(L,i);
    lua_gc(L,LUA_GCCOLLECT);
    assert(s[0]=='a' && !s[1] && s[length-1]=='b' && !s[length]);
    assert(!memcmp(short_string,binary,sizeof(binary)) && !short_string[sizeof(binary)]);
    assert(lua_tolstring(L,1,&size)==s && size==length);
    assert(lua_tolstring(L,2,&size)==short_string && size==sizeof(binary));
    lua_close(L);
    pthread_t threads[4];
    for(int i=0;i<4;i++) assert(!pthread_create(&threads[i],NULL,client,NULL));
    for(int i=0;i<4;i++) assert(!pthread_join(threads[i],NULL));
    assert(!dlclose(module));
    puts("same executable and plugin, 32 states, no children");
}
