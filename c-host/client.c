/* Optional Linux host adapter. Build against unmodified Lua 5.5 headers.
 * Only the client owns host pointers and executes C callbacks. */
#define _GNU_SOURCE
#include <errno.h>
#include <setjmp.h>
#include <spawn.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

#if LUA_VERSION_NUM != 505 || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "Requires Lua 5.5 and little endian"
#endif
_Static_assert(sizeof(lua_Number)==8 && sizeof(lua_Integer)==8,"64-bit Lua required");

typedef struct Buffer {
    struct Buffer *next;
    size_t len;
    char bytes[];
} Buffer;

struct lua_State {
    int fd;
    pid_t child;
    lua_CFunction panic;
    lua_CFunction *callbacks;
    void **pointers;
    size_t npointers;
    size_t count;
    jmp_buf *handler;
    Buffer *strings[256];
    size_t length;
    const char *data;
};

static int transfer(int fd, void *buf, size_t len, int writing) {
    unsigned char *p = buf;
    while (len) {
        ssize_t n = writing ? send(fd,p,len,MSG_NOSIGNAL) : recv(fd,p,len,0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return 0;
        len -= n;
        p += n;
    }
    return 1;
}

static void release(lua_State *L) {
    close(L->fd);
    while (waitpid(L->child,NULL,0) < 0 && errno == EINTR) {}
    for (size_t i=0;i<256;i++) {
        while (L->strings[i]) {
            Buffer *next = L->strings[i]->next;
            free(L->strings[i]);
            L->strings[i] = next;
        }
    }
    free(L->callbacks);
    free(L->pointers);
    free(L);
}

static void invoke(lua_State *L, int64_t handle) {
    if (handle <= 0 || (uint64_t)handle > L->count) abort();
    jmp_buf scope;
    jmp_buf *previous = L->handler;
    L->handler = &scope;
    volatile int result = -1;
    if (setjmp(scope) == 0) result = L->callbacks[handle-1](L);
    L->handler = previous;
    unsigned char header[40] = "finish";
    int64_t value = result;
    memcpy(header+16,&value,8);
    if (!transfer(L->fd,header,sizeof(header),1)) abort();
}

static int64_t request(lua_State *L, const char *op, int64_t a, int64_t b,
                       const char *data, size_t len) {
    unsigned char header[40] = {0};
    if (len > (16u<<20) || strlen(op) >= 16) abort();
    memcpy(header,op,strlen(op));
    int64_t words[] = {a,b,(int64_t)len};
    memcpy(header+16,words,sizeof(words));
    if (!transfer(L->fd,header,sizeof(header),1) ||
        !transfer(L->fd,(void *)data,len,1)) abort();
    for (;;) {
        if (!transfer(L->fd,words,sizeof(words),0)) abort();
        int64_t status = words[0], value = words[1], n = words[2];
        if (n < 0 || n > (16<<20)) abort();
        if (status == 100) { invoke(L,value); continue; }
        L->length = n;
        L->data = "";
        if (n==1 && (!strcmp(op,"tonum") || !strcmp(op,"toint"))) {
            char valid;
            if (!transfer(L->fd,&valid,1,0) || valid!=1) abort();
            return value;
        }
        if (n) {
            Buffer *buf = malloc(sizeof(*buf)+(size_t)n+1);
            if (!buf || !transfer(L->fd,buf->bytes,n,0)) abort();
            buf->bytes[n] = 0;
            if (status == 101) {
                fwrite(buf->bytes,1,n,stdout);
                free(buf);
                continue;
            }
            /* Retain one stable buffer per distinct byte sequence. */
            unsigned bucket=0;
            for (int64_t i=0;i<n;i++) bucket=bucket*33u+(unsigned char)buf->bytes[i];
            bucket%=256;
            Buffer *it=L->strings[bucket];
            while (it && (it->len!=(size_t)n || memcmp(it->bytes,buf->bytes,n))) it=it->next;
            if (it) {
                free(buf);
                L->data=it->bytes;
            } else {
                buf->len=n;
                buf->next=L->strings[bucket];
                L->strings[bucket]=buf;
                L->data=buf->bytes;
            }
        }
        if (status != 0) lua_error(L);
        return value;
    }
}

#define R(op,a,b) request(L,op,a,b,NULL,0)

lua_State *luaL_newstate(void) {
    const char *path = getenv("LUNOX_WORKER");
    if (!path || path[0] != '/') return NULL;
    lua_State *L = calloc(1,sizeof(*L));
    if (!L) return NULL;
    int pair[2];
    if (socketpair(AF_UNIX,SOCK_STREAM|SOCK_CLOEXEC,0,pair)) { free(L); return NULL; }
    posix_spawn_file_actions_t act;
    if (pair[0] <= STDERR_FILENO || posix_spawn_file_actions_init(&act)) goto fail;
    char *args[] = {(char *)path,NULL};
    int error = posix_spawn_file_actions_adddup2(&act,pair[1],0) ||
                posix_spawn_file_actions_adddup2(&act,pair[1],1) ||
                posix_spawn_file_actions_addclosefrom_np(&act,3) ||
                posix_spawn(&L->child,path,&act,NULL,args,environ);
    posix_spawn_file_actions_destroy(&act);
    if (!error) {
        close(pair[1]);
        L->fd = pair[0];
        return L;
    }
fail:
    close(pair[0]); close(pair[1]); free(L);
    return NULL;
}

void lua_close(lua_State *L) { R("finish",0,0); release(L); }
void luaL_openselectedlibs(lua_State *L,int load,int preload) {
    if (load != ~0 || preload) { lua_pushliteral(L,"unsupported library selection"); lua_error(L); }
    R("open",0,0);
}
lua_Number lua_version(lua_State *L) { (void)L; return LUA_VERSION_NUM; }
void luaL_checkversion_(lua_State *L,lua_Number v,size_t size) {
    if (v!=lua_version(L) || size!=LUAL_NUMSIZES) { lua_pushliteral(L,"ABI mismatch"); lua_error(L); }
}
int lua_gettop(lua_State *L) { return R("top",0,0); }
void lua_settop(lua_State *L,int i) { R("resize",i,0); }
int lua_absindex(lua_State *L,int i) { return i>0 || i<=LUA_REGISTRYINDEX ? i : lua_gettop(L)+i+1; }
int lua_checkstack(lua_State *L,int n) { return n>=0 && n<=1000000-lua_gettop(L); }
void lua_rotate(lua_State *L,int i,int n) { R("rotate",i,n); }
void lua_copy(lua_State *L,int a,int b) { R("copy",a,b); }
void lua_pushvalue(lua_State *L,int i) {
    i=lua_absindex(L,i); lua_pushnil(L); lua_copy(L,i,-1);
}
int lua_type(lua_State *L,int i) { return R("type",i,0); }
const char *lua_typename(lua_State *L,int t) {
    (void)L;
    static const char *const names[]={"nil","boolean","userdata","number","string","table","function","userdata","thread"};
    return t>=0 && t<LUA_NUMTYPES ? names[t] : "no value";
}
int lua_isinteger(lua_State *L,int i) { return R("integer",i,0); }
int lua_isstring(lua_State *L,int i) { int t=lua_type(L,i); return t==LUA_TNUMBER||t==LUA_TSTRING; }
int lua_isuserdata(lua_State *L,int i) { int t=lua_type(L,i); return t==LUA_TUSERDATA||t==LUA_TLIGHTUSERDATA; }
int lua_isnumber(lua_State *L,int i) { int ok; lua_tonumberx(L,i,&ok); return ok; }
int lua_toboolean(lua_State *L,int i) { return R("truth",i,0); }
lua_Integer lua_tointegerx(lua_State *L,int i,int *ok) {
    int64_t n=R("toint",i,0);
    if(ok) *ok=L->length!=0;
    return n;
}
lua_Number lua_tonumberx(lua_State *L,int i,int *ok) {
    int64_t bits=R("tonum",i,0);
    if(ok) *ok=L->length!=0;
    double n; memcpy(&n,&bits,8); return n;
}
const char *lua_tolstring(lua_State *L,int i,size_t *len) {
    int ok=R("tostring",i,0);
    if(len) *len=L->length;
    return ok ? L->data : NULL;
}
lua_Unsigned lua_rawlen(lua_State *L,int i) { return R("rawlen",i,0); }
void lua_pushnil(lua_State *L) { R("push",0,0); }
void lua_pushboolean(lua_State *L,int n) { R("push",1,!!n); }
void lua_pushinteger(lua_State *L,lua_Integer n) { R("push",3,n); }
void lua_pushnumber(lua_State *L,lua_Number n) {
    int64_t bits; memcpy(&bits,&n,8); R("push",5,bits);
}
const char *lua_pushlstring(lua_State *L,const char *s,size_t n) {
    request(L,"push",4,0,s,n);
    return lua_tostring(L,-1);
}
const char *lua_pushstring(lua_State *L,const char *s) {
    if (!s) { lua_pushnil(L); return NULL; }
    return lua_pushlstring(L,s,strlen(s));
}
void lua_pushcclosure(lua_State *L,lua_CFunction fn,int n) {
    size_t i=0;
    while (i<L->count && L->callbacks[i]!=fn) ++i;
    if (i==L->count) {
        if (i>=SIZE_MAX/sizeof(fn)) abort();
        lua_CFunction *p=realloc(L->callbacks,(i+1)*sizeof(fn));
        if (!p) abort();
        L->callbacks=p; p[L->count++]=fn;
    }
    R("closure",i+1,n);
}
lua_CFunction lua_tocfunction(lua_State *L,int i) {
    size_t h=R("cfunc",i,0);
    return h && h<=L->count ? L->callbacks[h-1] : NULL;
}
int lua_iscfunction(lua_State *L,int i) { return R("isc",i,0); }
int lua_getglobal(lua_State *L,const char *k) { request(L,"push",4,0,k,strlen(k)); return R("get",0,0); }
void lua_setglobal(lua_State *L,const char *k) { request(L,"push",4,0,k,strlen(k));lua_insert(L,-2);R("set",0,0); }
int lua_gettable(lua_State *L,int i) { return R("get",i,0); }
int lua_rawget(lua_State *L,int i) { return R("rawget",i,0); }
void lua_settable(lua_State *L,int i) { R("set",i,0); }
void lua_rawset(lua_State *L,int i) { R("rawset",i,0); }
int lua_getfield(lua_State *L,int i,const char *k) {
    i=lua_absindex(L,i);request(L,"push",4,0,k,strlen(k));return lua_gettable(L,i);
}
void lua_setfield(lua_State *L,int i,const char *k) {
    i=lua_absindex(L,i);request(L,"push",4,0,k,strlen(k));lua_insert(L,-2);lua_settable(L,i);
}
int lua_geti(lua_State *L,int i,lua_Integer k) {
    i=lua_absindex(L,i);lua_pushinteger(L,k);return lua_gettable(L,i);
}
int lua_rawgeti(lua_State *L,int i,lua_Integer k) {
    i=lua_absindex(L,i);lua_pushinteger(L,k);return lua_rawget(L,i);
}
void lua_seti(lua_State *L,int i,lua_Integer k) {
    i=lua_absindex(L,i);lua_pushinteger(L,k);lua_insert(L,-2);lua_settable(L,i);
}
void lua_rawseti(lua_State *L,int i,lua_Integer k) {
    i=lua_absindex(L,i);lua_pushinteger(L,k);lua_insert(L,-2);lua_rawset(L,i);
}
void lua_createtable(lua_State *L,int narr,int nrec) { (void)narr;(void)nrec;R("push",6,0); }
int lua_getmetatable(lua_State *L,int i) { return R("getmt",i,0); }
int lua_setmetatable(lua_State *L,int i) { return R("setmt",i,0); }
int lua_next(lua_State *L,int i) { return R("next",i,0); }
int lua_rawequal(lua_State *L,int a,int b) { return R("equal",a,b); }
int lua_compare(lua_State *L,int a,int b,int op) { return R(op==LUA_OPEQ?"eq":op==LUA_OPLT?"lt":"le",a,b); }
void lua_arith(lua_State *L,int op) { R("arith",op,0); }
void lua_concat(lua_State *L,int n) { R("concat",n,0); }
void lua_len(lua_State *L,int i) { R("len",i,0); }
int luaL_ref(lua_State *L,int i) { return R("ref",i,0); }
void luaL_unref(lua_State *L,int i,int n) { if(n>=0) R("unref",i,n); }
int lua_gc(lua_State *L,int op,...) {
    size_t n=0;
    if(op==LUA_GCSTEP) { va_list ap; va_start(ap,op); n=va_arg(ap,size_t); va_end(ap); }
    if(op<0||op>LUA_GCISRUNNING) return -1;
    return R("gc",op,n);
}
int luaL_loadbufferx(lua_State *L,const char *s,size_t n,const char *name,const char *mode) {
    lua_pushstring(L,name);lua_pushstring(L,mode);return request(L,"load",0,0,s,n);
}
int luaL_loadstring(lua_State *L,const char *s) { return luaL_loadbuffer(L,s,strlen(s),s); }
int lua_dump(lua_State *L,lua_Writer write,void *ud,int strip) {
    int top=lua_gettop(L);
    if (R("dump",strip,0)) return 1;
    int rc=write(L,L->data,L->length,ud);
    if (!rc) rc=write(L,NULL,0,ud);
    lua_settop(L,top);
    return rc;
}
int lua_pcallk(lua_State *L,int nargs,int results,int err,lua_KContext ctx,lua_KFunction k) {
    (void)ctx;
    if(k) { lua_pushliteral(L,"yieldable client call unsupported"); lua_error(L); }
    if(err) lua_pushvalue(L,err); else lua_pushnil(L);
    return R("pcall",nargs,results);
}
void lua_callk(lua_State *L,int nargs,int results,lua_KContext ctx,lua_KFunction k) {
    if(lua_pcallk(L,nargs,results,0,ctx,k)) lua_error(L);
}
lua_CFunction lua_atpanic(lua_State *L,lua_CFunction fn) {
    lua_CFunction old=L->panic; L->panic=fn; return old;
}
int lua_error(lua_State *L) {
    if(L->handler) longjmp(*L->handler,1);
    if(L->panic) L->panic(L);
    abort();
}
void luaL_checktype(lua_State *L,int i,int t) {
    if(lua_type(L,i)!=t) { lua_pushliteral(L,"unexpected argument type"); lua_error(L); }
}
lua_Integer luaL_checkinteger(lua_State *L,int i) {
    int ok; lua_Integer n=lua_tointegerx(L,i,&ok);
    if(!ok) { lua_pushliteral(L,"integer expected"); lua_error(L); }
    return n;
}
lua_Number luaL_checknumber(lua_State *L,int i) {
    int ok; lua_Number n=lua_tonumberx(L,i,&ok);
    if(!ok) { lua_pushliteral(L,"number expected"); lua_error(L); }
    return n;
}
const char *luaL_checklstring(lua_State *L,int i,size_t *n) {
    const char *s=lua_tolstring(L,i,n);
    if(!s) { lua_pushliteral(L,"string expected"); lua_error(L); }
    return s;
}

/* Pointer identity stays in this address space. */
void lua_pushlightuserdata(lua_State *L,void *p) {
    size_t i=0;
    while(i<L->npointers && L->pointers[i]!=p) ++i;
    if(i==L->npointers) {
        if(i>=SIZE_MAX/sizeof(p)) abort();
        void **ptrs=realloc(L->pointers,(i+1)*sizeof(p));
        if (!ptrs) abort();
        L->pointers=ptrs; ptrs[L->npointers++]=p;
    }
    R("push",2,i+1);
}
void *lua_touserdata(lua_State *L,int i) {
    size_t h=R("ptr",i,0);
    return h && h<=L->npointers ? L->pointers[h-1] : NULL;
}
int lua_rawgetp(lua_State *L,int i,const void *key) {
    i=lua_absindex(L,i); lua_pushlightuserdata(L,(void*)key); return lua_rawget(L,i);
}
void lua_rawsetp(lua_State *L,int i,const void *key) {
    i=lua_absindex(L,i); lua_pushlightuserdata(L,(void*)key);lua_insert(L,-2);lua_rawset(L,i);
}
lua_Integer luaL_len(lua_State *L,int i) {
    lua_len(L,i);lua_Integer n=luaL_checkinteger(L,-1);lua_pop(L,1);return n;
}
void luaL_setfuncs(lua_State *L,const luaL_Reg *f,int n) {
    for (; f->name; ++f) {
        if (f->func) {
            for (int i=0;i<n;i++) lua_pushvalue(L,-n);
            lua_pushcclosure(L,f->func,n);
        } else lua_pushboolean(L,0);
        lua_setfield(L,-(n+2),f->name);
    }
    lua_pop(L,n);
}
void luaL_checkany(lua_State *L,int i) {
    if(lua_isnone(L,i)) { lua_pushliteral(L,"value expected");lua_error(L); }
}
lua_Integer luaL_optinteger(lua_State *L,int i,lua_Integer d) {
    return luaL_opt(L,luaL_checkinteger,i,d);
}
lua_Number luaL_optnumber(lua_State *L,int i,lua_Number d) {
    return luaL_opt(L,luaL_checknumber,i,d);
}
const char *luaL_optlstring(lua_State *L,int i,const char *d,size_t *len) {
    if (!lua_isnoneornil(L,i)) return luaL_checklstring(L,i,len);
    if(len) *len=d?strlen(d):0;
    return d;
}
void luaL_checkstack(lua_State *L,int n,const char *msg) {
    if(!lua_checkstack(L,n)){lua_pushstring(L,msg?msg:"stack overflow");lua_error(L);}
}
int luaL_newmetatable(lua_State *L,const char *name) {
    if(luaL_getmetatable(L,name)!=LUA_TNIL) return 0;
    lua_pop(L,1);lua_newtable(L);
    lua_pushstring(L,name);lua_setfield(L,-2,"__name");
    lua_pushvalue(L,-1);lua_setfield(L,LUA_REGISTRYINDEX,name);
    return 1;
}
void luaL_setmetatable(lua_State *L,const char *name) {
    luaL_getmetatable(L,name);lua_setmetatable(L,-2);
}
int luaL_getmetafield(lua_State *L,int i,const char *key) {
    if(!lua_getmetatable(L,i)) return LUA_TNIL;
    lua_pushstring(L,key); int t=lua_rawget(L,-2);
    if(t==LUA_TNIL) lua_pop(L,2); else lua_remove(L,-2);
    return t;
}
int luaL_callmeta(lua_State *L,int i,const char *key) {
    i=lua_absindex(L,i);
    if(luaL_getmetafield(L,i,key)==LUA_TNIL) return 0;
    lua_pushvalue(L,i);lua_call(L,1,1);return 1;
}
int lua_load(lua_State *L,lua_Reader read_fn,void *ud,const char *name,const char *mode) {
    size_t size=0;
    char *bytes=NULL;
    for(;;) {
        size_t len=0;
        const char *chunk=read_fn(L,ud,&len);
        if(!chunk || !len) break;
        char *p=len<=(16u<<20)-size ? realloc(bytes,size+len) : NULL;
        if(!p) { free(bytes);lua_pushliteral(L,"input too large");return LUA_ERRMEM; }
        bytes=p;memcpy(bytes+size,chunk,len);size+=len;
    }
    int result=luaL_loadbufferx(L,bytes,size,name?name:"?",mode);
    free(bytes);
    return result;
}
