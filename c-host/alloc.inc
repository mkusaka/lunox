/* Allocators and the seed belong to this C client. The separate Rust
 * worker owns its own heap, collection schedule and hash tables. */
#include <sys/random.h>
#include <time.h>

void *luaL_alloc(void *ud, void *ptr, size_t old, size_t size) {
    (void)ud;
    (void)old;
    if (size) return realloc(ptr, size);
    free(ptr);
    return NULL;
}

unsigned luaL_makeseed(lua_State *L) {
    (void)L;
    unsigned seed;
    if (getrandom(&seed, sizeof(seed), GRND_NONBLOCK) == sizeof(seed)) return seed;
    struct timespec ts = {0};
    timespec_get(&ts, TIME_UTC);
    return (unsigned)ts.tv_nsec ^ (unsigned)ts.tv_sec ^ (unsigned)getpid();
}

lua_Alloc lua_getallocf(lua_State *L, void **ud) {
    L = owner(L);
    if (ud) *ud = L->alloc_ud;
    return L->alloc;
}

void lua_setallocf(lua_State *L, lua_Alloc f, void *ud) {
    L = owner(L);
    if (!f) abort();
    L->alloc = f;
    L->alloc_ud = ud;
}

static void *client_resize(lua_State *L, void *ptr, size_t old, size_t size) {
    if (!ptr && !size) return NULL;
    L = owner(L);
    return L->alloc(L->alloc_ud, ptr, old, size);
}

static int64_t request(lua_State *, const char *, int64_t, int64_t, const char *, size_t);
static _Noreturn void client_oom(lua_State *L) {
    /* Avoid allocating another client buffer while reporting an error. */
    const char msg[] = "not enough memory";
    request(L, "push", 4, 0, msg, sizeof(msg)-1);
    lua_error(L);
    abort();
}

/* IPC carries values, not object lifetimes. Keep every external owner
 * until close, even when an equal string is normalized by the worker. */
typedef struct External {
    struct External *next;
    const char *data;
    size_t len;
    lua_Alloc dispose;
    void *ud;
} External;

static void release_external(lua_State *L) {
    for (size_t i=0; i<256; i++) {
        while (L->external[i]) {
            External *e = L->external[i];
            L->external[i] = e->next;
            if (e->dispose) e->dispose(e->ud, (void *)e->data, e->len+1, 0);
            client_resize(L, e, sizeof(*e), 0);
        }
    }
}

static unsigned string_bucket(lua_State *L, const char *s, size_t len) {
    unsigned h = owner(L)->seed;
    for (size_t i=0; i<len; i++) h = h*33u + (unsigned char)s[i];
    return h%256;
}

const char *lua_pushexternalstring(lua_State *L, const char *s, size_t len,
                                   lua_Alloc dispose, void *ud) {
    if (!s || len == SIZE_MAX) abort();
    External *e = len <= (16u<<20) ? client_resize(L, NULL, 0, sizeof(*e)) : NULL;
    if (!e) {
        if (dispose) dispose(ud, (void *)s, len+1, 0);
        client_oom(L);
    }
    External **head = &owner(L)->external[string_bucket(L,s,len)];
    *e = (External){*head, s, len, dispose, ud};
    *head = e;
    request(L, "push", 4, 0, s, len);
    return s;
}

lua_State *luaL_newstate(void) {
    lua_State *L = lua_newstate(luaL_alloc, NULL, luaL_makeseed(NULL));
    if (L) init_default_warning(L);
    return L;
}

lua_State *lua_newstate(lua_Alloc f, void *ud, unsigned seed) {
    const char *path = getenv("LUNOX_WORKER");
    if (!path || path[0] != '/') return NULL;
    if (!f) return NULL;
    StateBox *box = f(ud,NULL,LUA_TTHREAD,sizeof(*box));
    if (!box) return NULL;
    memset(box,0,sizeof(*box));
    lua_State *L = &box->thread.state;
    L->main = L;
    L->strings = box->strings;
    L->external = box->external;
    lua_setallocf(L,f,ud);
    L->seed = seed;
    int pair[2];
    if (socketpair(AF_UNIX,SOCK_STREAM|SOCK_CLOEXEC,0,pair)) { client_resize(L,box,sizeof(*box),0); return NULL; }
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
    close(pair[0]); close(pair[1]); client_resize(L,box,sizeof(*box),0);
    return NULL;
}
