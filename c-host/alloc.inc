/* Allocators and the seed belong to this C client. The Rust
 * VM owns its own heap, collection schedule and hash tables. */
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

/* Inline space keeps a fresh callback's worth of scalar pushes free of
 * allocator calls. Only grow the catalog for a new, distinct handle.
 * Keep all previously published indices valid after allocation failure. */
static void *grow_catalog(lua_State *L, void *data, size_t n, size_t initial, size_t width) {
    size_t bytes = catalog_bytes(n,width);
    if (!bytes) return NULL;
    if (n > initial) return client_resize(L,data,bytes/2,bytes);
    void *grown = client_resize(L,NULL,0,bytes);
    if (grown) memcpy(grown,data,bytes/2);
    return grown;
}

static int64_t request(lua_State *, const char *, int64_t, int64_t, const char *, size_t);
/* Only between complete requests. An in-flight payload or an outstanding
 * callback acknowledgement must never be interrupted by this exchange. */
static void *retry_resize(lua_State *L,void *ptr,size_t old,size_t bytes) {
    void *result=client_resize(L,ptr,old,bytes);
    if (!result && bytes) {
        request(L,"emergency",0,0,NULL,0);
        result=client_resize(L,ptr,old,bytes);
    }
    return result;
}

/* The ordinary interned memory error must be readable even when
 * the allocator is still rejecting every request. */
static const char *memory_error_text(lua_State *L, size_t *len) {
    Buffer *message=owner(L)->memory_error;
    if (len) *len=message->len;
    return message->bytes;
}

static _Noreturn void client_oom(lua_State *L) {
    /* Avoid allocating another client buffer while reporting an error. */
    size_t len;
    const char *message=memory_error_text(L,&len);
    request(L, "push", 4, 0, message, len);
    if (L->handler) longjmp(*L->handler, 4);
    lua_error(L);
    abort();
}

/* A handle names one external owner, even when another string contains
 * the same bytes. The VM reports its last reference after sweeping. */
typedef struct External {
    struct External *next;
    int64_t handle;
    const char *data;
    size_t len;
} External;

/* A negative local handle marks the presence of a disposal callback.
 * Only the positive ordinal is sent to the VM. */
typedef struct {
    External base;
    lua_Alloc dispose;
    void *ud;
} OwnedExternal;

static External **external_slot(lua_State *L, int64_t handle) {
    External **slot = &owner(L)->external[handle % 256];
    while (*slot && (*slot)->handle != handle && (*slot)->handle != -handle)
        slot = &(*slot)->next;
    if (!*slot) abort();
    return slot;
}

static void dispose_external(lua_State *L, External **slot) {
    External *e = *slot;
    *slot = e->next;
    if (e->handle < 0) {
        OwnedExternal *owned = (OwnedExternal *)e;
        owned->dispose(owned->ud, (void *)e->data, e->len+1, 0);
        client_resize(L, owned, sizeof(*owned), 0);
    } else {
        client_resize(L, e, sizeof(*e), 0);
    }
}

static void release_external(lua_State *L) {
    for (size_t i=0; i<256; i++) {
        while (L->external[i]) dispose_external(L, &L->external[i]);
    }
}

/* Positive handles identify C userdata. Preserve the original base and
 * exact size for deallocation, including zero-length payloads. */
static HostObject **object_slot(lua_State *L, int64_t handle) {
    if (handle<=0) abort();
    HostObject **slot=&owner(L)->objects[handle%256];
    while (*slot && (*slot)->id!=handle) slot=&(*slot)->next;
    if (!*slot) abort();
    return slot;
}

/* A normal payload offset is always at least sizeof(HostObject).
 * Zero marks a private auxiliary-buffer payload just after the header.
 * Unlike its metatable, the tag cannot be changed by a Lua script. */
static void release_box(lua_State *L,HostObject *obj) {
    if (obj->offset) return;
    Capacity *part=(Capacity *)(obj+1);
    if (part->data) {
        Capacity old=*part;
        *part=(Capacity){0};
        client_resize(L,old.data,old.bytes,0);
    }
}

static void dispose_object(lua_State *L, HostObject **slot) {
    HostObject *obj=*slot;
    detach_file(L,obj->id);
    *slot=obj->next;
    release_box(L,obj);
    client_resize(L,obj,obj->bytes,0);
}

static void dispose_handle(lua_State *L, int64_t handle) {
    if (handle < 0 && handle != INT64_MIN)
        dispose_external(L, external_slot(L, -handle));
    else
        dispose_object(L,object_slot(L,handle));
}

static unsigned string_bucket(lua_State *L, const char *s, size_t len) {
    unsigned h = owner(L)->seed;
    for (size_t i=0; i<len; i++) h = h*33u + (unsigned char)s[i];
    return h%256;
}

const char *lua_pushexternalstring(lua_State *L, const char *s, size_t len,
                                   lua_Alloc dispose, void *ud) {
    if (!s || len == SIZE_MAX) abort();
    size_t size = dispose ? sizeof(OwnedExternal) : sizeof(External);
    External *e = len <= LUNOX_PAYLOAD_LIMIT && owner(L)->next_external < INT64_MAX
        ? retry_resize(L, NULL, LUA_TSTRING, size) : NULL;
    if (!e) {
        if (dispose) dispose(ud, (void *)s, len+1, 0);
        client_oom(L);
    }
    int64_t handle = ++owner(L)->next_external;
    External **head = &owner(L)->external[handle % 256];
    if (dispose) {
        OwnedExternal *owned = (OwnedExternal *)e;
        *owned = (OwnedExternal){{*head, -handle, s, len}, dispose, ud};
    } else {
        *e = (External){*head, handle, s, len};
    }
    *head = e;
    request(L, "external", handle, dispose != NULL, s, len);
    return s;
}

lua_State *luaL_newstate(void) {
    lua_State *L = lua_newstate(luaL_alloc, NULL, luaL_makeseed(NULL));
    if (L) init_default_warning(L);
    return L;
}

/* The startup token expires after publication. The poll token remains
 * live until pthread_join. Polling only observes lock-free atomics and
 * cannot allocate, invoke Lua or unwind through a Rust frame. */
static int hooks_pending(uintptr_t token) {
    lua_State *main = (lua_State *)token;
    return atomic_load(&main->pending_hooks) && atomic_exchange(&main->pending_hooks,0);
}

extern void run_vm(void (*ready)(uintptr_t, int), uintptr_t token,
                   int (*pending)(uintptr_t), uintptr_t state)
    __asm__(LUNOX_ENTRY);
typedef struct {
    pthread_mutex_t mutex;
    pthread_cond_t ready;
    int fd;
    int published;
    lua_State *state;
} Startup;

static void publish_fd(uintptr_t token, int fd) {
    Startup *s=(Startup *)token;
    pthread_mutex_lock(&s->mutex);
    s->fd=fd;
    s->published=1;
    pthread_cond_signal(&s->ready);
    pthread_mutex_unlock(&s->mutex);
}

static void *vm_entry(void *arg) {
    Startup *s = arg;
    run_vm(publish_fd,(uintptr_t)arg,hooks_pending,(uintptr_t)s->state);
    return NULL;
}

static int start_vm(lua_State *L) {
    Startup s={PTHREAD_MUTEX_INITIALIZER,PTHREAD_COND_INITIALIZER,-1,0,L};
    pthread_attr_t attr;
    int err=pthread_attr_init(&attr);
    if (!err) {
        err=pthread_attr_setstacksize(&attr,8u<<20);
        if (!err) err=pthread_create(&L->vm_thread,&attr,vm_entry,&s);
        pthread_attr_destroy(&attr);
    }
    if (!err) {
        pthread_mutex_lock(&s.mutex);
        while (!s.published) pthread_cond_wait(&s.ready,&s.mutex);
        L->fd=s.fd;
        pthread_mutex_unlock(&s.mutex);
        if (L->fd<0) {
            pthread_join(L->vm_thread,NULL);
            err=1;
        }
    }
    pthread_cond_destroy(&s.ready);
    pthread_mutex_destroy(&s.mutex);
    return !err;
}

/* Charge the initial stack before publishing a new state. The main
 * state is not complete yet, so its first refusal is terminal. */
static int init_stack(lua_State *L) {
    size_t bytes=stack_bytes(2*LUA_MINSTACK);
    void *p=client_resize(L,NULL,0,bytes);
    if (!p && L!=owner(L)) p=client_resize(L,NULL,0,bytes);
    if (!p) return 0;
    L->stack=(Capacity){p,bytes};
    return 1;
}

/* serve_c_host assigns the first two table ordinals to the registry
 * and global table. Incomplete states cannot run an emergency cycle. */
enum { REGISTRY_ID=3, GLOBALS_ID=4 };

enum { COPY_BUCKETS=128 };
static const char *const fixed_names[]={
#include "fixed.inc"
};
_Static_assert(sizeof(fixed_names)/sizeof(*fixed_names)==49,"Lua 5.5 fixed strings");

static void release_strings(lua_State *L) {
    if (L->memory_error) release_copy(L,&L->memory_error);
    if (L->copies) {
        for (size_t i=0;i<COPY_BUCKETS;++i)
            while (L->copies[i]) release_copy(L,&L->copies[i]);
        client_resize(L,L->copies,COPY_BUCKETS*sizeof(Buffer *),0);
    }
}

static int init_roots(lua_State *L) {
    for (int id=REGISTRY_ID; id<=GLOBALS_ID; ++id) {
        ObjectAddress *root=client_resize(L,NULL,LUA_TTABLE,sizeof(*root));
        if (!root) return 0;
        *root=(ObjectAddress){.identity={NULL,id}};
        L->identities[id]=&root->identity;
        if (id==REGISTRY_ID && L->alloc!=luaL_alloc) {
            size_t bytes=LUA_RIDX_LAST*9+4;
            void *array=client_resize(L,NULL,0,bytes);
            if (!array) return 0;
            root->capacity[1]=(Capacity){array,bytes};
        }
    }
    size_t table=COPY_BUCKETS*sizeof(Buffer *);
    L->copies=client_resize(L,NULL,0,table);
    if (!L->copies) return 0;
    memset(L->copies,0,table);
    static const char text[]="not enough memory";
    size_t bytes=string_allocation(sizeof(text)-1);
    Buffer *message=client_resize(L,NULL,LUA_TSTRING,bytes);
    if (!message) return 0;
    *message=(Buffer){NULL,sizeof(text)-1,INT64_MIN};
    memcpy(message->bytes,text,sizeof(text));
    L->memory_error=message;
    /* The worker seeds ordinary IDs from this same ordered list. */
    for (size_t i=0;i<sizeof(fixed_names)/sizeof(*fixed_names);++i) {
        size_t len=strlen(fixed_names[i]);
        Buffer *item=client_resize(L,NULL,LUA_TSTRING,string_allocation(len));
        if (!item) return 0;
        int64_t id=(int64_t)i+2;
        *item=(Buffer){NULL,len,id};
        memcpy(item->bytes,fixed_names[i],len+1);
        L->copies[id]=item;
    }
    return 1;
}

lua_State *lua_newstate(lua_Alloc f, void *ud, unsigned seed) {
    if (!f) return NULL;
    StateBox *box = f(ud,NULL,LUA_TTHREAD,sizeof(*box));
    if (!box) return NULL;
    memset(box,0,sizeof(*box));
    lua_State *L = &box->thread.state;
    init_hook_updates(L);
    L->hooks = box->initial_hooks;
    L->hook_capacity = INITIAL_HOOKS;
    L->callbacks = box->initial_callbacks;
    L->pointers = box->initial_pointers;
    L->callback_capacity = L->pointer_capacity = INITIAL_HANDLES;
    L->main = L;
    L->debug_pool = &box->debug_pool;
    L->strings = box->strings;
    L->identities = box->identities;
    L->spare_upvalues = box->initial_upvalues;
    L->remaining_upvalues = INITIAL_HANDLES;
    L->external = box->external;
    L->objects = box->objects;
    lua_setallocf(L,f,ud);
    L->seed = seed;
    if (init_stack(L) && init_roots(L) && start_vm(L)) return L;
    release_strings(L);
    release_identity(L,&L->identities[GLOBALS_ID]);
    release_identity(L,&L->identities[REGISTRY_ID]);
    if (L->stack.data) client_resize(L,L->stack.data,L->stack.bytes,0);
    client_resize(L,box,sizeof(*box),0);
    return NULL;
}
