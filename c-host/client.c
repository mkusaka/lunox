/* Optional Linux host adapter. Build against unmodified Lua 5.5 headers.
 * Only the client owns host pointers and executes C callbacks. */
#define _GNU_SOURCE
#include <errno.h>
#include <setjmp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>
#include "bounds.h"
#include "reply_frame.h"

#if LUA_VERSION_NUM != 505 || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "Requires Lua 5.5 and little endian"
#endif
_Static_assert(LUAL_BUFFERSIZE==1024 && sizeof(size_t)==8,"LP64 Lua I/O layout");
_Static_assert(sizeof(lua_Number)==8 && sizeof(lua_Integer)==8,"64-bit Lua required");

const char lua_ident[] = "$LuaVersion: " LUA_COPYRIGHT " $$LuaAuthors: " LUA_AUTHORS " $";

typedef struct Buffer {
    struct Buffer *next;
    size_t len;
    int64_t id;
    char bytes[];
} Buffer;

/* Co-locate the handle record and payload in one client allocation.
 * An object with user values reserves the Lua 5.5 aligned slot area.
 * The VM owns the referenced values and traces them during collection. */
typedef union { LUAI_MAXALIGN; } HostAlign;

#include "resize_types.h"

/* Negative local IDs distinguish variable-size closure records. */
typedef struct PrototypeAddress {
    Capacity code;
    Capacity lineinfo;
    // References from the parent prototype and each instantiated closure.
    size_t owners;
    Capacity upvalues;
    Capacity lexer;
    Capacity children;
    size_t child_count;
    struct PrototypeAddress *parent;
    struct PrototypeAddress *active_child;
} PrototypeAddress;

typedef struct {
    Identity identity;
    size_t bytes;
    PrototypeAddress *prototype;
} FunctionAddress;
_Static_assert(sizeof(FunctionAddress)==32,"closure_extent LP64 header");
enum { PROTOTYPE_TAG=LUA_NUMTYPES+1, PROTOTYPE_BYTES=128,
       ANCHOR_NODE_BYTES=24, INITIAL_CODE_BYTES=16, INITIAL_LINEINFO_BYTES=4,
       ANCHOR_ARRAY_BYTES=13, UPVALUE_TAG=LUA_NUMTYPES, UPVALUE_BYTES=40,
       INITIAL_UPVALUE_BYTES=64, MAIN_UPVALUE_BYTES=16, LEXER_BUFFER_BYTES=32 };
_Static_assert(sizeof(PrototypeAddress)<=PROTOTYPE_BYTES,"prototype allocation coverage");

#include "hook_updates.h"
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "signal-safe hook publication");
enum {
    INITIAL_HOOKS = 8,
    INITIAL_UPVALUES = LUA_MINSTACK,
    INITIAL_HANDLES = 2*LUA_MINSTACK
};
_Static_assert(INITIAL_HANDLES*sizeof(lua_CFunction)<=(1+LUA_MINSTACK+5)*16,
               "inline callbacks must fit the reset stack");
_Static_assert(_Alignof(lua_CFunction)<=_Alignof(HostAlign),"callback alignment");

typedef struct {
    size_t used;
    unsigned char bytes[112];
} DebugPool;

#include "call_frame.h"

struct lua_State {
    lua_State *main;
    lua_State *next_thread;
    int64_t tid;
    int fd;
    unsigned char reading, yieldable_hook, hook_yielded, callback_growth;
    HookSlot updates[HOOK_SLOTS];
    atomic_int latest, pending_hooks;
    int64_t yield_count;
    int32_t resume_count, levels;
    int64_t continuation;
    jmp_buf *handler;
    struct { void *data; uint32_t bytes, base_limit; } stack;
    CallFrame *frames;
    size_t length;
    const char *data;
};

/* Only coroutine-local data belongs in the allocation returned as a
 * thread. The registry, allocator, catalogs and wire scratch are shared
 * by all threads and live in the main block until lua_close. */
typedef struct {
    struct VirtualFile *virtual_files;
    lua_Alloc alloc;
    void *alloc_ud;
    unsigned seed;
    int peer_custom;
    int64_t next_external;
    pthread_t vm_thread;
    lua_CFunction panic;
    lua_Hook *hooks;
    size_t nhooks, hook_capacity;
    lua_WarnFunction warn_fn;
    void *warn_ud;
    int warn_forward, warn_enabled, warn_cont;
    lua_CFunction *callbacks;
    uintptr_t *pointers;
    size_t callback_capacity, pointer_capacity;
    size_t npointers;
    size_t count;
    int64_t next_handle;
    Continuation *pending;
    Buffer **copies;
    size_t copy_count, copy_capacity;
    uint64_t table_layout[2];
    Identity *upvalues, *upvalue_cells;
    size_t remaining_upvalues;
    Buffer *dump;
    int64_t next_object;
    char numeral[LUA_N2SBUFFSZ];
    Buffer *memory_error;
    DebugPool debug_pool;
    Buffer *strings[HOST_BUCKETS];
    Identity *identities[HOST_BUCKETS];
    struct External *external[HOST_BUCKETS];
    HostObject *objects[HOST_BUCKETS];
} GlobalState;

/* lua_getextraspace is a macro in the public Lua header. Each thread
 * has its own prefix, initialized from the main thread on creation. */
typedef struct {
    unsigned char extra[LUA_EXTRASPACE];
    lua_State state;
} ThreadBox;
_Static_assert(offsetof(ThreadBox,state)==LUA_EXTRASPACE,"Lua extraspace alignment");

typedef struct {
    ThreadBox thread;
    lua_Hook initial_hooks[INITIAL_HOOKS];
    uintptr_t initial_pointers[INITIAL_HANDLES];
    Identity initial_upvalues[INITIAL_UPVALUES];
    GlobalState global;
} StateBox;
_Static_assert(sizeof(ThreadBox)==216 && sizeof(StateBox)==1624,"LP64 Lua state allocations");

static lua_State *owner(lua_State *L) { return L->main; }
static GlobalState *shared(lua_State *L) {
    StateBox *box=lua_getextraspace(owner(L));
    return &box->global;
}

static void init_hook_updates(lua_State *L) {
    atomic_init(&L->latest,0);
    atomic_init(&L->pending_hooks,0);
    for (int i=0; i<HOOK_SLOTS; ++i) atomic_init(&L->updates[i].busy,0);
}

static void init_default_warning(lua_State *L);
static void send_hook_updates(lua_State *L);
static void release_copy(lua_State *L,Buffer **slot);
static void release_identity(lua_State *L,Identity **slot);
#define LUNOX_PAYLOAD_LIMIT ((size_t)PTRDIFF_MAX - sizeof(Buffer) - 1)
static void detach_file(lua_State *,int64_t);
#include "alloc.inc"
#include "callback_catalog.inc"

/* Pending VM acknowledgements cannot re-enter the request loop. */
static lua_State *try_thread_state(lua_State *L, int64_t tid) {
    return acquire_thread(L,tid,0);
}

static lua_State *thread_state(lua_State *L, int64_t tid) {
    lua_State *t=try_thread_state(L,tid);
    if (!t && tid>=0) client_oom(L);
    return t;
}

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

static int64_t save_k(lua_State *L,lua_KFunction k,lua_KContext ctx) {
    lua_State *main=owner(L);
    if(shared(main)->next_handle==INT64_MAX) abort();
    int64_t handle=++shared(main)->next_handle;
    Continuation saved={NULL,handle,L->tid,ctx,k};
    if (suspend_frame(L->frames,L->handler,saved)) return handle;
    /* A host boundary without its own CallFrame needs separate storage. */
    Continuation *entry=client_resize(main,NULL,0,sizeof(*entry));
    if(!entry) client_oom(L);
    *entry=(Continuation){shared(main)->pending,handle,L->tid,ctx,k};
    shared(main)->pending=entry;
    return entry->handle;
}

static Continuation take_k(lua_State *L,int64_t handle,CallFrame *frame) {
    if (frame) {
        Continuation saved=frame->suspended;
        if (saved.tid!=L->tid || saved.handle!=handle) abort();
        return saved;
    }
    lua_State *main=owner(L);
    Continuation **link=&shared(main)->pending;
    while(*link && (*link)->handle!=handle) link=&(*link)->next;
    if(!*link) abort();
    Continuation *entry=*link, value=*entry;
    *link=value.next;
    client_resize(main,entry,sizeof(*entry),0);
    return value;
}

/* Drop frames unwound by an error or a reset. Older frames can still be
 * live when a nested callback raises inside a protected call. */
static void cancel_continuations(lua_State *L, int64_t after) {
    cancel_frames(L->frames,after);
    Continuation **link=&shared(L)->pending;
    while (*link && (*link)->handle>after) {
        Continuation *entry=*link;
        if (entry->tid==L->tid) {
            *link=entry->next;
            client_resize(L,entry,sizeof(*entry),0);
        } else {
            link=&entry->next;
        }
    }
    if (!after || L->continuation>after) {
        L->continuation=0;
        L->yield_count=0;
    }
}

static void release_stack(lua_State *L) {
    while (L->frames) {
        CallFrame *frame=L->frames;
        L->frames=frame->next;
        client_resize(L,frame,sizeof(*frame),0);
    }
    if (L->stack.data) {
        client_resize(L,L->stack.data,L->stack.bytes,0);
        memset(&L->stack,0,sizeof(L->stack));
    }
}

static void release_thread(lua_State *L, int64_t id) {
    if (id <= 0 || id == L->tid) abort();
    lua_State **link = &owner(L)->next_thread;
    while (*link && (*link)->tid != id) link = &(*link)->next_thread;
    /* Allocation of the C wrapper may have failed after lua_newthread. */
    if (!*link) return;
    lua_State *thread = *link;
    *link = thread->next_thread;
    cancel_continuations(thread,0);
    release_stack(thread);
    client_resize(L,lua_getextraspace(thread),sizeof(ThreadBox),0);
}

/* The VM sends one copy for a new ordinary string ID, then only its ID
 * on cache hits. Drop the copy after every corresponding owner is gone. */
static Buffer **copy_slot(lua_State *L, int64_t id) {
    if (id <= 1) abort();
    L=owner(L);
    Buffer **slot = &shared(L)->copies[id % shared(L)->copy_capacity];
    while (*slot && (*slot)->id != id) slot = &(*slot)->next;
    return slot;
}

_Static_assert(sizeof(luaL_Stream)==16 && _Alignof(luaL_Stream)==8, "stream layout");
_Static_assert(sizeof(HostObject)==32 && (_Alignof(HostAlign)==8 || _Alignof(HostAlign)==16), "userdata layout");
_Static_assert(sizeof(Buffer)==24 && sizeof(OwnedExternal)==48, "string layout");

static void release_copy(lua_State *L, Buffer **slot) {
    Buffer *buf = *slot;
    if (!buf) abort();
    *slot = buf->next;
    if (!copy_prefix(buf->len)) --shared(L)->copy_count;
    client_resize(L,buf,string_allocation(buf->len),0);
}

#include "copy_table.inc"

/* Keep a stable address for lua_topointer. Objects created by C receive
 * that address at creation time, so lookup cannot trigger allocation. */
static Identity **identity_slot(lua_State *L, int64_t id) {
    if (id < 3) abort();
    Identity **slot=&shared(L)->identities[id % HOST_BUCKETS];
    while (*slot && (*slot)->id != id && (*slot)->id != -id) slot=&(*slot)->next;
    return slot;
}

static Identity *identity(lua_State *L, int64_t id, int tag) {
    Identity **slot=identity_slot(L,id);
    if (!*slot) {
        ObjectAddress *address=retry_resize(L,NULL,tag,sizeof(*address));
        if (!address) client_oom(L);
        /* A sweep can unlink the previous node in this bucket. */
        slot=identity_slot(L,id);
        *address=(ObjectAddress){.identity={NULL,id}};
        *slot=&address->identity;
    }
    return *slot;
}

static void release_prototype(lua_State *L,PrototypeAddress *prototype) {
    if (!prototype || --prototype->owners) return;
    PrototypeAddress **children=prototype->children.data;
    for (size_t i=prototype->child_count; i>0; --i)
        release_prototype(L,children[i-1]);
    if (prototype->lexer.data)
        client_resize(L,prototype->lexer.data,prototype->lexer.bytes,0);
    if (prototype->code.data)
        client_resize(L,prototype->code.data,prototype->code.bytes,0);
    if (prototype->lineinfo.data)
        client_resize(L,prototype->lineinfo.data,prototype->lineinfo.bytes,0);
    if (prototype->upvalues.data)
        client_resize(L,prototype->upvalues.data,prototype->upvalues.bytes,0);
    if (prototype->children.data)
        client_resize(L,prototype->children.data,prototype->children.bytes,0);
    client_resize(L,prototype,PROTOTYPE_BYTES,0);
}

static void release_function(lua_State *L,FunctionAddress *fn) {
    release_prototype(L,fn->prototype);
    client_resize(L,fn,fn->bytes,0);
}

static void release_upvalue_cell(lua_State *L,Identity **slot) {
    Identity *cell=*slot;
    *slot=cell->next;
    client_resize(L,cell,UPVALUE_BYTES,0);
}

static void release_identity(lua_State *L, Identity **slot) {
    Identity *node=*slot;
    if (!node) return;  /* client allocation was rejected */
    *slot=node->next;
    if (node->id<0) {
        release_function(L,(FunctionAddress *)node);
        return;
    }
    ObjectAddress *address=(ObjectAddress *)node;
    for (int i=0; i<2; ++i) {
        Capacity part=address->capacity[i];
        if (part.data) client_resize(L,part.data,part.bytes,0);
    }
    client_resize(L,address,sizeof(*address),0);
}

static void publish_function(lua_State *L,int64_t id,FunctionAddress *fn) {
    Identity **slot=identity_slot(L,id);
    if (*slot) abort();
    fn->identity=(Identity){NULL,-id};
    *slot=&fn->identity;
}

/* Called while Rust waits for an acknowledgement. Only local operations
 * are valid here. Do not use retry_resize, client_oom or any Lua call. */
static void *constructor_alloc_once(lua_State *L,int tag,size_t bytes) {
    return client_resize(L,NULL,tag,bytes);
}

static void *constructor_alloc(lua_State *L,int tag,size_t bytes) {
    void *p=constructor_alloc_once(L,tag,bytes);
    return p ? p : constructor_alloc_once(L,tag,bytes);
}

static ObjectAddress *register_table_header(lua_State *L,int64_t id,int retry) {
    Identity **slot=identity_slot(L,id);
    if (*slot) abort();
    ObjectAddress *address=retry ? constructor_alloc(L,LUA_TTABLE,sizeof(*address))
                                 : constructor_alloc_once(L,LUA_TTABLE,sizeof(*address));
    if (address) {
        *address=(ObjectAddress){.identity={NULL,id}};
        *slot=&address->identity;
    }
    return address;
}

static int resize_parser_vector(lua_State *L,Capacity *block,size_t bytes) {
    void *data=client_resize(L,block->data,block->bytes,bytes);
    if (!data) return 0;
    *block=(Capacity){data,bytes};
    return 1;
}

/* The operation occupies the upper bits of the ParserCode request byte. */
enum { PARSER_CODE_INITIAL,PARSER_CODE_FINISH_EMPTY,PARSER_CODE_GROW,
       PARSER_CODE_FINISH_TWO_INTEGERS };

static int resize_parser_code(lua_State *L,PrototypeAddress *main,unsigned char request) {
    if (!main) return 1;
    int lineinfo=request&1, operation=request>>1;
    if (operation!=PARSER_CODE_INITIAL && !main->active_child) abort();
    PrototypeAddress *prototype=main->active_child ? main->active_child : main;
    Capacity *block=lineinfo ? &prototype->lineinfo : &prototype->code;
    size_t initial=lineinfo ? INITIAL_LINEINFO_BYTES : INITIAL_CODE_BYTES;
    size_t old, bytes;
    switch (operation) {
    case PARSER_CODE_INITIAL:
        if (lineinfo && !prototype->code.data) abort();
        old=0;
        bytes=initial;
        break;
    case PARSER_CODE_FINISH_EMPTY:
        old=initial;
        bytes=initial/2;
        break;
    case PARSER_CODE_GROW:
        old=initial;
        bytes=initial*2;
        break;
    case PARSER_CODE_FINISH_TWO_INTEGERS:
        old=initial*2;
        bytes=lineinfo ? 5 : 5*sizeof(uint32_t);
        break;
    default: abort();
    }
    if (block->bytes!=old || (block->data!=NULL)!=(old!=0)) abort();
    return resize_parser_vector(L,block,bytes);
}

/* The source main prototype grows its _ENV descriptor vector before
 * lexing and shrinks it after parsing. Failed reallocation leaves the
 * original block owned by that prototype. */
static int resize_parser_upvalues(lua_State *L,int64_t id,unsigned char finish) {
    Identity *node=*identity_slot(L,id);
    if (!node || node->id>=0) abort();
    PrototypeAddress *main=((FunctionAddress *)node)->prototype;
    if (!main) return 1;
    Capacity old=main->upvalues;
    if (finish>1 || old.bytes!=(finish ? INITIAL_UPVALUE_BYTES : 0)) abort();
    size_t bytes=finish ? MAIN_UPVALUE_BYTES : INITIAL_UPVALUE_BYTES;
    return resize_parser_vector(L,&main->upvalues,bytes);
}

static int resize_parser_lexer(lua_State *L,volatile Capacity *lexer,size_t size) {
    Capacity old=*lexer;
    if (!size) {
        if (!old.data) abort();
        client_resize(L,old.data,old.bytes,0);
        *lexer=(Capacity){0};
        return 1;
    }
    if (size!=(old.data ? old.bytes+old.bytes/2 : LEXER_BUFFER_BYTES)) abort();
    if (size>LUNOX_PAYLOAD_LIMIT) return 0;
    void *data=client_resize(L,old.data,old.bytes,size);
    if (!data) return 0;
    *lexer=(Capacity){data,size};
    return 1;
}

static int parser_lexer(lua_State *L,int64_t id,size_t size,volatile Capacity *c_lexer) {
    if (id==1) {
        if (!c_lexer || !c_lexer->data || !size) abort();
        return resize_parser_lexer(L,c_lexer,size);
    }
    Identity *node=*identity_slot(L,id);
    if (!node || node->id>=0) abort();
    PrototypeAddress *main=((FunctionAddress *)node)->prototype;
    if (!main) return 1;
    return resize_parser_lexer(L,&main->lexer,size);
}

static int register_constructor(lua_State *L,int64_t id,int function,uint64_t layout[2],
                                const uint64_t child[2]) {
    if (function) {
        if (child && (layout[1] || child[0]<3 || child[0]>INT64_MAX)) abort();
        /* A parser closure carries the anchor identity in place of the
         * closure kind flag. Reserve the anchor node before the prototype. */
        ObjectAddress *anchor=NULL;
        if (layout[1]>=3) {
            if (layout[1]>INT64_MAX) return 0;
            Identity *node=*identity_slot(L,(int64_t)layout[1]);
            if (!node || node->id<0) return 0;
            anchor=(ObjectAddress *)node;
        }
        size_t bytes=closure_extent(layout[0],anchor ? 0 : layout[1]);
        if (!bytes) return 0;
        FunctionAddress *fn=constructor_alloc(L,LUA_TFUNCTION,bytes);
        if (!fn) return 0;
        fn->bytes=bytes;
        fn->prototype=NULL;
        if (anchor && shared(L)->alloc!=luaL_alloc) {
            if (!anchor->capacity[0].data) {
                void *data=constructor_alloc(L,0,ANCHOR_NODE_BYTES);
                if (!data) {
                    release_function(L,fn);
                    return 0;
                }
                anchor->capacity[0]=(Capacity){data,ANCHOR_NODE_BYTES};
            }
            fn->prototype=constructor_alloc(L,PROTOTYPE_TAG,PROTOTYPE_BYTES);
            if (!fn->prototype) {
                release_function(L,fn);
                return 0;
            }
            *fn->prototype=(PrototypeAddress){.owners=1};
        }
        if (child) {
            Identity *node=*identity_slot(L,(int64_t)child[0]);
            PrototypeAddress *parent=node && node->id<0
                ? ((FunctionAddress *)node)->prototype : NULL;
            if (parent && child[1]<parent->child_count) {
                fn->prototype=((PrototypeAddress **)parent->children.data)[child[1]];
                ++fn->prototype->owners;
            }
        }
        publish_function(L,id,fn);
        return 1;
    }
    ObjectAddress *address=register_table_header(L,id,1);
    if (!address) return 0;
    if (shared(L)->alloc!=luaL_alloc) {
        for (int i=0; i<2; ++i) {
            if (!layout[i]) continue;
            void *part=layout[i]<=SIZE_MAX ? constructor_alloc(L,0,(size_t)layout[i]) : NULL;
            if (!part) {
                release_identity(L,identity_slot(L,id));
                return 0;
            }
            address->capacity[i]=(Capacity){part,(size_t)layout[i]};
        }
    }
    return 1;
}

#include "resize.inc"

static void release(lua_State *L) {
    close(L->fd);
    if (pthread_join(shared(L)->vm_thread,NULL)) abort();
    release_external(L);
    for (size_t i=0;i<HOST_BUCKETS;i++) {
        while (shared(L)->objects[i]) dispose_object(L,&shared(L)->objects[i]);
        while (shared(L)->identities[i]) release_identity(L,&shared(L)->identities[i]);
        while (shared(L)->strings[i]) {
            Buffer *next = shared(L)->strings[i]->next;
            client_resize(L,shared(L)->strings[i],sizeof(Buffer)+shared(L)->strings[i]->len+1,0);
            shared(L)->strings[i] = next;
        }
    }
    while (shared(L)->upvalue_cells) release_upvalue_cell(L,&shared(L)->upvalue_cells);
    while (shared(L)->upvalues) {
        Identity *node=shared(L)->upvalues;
        shared(L)->upvalues=node->next;
        if (node->id<0) client_resize(L,node,sizeof(*node),0);
    }
    if (shared(L)->hook_capacity > INITIAL_HOOKS)
        client_resize(L,shared(L)->hooks,shared(L)->hook_capacity*sizeof(*shared(L)->hooks),0);
    if (shared(L)->callback_capacity > INITIAL_HANDLES)
        client_resize(L,shared(L)->callbacks,shared(L)->callback_capacity*sizeof(*shared(L)->callbacks),0);
    if (shared(L)->pointer_capacity > INITIAL_HANDLES)
        client_resize(L,shared(L)->pointers,shared(L)->pointer_capacity*sizeof(*shared(L)->pointers),0);
    while(shared(L)->pending) take_k(L,shared(L)->pending->handle,NULL);
    while (L->next_thread) {
        lua_State *t = L->next_thread;
        L->next_thread = t->next_thread;
        release_stack(t);
        client_resize(L,lua_getextraspace(t),sizeof(ThreadBox),0);
    }
    release_strings(L);
    release_stack(L);
    client_resize(L,lua_getextraspace(L),sizeof(StateBox),0);
}

/* Announce a change of allocator class on the next request, or when
 * returning directly from a callback that called lua_setallocf. */
static void send_context(lua_State *L,int64_t tid) {
    lua_State *main=owner(L);
    /* Bit zero selects the allocator. The upper bits count additional
     * KiB of short-string buckets beyond the initial 128 pointers. */
    int64_t custom=(shared(main)->alloc!=luaL_alloc)+2*(shared(main)->copy_capacity/COPY_BUCKETS-1);
    if (!tid && custom==shared(main)->peer_custom) return;
    unsigned char context[40]="context";
    memcpy(context+16,&tid,8);
    memcpy(context+24,&custom,8);
    if (!transfer(L->fd,context,sizeof(context),1)) abort();
    shared(main)->peer_custom=(int)custom;
}

#include "reset_stack.inc"
static int dispatch_hook(lua_State *L, int64_t handle);
static int foreign_close(lua_State *,int64_t);

#include "shrink_frames.inc"

/* Once the main thread is back at its base frame, no callback needs
 * its former reservation. Keep every successful base-frame request. */
static size_t shrink_callback_stack(lua_State *L,size_t top) {
    if (L!=owner(L) || L->handler || !L->callback_growth) return 0;
    size_t target=shrink_slots(stack_slots(L->stack.bytes),top,L->stack.base_limit);
    if (!target) return 0;
    size_t bytes=stack_bytes(target);
    void *data=client_resize(L,L->stack.data,L->stack.bytes,bytes);
    if (!data) return 0;
    L->stack.data=data; L->stack.bytes=(uint32_t)bytes;
    L->callback_growth=0;
    return bytes;
}

/* Sweep unused records before reserving the two spare CallInfos.
 * Bit 1 keeps the outer lua_gc from immediately sweeping them again. */
static void reserve_finalizers(lua_State *L,size_t top,int c_collection) {
    sweep_frames(L);
    if (c_collection) (void)shrink_callback_stack(L,top);
    size_t count;
    int ok=reserve_frames(L,&count);
    size_t capacity=stack_slots(L->stack.bytes);
    size_t target=finalizer_slots(top,capacity);
    if (!target) ok=0;
    if (ok && target>capacity) {
        size_t bytes=stack_bytes(target);
        void *data=client_resize(L,L->stack.data,L->stack.bytes,bytes);
        if (!data) ok=0;
        else {
            L->stack.data=data;
            L->stack.bytes=(uint32_t)bytes;
            L->callback_growth|=1;
        }
    }
    if (c_collection) L->callback_growth|=2;
    unsigned char reply[40]={0};
    memcpy(reply,ok ? "reserved" : "deferred",8);
    int64_t stack=L->stack.bytes, frames=count*sizeof(CallFrame);
    memcpy(reply+16,&stack,8);
    memcpy(reply+24,&frames,8);
    if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
}

/* Lua and library activations also occupy a CallInfo. The callback uses
 * the first idle record once the list covers every level. */
static CallFrame *enter_frame(lua_State *L,int64_t handle,size_t levels) {
    CallFrame **slot=&L->frames;
    while (*slot && frame_busy(*slot)) slot=&(*slot)->next;
    CallFrame **end;
    size_t total=count_frames(L,&end);
    while (total<levels || !*slot) {
        CallFrame *fresh=retry_resize(L,NULL,0,sizeof(*fresh));
        if (!fresh) client_oom(L);
        *fresh=(CallFrame){0};
        *end=fresh;
        end=&fresh->next;
        request(L,"framebytes",++total*sizeof(*fresh),0,NULL,0);
    }
    CallFrame *frame=*slot;
    frame->handler=L->handler;
    frame->callback=handle;
    return frame;
}

static void invoke(lua_State *L, int64_t handle, int resuming, const int64_t *levels) {
    if (!resuming && (handle <= 0 || (uint64_t)handle > shared(L)->count)) abort();
    jmp_buf scope;
    jmp_buf *previous = L->handler;
    L->handler = &scope;
    int64_t checkpoint=shared(L)->next_handle;
    int previous_hook = L->yieldable_hook;
    int previous_yield = L->hook_yielded;
    L->yieldable_hook = L->hook_yielded = 0;
    int32_t previous_levels = L->levels;
    if (levels) L->levels=(int32_t)levels[0];
    CallFrame *volatile frame=NULL;
    volatile int result = -1;
    switch (setjmp(scope)) {
        case 0:
            if (!resuming) frame=enter_frame(L,handle,levels ? (size_t)levels[1] : 0);
            if (resuming==-2) result=foreign_close(L,handle);
            else if (resuming<0) result=dispatch_hook(L,handle);
            else if (resuming) {
                frame=unpark_frame(L->frames,handle);
                Continuation k=take_k(L,handle,frame);
                if (frame) frame->handler=L->handler;
                recover_frames(L,resuming);
                result=k.resume(L,resuming,k.ctx);
            } else result=callback_at(L,frame->callback-1)(L);
            break;
        case 1: cancel_continuations(L,checkpoint); break;
        case 4: cancel_continuations(L,checkpoint); result=-5; break;
        case 2: result=L->continuation ? -3 : -2; break;
        case 3: result=-4; break;
    }
    if (frame) frame->handler=NULL;
    L->handler = previous;
    L->levels = previous_levels;
    if (result == 0 && L->hook_yielded) {
        result = -2;
        L->yield_count = 0;
    }
    L->yieldable_hook = previous_hook;
    L->hook_yielded = previous_yield;
    if (result!=-4) send_context(L,0);
    unsigned char local[40];
    unsigned char *header=frame_reply(frame,local);
    memset(header,0,40);
    memcpy(header,"finish",6);
    /* A hook has no call record of its own. */
    int64_t value = result==-2 && frame ? -6 : result;
    memcpy(header+16,&value,8);
    if (frame && (result>=0 || result==-1 || result==-5)) {
        int64_t has_record=1;
        memcpy(header+24,&has_record,8);
    }
    if(result==-2 || result==-3) memcpy(header+24,&L->yield_count,8);
    if(result==-3) {
        int64_t len=8;
        memcpy(header+32,&len,8);
    }
    if (!transfer(L->fd,header,40,1)) abort();
    if(result==-3 && !transfer(L->fd,&L->continuation,8,1)) abort();
}

/* Warning callbacks can call back into Lua. Finish the nested session
 * before reading any more replies to the suspended outer request. */
static void warning_reply(lua_State *L, const char *message, int more) {
    jmp_buf scope;
    jmp_buf *previous = L->handler;
    int64_t checkpoint = shared(L)->next_handle;
    unsigned char reply[40] = "finish";
    L->handler = &scope;
    if (setjmp(scope) == 0) {
        if (message) lua_warning(L, message, more);
    } else {
        int64_t error = -1;
        cancel_continuations(L, checkpoint);
        memcpy(reply + 16, &error, sizeof(error));
    }
    L->handler = previous;
    send_context(L,0);
    if (!transfer(L->fd, reply, sizeof(reply), 1)) abort();
}

/* Small names and C frame descriptors must survive later
 * API calls. Intern records as [length, data, NUL] inside the main state.
 * If the pool fills, consult the overflow catalog before allocating. */
static const char *small_metadata(lua_State *L, size_t n) {
    unsigned char data[UINT8_MAX];
    if (!transfer(L->fd,data,n,0)) abort();
    DebugPool *pool=&shared(L)->debug_pool;
    for (size_t i=0; i<pool->used; i+=pool->bytes[i]+2) {
        if (pool->bytes[i]==n && !memcmp(pool->bytes+i+1,data,n))
            return (const char *)pool->bytes+i+1;
    }
    if (sizeof(pool->bytes)-pool->used>=n+2) {
        unsigned char *p=pool->bytes+pool->used;
        p[0]=(unsigned char)n;
        memcpy(p+1,data,n);
        p[n+1]=0;
        pool->used+=n+2;
        return (const char *)p+1;
    }
    unsigned bucket=string_bucket(L,(const char *)data,n);
    Buffer **head=&shared(L)->strings[bucket];
    for (Buffer *it=*head; it; it=it->next) {
        if (it->len==n && !memcmp(it->bytes,data,n)) return it->bytes;
    }
    Buffer *buf=client_resize(L,NULL,0,sizeof(Buffer)+n+1);
    if (!buf) client_oom(L);
    memcpy(buf->bytes,data,n);
    buf->bytes[n]=0;
    buf->len=n;
    buf->next=*head;
    *head=buf;
    return buf->bytes;
}

static int drain_counted(lua_State *L,size_t remaining,FILE *output,int64_t *written) {
    char discard[LUNOX_FILE_BLOCK];
    int error=0;
    while (remaining) {
        size_t part=remaining<sizeof(discard) ? remaining : sizeof(discard);
        if (!transfer(L->fd,discard,part,0)) abort();
        if (output && !error) {
            errno=0;
            size_t count=fwrite(discard,1,part,output);
            *written=advance_write(*written,part,count);
            if (*written<0) abort();
            if (count<part) error=stream_error(errno);
        }
        remaining-=part;
    }
    return error;
}

static void drain_payload(lua_State *L,size_t remaining,FILE *output) {
    int64_t written=0;
    drain_counted(L,remaining,output,&written);
}

static int64_t try_pointer_handle(lua_State *L,void *p);

/* Read at most the requested bytes. Negative commands encode a line
 * chunk (-1) or a single ungetc for number lookahead (-2 through -257).
 * A zero command peeks without consuming the next byte. */
static void input_reply(lua_State *L,int64_t command,FILE *input,int buffered,
                        Capacity *box,size_t *used) {
    luaL_Buffer buffer;
    unsigned char *data=(unsigned char *)buffer.init.b,reply[40]="stdin";
    int64_t count=0,error=0;
    if (command < -257 || command > 1024) abort();
    /* A descriptorless caller stream can run C code inside libc. Publish
     * the actual inline buffer only until its read returns. No Lua API
     * error can escape into fread if the pointer catalog is full. */
    if (buffered && box) {
        size_t goal=command==-1 ? LUAL_BUFFERSIZE : (size_t)command;
        if (!read_room(*used,goal,box->bytes)) abort();
        data=(unsigned char *)box->data+*used;
    } else if (buffered && fileno(input)<0) {
        buffer.L=L;
        buffer.b=buffer.init.b;
        buffer.size=sizeof(buffer.init.b);
        buffer.n=0;
        int64_t id=try_pointer_handle(L,&buffer);
        if (!id) {
            error=-1;
            goto done;
        }
        unsigned char marker[40]="readmarker";
        memcpy(marker+16,&id,8);
        if (!transfer(L->fd,marker,sizeof(marker),1)) abort();
    }
    clearerr(input);
    errno=0;
    if (command < -1) {
        if (ungetc((int)(-2-command),input)==EOF) error=EIO;
    } else if (command==-1) {
        while (count<1024) {
            int byte=getc(input);
            if (byte==EOF) break;
            data[count++]=(unsigned char)byte;
            if (byte=='\n') break;
        }
    } else if (!command) {
        int byte=getc(input);
        if (byte!=EOF) {
            if (ungetc(byte,input)==EOF) error=EIO;
            data[count++]=(unsigned char)byte;
        }
    } else count=(int64_t)fread(data,1,(size_t)command,input);
    if (ferror(input)) error=stream_error(errno);
    if (buffered && box) *used+=(size_t)count;
done:
    memcpy(reply+16,&error,8);
    memcpy(reply+32,&count,8);
    if (!transfer(L->fd,reply,sizeof(reply),1) ||
        (count && !transfer(L->fd,data,(size_t)count,1))) abort();
}

static int standard_noclose(lua_State *L) {
    luaL_Stream *stream=luaL_checkudata(L,1,LUA_FILEHANDLE);
    stream->closef=standard_noclose;
    lua_pushnil(L);
    lua_pushliteral(L,"cannot close standard file");
    return 2;
}

static int64_t publish_userdata(lua_State *L,HostObject *obj,size_t bytes,size_t offset) {
    lua_State *main=owner(L);
    int64_t id=++shared(main)->next_object;
    HostObject **head=&shared(main)->objects[id%HOST_BUCKETS];
    *obj=(HostObject){*head,id,bytes,offset};
    *head=obj;
    return id;
}

#include "virtual_file.inc"
#include "read_box.inc"
#include "fixed_input.inc"

static void buffer_metatable(lua_State *L);

/* Do not call into libc until the backing slot is visible and rooted.
 * Keep its normal payload offset during the read. A nested call to the
 * auxiliary closer must not free bytes still in use by fread. */
static int expose_read(lua_State *L,ReadBox *box) {
    if (box->header.id) return 1;
    if (shared(L)->next_object==INT64_MAX) return 0;
    int64_t id=publish_userdata(L,&box->header,sizeof(*box),sizeof(HostObject));
    jmp_buf scope,*previous=L->handler;
    volatile int registered=0;
    L->handler=&scope;
    if (setjmp(scope)) {
        L->handler=previous;
        if (!registered) {
            *object_slot(L,id)=box->header.next;
            box->header.id=0;
        }
        return 0;
    }
    request(L,"readud",sizeof(Capacity),0,(const char *)&id,sizeof(id));
    registered=1;
    buffer_metatable(L);
    L->handler=previous;
    return 1;
}

/* A pre-sized result promotes its placeholder before requesting any
 * mutable bytes. Keep the registered box on the nested API stack, even
 * on a failed resize. The next publication transfers the bytes exactly
 * as for a large fixed-count read. */
static int64_t begin_result(lua_State *L,ReadBox **slot,int64_t count) {
    if (*slot || count<=LUAL_BUFFERSIZE) abort();
    size_t size=aux_capacity(0,(size_t)count,LUAL_BUFFERSIZE,INT64_MAX);
    if (!size) return -2;
    ReadBox *box=constructor_alloc(L,LUA_TUSERDATA,sizeof(*box));
    if (!box) return 0;
    *box=(ReadBox){0};
    if (!expose_read(L,box)) {
        drop_read(L,box);
        return 0;
    }
    box->buffer=(Capacity){client_resize(L,NULL,0,size),size};
    if (!box->buffer.data) {
        drop_read(L,box);
        return -1;
    }
    *slot=box;
    return 1;
}

/* Keep nesting metadata outside guest-visible userdata and mutable
 * bytes. A format box belongs to its exchange until the matching end.
 * Nested C callbacks have a separate exchange and Lua callbacks can
 * start further formats in the same exchange. */
enum { FORMAT_DEPTH=220 };  /* native call limit plus error recovery */

static ReadBox *active_format(lua_State *L,const int64_t *ids,size_t depth,int64_t id) {
    if (!depth || depth>FORMAT_DEPTH || ids[depth-1]!=id) abort();
    HostObject *obj=*object_slot(L,id);
    if (obj->bytes!=sizeof(ReadBox) || obj->offset!=sizeof(HostObject)) abort();
    ReadBox *box=(ReadBox *)obj;
    if (!box->buffer.data || box->buffer.bytes<=LUAL_BUFFERSIZE) abort();
    return box;
}

static void pointer_reply(lua_State *L,int64_t id,unsigned tag);

typedef struct { char *bytes; size_t size; } TextTarget;

#ifndef LUA_PATH_VAR
#define LUA_PATH_VAR "LUA_PATH"
#endif
#ifndef LUA_CPATH_VAR
#define LUA_CPATH_VAR "LUA_CPATH"
#endif

/* Only the client consults the two package variables. Keep the versioned
 * name live through each lookup. Read LUA_NOENV only for a present setting
 * and snapshot a substitution before any allocating buffer operation. */
static int64_t package_paths(lua_State *L) {
    if (!L) return LUA_ERRMEM;
    const char *const names[]={LUA_PATH_VAR,LUA_CPATH_VAR};
    const char *const fields[]={"path","cpath"};
    const char *const defaults[]={LUA_PATH_DEFAULT,LUA_CPATH_DEFAULT};
    jmp_buf scope,*previous=L->handler;
    char *volatile copy=NULL;
    L->handler=&scope;
    switch (setjmp(scope)) {
    case 0: break;
    case 4:
        L->handler=previous;
        free(copy);
        return LUA_ERRMEM;
    default:
        L->handler=previous;
        free(copy);
        return LUA_ERRRUN;
    }
    for (unsigned i=0;i<2;i++) {
        const char *versioned=lua_pushfstring(L,"%s%s",names[i],LUA_VERSUFFIX);
        const char *key=getenv(versioned) ? versioned : names[i];
        int disabled=0;
        if (getenv(key)) {
            lua_getfield(L,LUA_REGISTRYINDEX,"LUA_NOENV");
            disabled=lua_toboolean(L,-1);
            lua_pop(L,1);
        }
        const char *value=disabled ? NULL : getenv(key);
        if (!value) {
            lua_pushexternalstring(L,defaults[i],strlen(defaults[i]),NULL,NULL);
        } else if (!strstr(value,";;")) {
            lua_pushstring(L,value);
        } else {
            copy=strdup(value);
            if (!copy) client_oom(L);
            const char *mark=strstr(copy,";;");
            if (!mark) abort();
            size_t prefix=(size_t)(mark-copy);
            size_t suffix=path_suffix(strlen(copy),prefix);
            if (suffix==SIZE_MAX) abort();
            luaL_Buffer b;
            luaL_buffinit(L,&b);
            /* Keep separators separate. A large prefix first reserves
             * its own bytes plus the single spare byte in luaL_Buffer. */
            if (prefix) {
                luaL_addlstring(&b,copy,prefix);
                luaL_addchar(&b,';');
            }
            luaL_addstring(&b,defaults[i]);
            if (suffix) {
                luaL_addchar(&b,';');
                luaL_addlstring(&b,mark+2,suffix);
            }
            luaL_pushresult(&b);
            free(copy);
            copy=NULL;
        }
        lua_setfield(L,1,fields[i]);
        lua_pop(L,1);
    }
    L->handler=previous;
    return LUA_OK;
}

static void search_scope(lua_State *L,int64_t tid);

/* A searcher's error message is already on the VM stack. Reuse the
 * auxiliary operations, including their userdata and quota handling.
 * A failed operation must reply before unwinding the outer exchange. */
static void search_step(lua_State *L,luaL_Buffer *msg,int finish) {
    if (!msg || msg->L!=L) abort();
    jmp_buf scope,*previous=L->handler;
    L->handler=&scope;
    volatile int64_t status=0;
    switch (setjmp(scope)) {
    case 0:
        if (finish) {
            if (msg->n<2) abort();
            luaL_buffsub(msg,2);
            luaL_pushresult(msg);
        } else {
            luaL_addvalue(msg);
            luaL_addstring(msg,"\n\t");
        }
        break;
    case 4: status=LUA_ERRMEM;break;
    default: status=LUA_ERRRUN;break;
    }
    L->handler=previous;
    unsigned char reply[40]="searchstep";
    int64_t code=status;
    memcpy(reply+16,&code,8);
    if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
}

static int64_t copy_result(lua_State *L,Buffer *buf,int collect,int64_t index,int64_t id) {
    if (collect) {
        /* A finalizer can replace the converted slot, including a
         * C closure upvalue. Reacquire its current string after GC. */
        request(L,"allocationgc",0,0,NULL,0);
        if (request(L,"type",index,0,NULL,0)==LUA_TSTRING)
            return request(L,"tostring",index,0,NULL,0);
        L->length=0;
        L->data=NULL;
        return 0;
    }
    L->length=buf->len;
    L->data=buf->bytes+copy_prefix(buf->len);
    return id;
}

typedef struct {
    lua_Reader read;
    void *ud;
    FunctionAddress *pending;
    volatile Capacity *lexer;
} TextReader;

typedef void *(*ParserResize)(lua_State *,void *,size_t,size_t);

/* Lua's CLOSURE operand has 17 bits for the child index. */
enum { MAX_CHILD_PROTOTYPES=(1<<17)-1 };

/* Keep the enlarged parent vector if allocating the child header fails.
 * A guest retry then resumes at the header after emergency collection. */
static int open_parser_child(lua_State *L,PrototypeAddress *main,ParserResize resize) {
    PrototypeAddress *parent=main->active_child ? main->active_child : main;
    Capacity *children=&parent->children;
    if (parent->child_count==children->bytes/sizeof(PrototypeAddress *)) {
        const size_t limit=MAX_CHILD_PROTOTYPES*sizeof(PrototypeAddress *);
        size_t bytes=children->bytes;
        if (bytes>=limit) return -1;
        size_t next=bytes ? 2*bytes : 4*sizeof(PrototypeAddress *);
        if (next>limit) next=limit;
        void *data=resize(L,children->data,bytes,next);
        if (!data) return 0;
        memset((char *)data+bytes,0,next-bytes);
        *children=(Capacity){data,next};
    }
    PrototypeAddress *child=resize(L,NULL,PROTOTYPE_TAG,PROTOTYPE_BYTES);
    if (!child) return 0;
    *child=(PrototypeAddress){.owners=1,.parent=parent};
    main->active_child=child;
    ((PrototypeAddress **)children->data)[parent->child_count++]=child;
    return 1;
}

static int close_parser_child(lua_State *L,PrototypeAddress *main,ParserResize resize) {
    PrototypeAddress *child=main->active_child;
    if (!child) abort();
    Capacity *children=&child->children;
    if (children->data) {
        size_t bytes=child->child_count*sizeof(PrototypeAddress *);
        void *data=resize(L,children->data,children->bytes,bytes);
        if (!data) return 0;
        *children=(Capacity){data,bytes};
    }
    main->active_child=child->parent==main ? NULL : child->parent;
    child->parent=NULL;
    return 1;
}

/* The parser needs its next text block or a child prototype. Complete
 * any nested reader calls or emergency collection before replying. A
 * reader's error stays on the stack for the worker to raise. */
static void read_text(lua_State *L,const TextReader *reader,int event) {
    if (!reader) abort();
    jmp_buf scope,*previous=L->handler;
    const char *volatile chunk=NULL;
    volatile size_t size=0;
    volatile int64_t status=0;
    L->handler=&scope;
    switch (setjmp(scope)) {
    case 0: {
        if (event) {
            PrototypeAddress *main=reader->pending ? reader->pending->prototype : NULL;
            if (main) {
                int accepted=event==1 ? open_parser_child(L,main,retry_resize)
                                      : close_parser_child(L,main,retry_resize);
                if (accepted<0) {
                    lua_pushfstring(L,"too many functions (limit is %d)",MAX_CHILD_PROTOTYPES);
                    lua_error(L);
                }
                if (!accepted) status=LUA_ERRMEM;
            }
            break;
        }
        size_t len=0;
        const char *next=reader->read(L,reader->ud,&len);
        if (next && len) {
            chunk=next;
            size=len;
        }
        break;
    }
    case 4: status=LUA_ERRMEM; break;
    default: status=LUA_ERRRUN; break;
    }
    L->handler=previous;
    if (size>LUNOX_PAYLOAD_LIMIT) {
        size=0;
        status=LUA_ERRMEM;
    }
    send_context(L,0);
    unsigned char reply[40]="readtext";
    int64_t words[]={status,0,(int64_t)size};
    memcpy(reply+16,words,sizeof(words));
    if (!transfer(L->fd,reply,sizeof(reply),1) ||
        !transfer(L->fd,(void *)chunk,size,1)) abort();
}

static int64_t exchange_scope(lua_State *L, const char *op, int64_t a, int64_t b,
                             const char *data, size_t len, const char *name, const char *mode,
                             const FixedInput *fixed_input, const TextTarget *target,
                             luaL_Buffer *search, const TextReader *reader) {
    PendingResize pending={0};
    int64_t format_ids[FORMAT_DEPTH];
    size_t format_depth=0;
    ReadBox *read_box=NULL;
    int result_box=0;
    size_t read_used=0;
    int retried=0, conversion=-1, collect_conversion=0;
    int64_t prior_number=0;
    unsigned char header[40] = {0};
    size_t namesize=name ? (size_t)a : 0, modesize=mode ? (size_t)b : 0;
    if (!load_fits(len,namesize,modesize,LUNOX_PAYLOAD_LIMIT)) client_oom(L);
    if (strlen(op) >= 16) abort();
retry_request:
    if (!search) send_context(L,L->tid);
    memcpy(header,op,strlen(op));
    int64_t words[] = {a,b,(int64_t)(len+namesize+modesize)};
    memcpy(header+16,words,sizeof(words));
    if (!transfer(L->fd,header,sizeof(header),1) ||
        !transfer(L->fd,(void *)data,len,1) ||
        (namesize && !transfer(L->fd,(void *)name,namesize,1)) ||
        (modesize && !transfer(L->fd,(void *)mode,modesize,1))) abort();
    for (;;) {
        if (!transfer(L->fd,words,sizeof(words),0)) abort();
        int64_t status = words[0], value = words[1], n = words[2];
        if (!reply_frame_fits(status,value,n,pending.id,LUNOX_PAYLOAD_LIMIT)) abort();
        if (status==LX_END_RESIZE) {
            finish_resize(L,&pending,value>0);
            continue;
        }
        if (status==LX_DONE && format_depth) abort();
        if (status==LX_ERROR) {
            while (format_depth) {
                ReadBox *box=active_format(L,format_ids,format_depth,format_ids[format_depth-1]);
                --format_depth;
                drop_read(L,box);
            }
            /* The VM already put the error object on the Lua stack.
             * Drain the diagnostic without allocating. Roll back handles
             * the VM did not accept before unwinding to the caller. */
            drain_payload(L,(size_t)n,0);
            if (!strcmp(op,"external")) dispose_handle(L,-a);
            if (!strcmp(op,"ud") || !strcmp(op,"tablecommit")) {
                int64_t id;
                if (len!=sizeof(id)) abort();
                memcpy(&id,data,sizeof(id));
                if (op[0]=='u') dispose_handle(L,id);
                else release_identity(L,identity_slot(L,id));
            }
            /* A temporary memory error belongs to the request. A direct
             * lua_error can throw the same interned string as a real slot. */
            if (value==LUA_ERRMEM && L->handler) longjmp(*L->handler,4);
            return lua_error(L);
        }
        if ((status == LX_EXIT || status == LX_EXIT_CLOSE) && !n) {
            if (status == LX_EXIT_CLOSE) release(owner(L));
            exit((int)value);
        }
        if (status == LX_CANCEL_FRAME) {
            int64_t tid;
            if (!transfer(L->fd,&tid,sizeof(tid),0) || tid<0) abort();
            lua_State *t=try_thread_state(L,tid);
            if (!t) abort();
            (void)take_k(t,value,unpark_frame(t->frames,value));
            continue;
        }
        if (status == LX_CALL || (status==LX_RESUME_YIELD || status==LX_RESUME_ERROR ||
            status==LX_RESUME_HANDLER || status==LX_HOOK) || status == LX_RESUME_MEMORY) {
            /* Calls add the active and the highest activation count. */
            int64_t tid, levels[2];
            if (!transfer(L->fd,&tid,8,0) || tid<0) abort();
            if (n!=(status==LX_CALL ? 24 : 8) ||
                (status==LX_CALL && !transfer(L->fd,levels,16,0))) abort();
            int code=status==LX_RESUME_YIELD ? LUA_YIELD : status==LX_RESUME_ERROR ? LUA_ERRRUN :
                     status==LX_RESUME_HANDLER ? LUA_ERRERR : status==LX_HOOK ? -1 :
                     status==LX_RESUME_MEMORY ? LUA_ERRMEM : 0;
            invoke(thread_state(L,tid),value,code,status==LX_CALL ? levels : NULL); continue;
        }
        L->length = n;
        L->data = "";
        if (status == LX_DONE && n==1 && (!strcmp(op,"tonum") || !strcmp(op,"toint"))) {
            char valid;
            if (!transfer(L->fd,&valid,1,0) || valid!=1) abort();
            return value;
        }
        /* lua_numbertocstring must also work while the Lua allocator
         * refuses all allocations. The caller copies these bytes at once. */
        if (status == LX_DONE && n && !strcmp(op,"numstr")) {
            if ((size_t)n>=sizeof(shared(L)->numeral) || !transfer(L->fd,shared(L)->numeral,n,0)) abort();
            L->data=shared(L)->numeral;
            return value;
        }
        if (status == LX_DONE && n==sizeof(shared(L)->table_layout) && !strcmp(op,"tablelayout")) {
            if (!transfer(L->fd,shared(L)->table_layout,sizeof(shared(L)->table_layout),0)) abort();
            return value;
        }
        if (status == LX_DONE && !strcmp(op,"resume")) {
            int64_t count;
            if (n!=8 || !transfer(L->fd,&count,8,0) || count<-1 || count>INT_MAX) abort();
            L->resume_count=(int32_t)count;
            return value;
        }
        if (status == LX_DONE && target) {
            /* A traceback for an independent state has a destination
             * buffer already. The source must not export a string. */
            if (value!=1 || (size_t)n!=target->size || strcmp(op,"dbtext")) abort();
            if (!transfer(L->fd,target->bytes,target->size,0)) abort();
            return value;
        }
        if (status == LX_DONE && n && n <= UINT8_MAX && !strncmp(op,"db",2)) {
            L->data=small_metadata(L,(size_t)n);
            return value;
        }
        if (status==LX_CLOSE_FILE) {
            int64_t tid;
            if (n!=8 || !transfer(L->fd,&tid,8,0) || tid<0) abort();
            invoke(thread_state(L,tid),value,-2,NULL);
            continue;
        }
        if (status==LX_FILE_STATE && !n) {
            foreign_reply(L,value);
            continue;
        }
        if (status == LX_INPUT || status == LX_BUFFERED_INPUT) {
            FILE *stream=stdin;
            lua_State *active=L;
            int buffered=status==LX_BUFFERED_INPUT;
            if (buffered) {
                int64_t binding[2];
                if (!transfer(L->fd,binding,sizeof(binding),0) ||
                    !read_binding_valid(binding[0],binding[1])) abort();
                stream=temporary_stream(L,binding[0]);
                active=try_thread_state(L,binding[1]);
            } else if (n==1) {
                unsigned char role;
                if (!transfer(L->fd,&role,1,0) || role<1 || role>2) abort();
                stream=role==1 ? stdout : stderr;
            } else if (n) {
                int64_t id;
                if (n!=8 || !transfer(L->fd,&id,8,0) || !id) abort();
                stream=temporary_stream(L,id);
            }
            if (!active || (buffered && read_box && fileno(stream)<0 &&
                            !expose_read(active,read_box))) {
                if (read_box) drop_read(L,read_box);
                read_box=NULL;
                unsigned char error[40]="stdin";
                int64_t rejected=-1;
                memcpy(error+16,&rejected,8);
                if (!transfer(L->fd,error,sizeof(error),1)) abort();
                continue;
            }
            input_reply(active,value,stream,buffered,read_box ? &read_box->buffer : NULL,&read_used);
            continue;
        }
        if (status == LX_FIXED_LITERAL) {
            unsigned char reply[40]="literalready";
            int64_t length;
            if (n!=8 || value<0 || !transfer(L->fd,&length,8,0) || length<=40) abort();
            int64_t handle=fixed_literal(L,fixed_input,(size_t)value,(size_t)length);
            memcpy(reply+16,&handle,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status==LX_OPEN_FORMAT || status==LX_GROW_FORMAT ||
            status==LX_END_FORMAT || status==LX_SCRATCH_FORMAT) {
            unsigned char reply[40]="readbox";
            int64_t result=0;
            if (status==LX_END_FORMAT || status==LX_SCRATCH_FORMAT) {
                ReadBox *box=active_format(L,format_ids,format_depth,value);
                --format_depth;
                if (status==LX_SCRATCH_FORMAT) {
                    /* Unchanged or failed substitution. The payload
                     * stays mutable and belongs to the pending closer. */
                    if ((uint64_t)n>box->buffer.bytes ||
                        !transfer(L->fd,box->buffer.data,(size_t)n,0)) abort();
                    box->header.offset=0;
                    result=1;
                } else if (n) result=publish_box(L,&box,(size_t)n,1);
                else {
                    /* Conversion failed. Ordinary closing or thread reset
                     * now owns the still-allocated mutable bytes. */
                    box->header.offset=0;
                    result=1;
                }
            } else {
                int64_t id;
                if (!transfer(L->fd,&id,8,0)) abort();
                if (status==LX_OPEN_FORMAT) {
                    if (id<0) abort();
                    lua_State *active=try_thread_state(L,id);
                    ReadBox *box=NULL;
                    if (active && format_depth<FORMAT_DEPTH)
                        result=begin_result(active,&box,value);
                    if (result==1) {
                        format_ids[format_depth++]=box->header.id;
                        result=(int64_t)box->buffer.bytes;
                    }
                } else {
                    ReadBox *box=active_format(L,format_ids,format_depth,id);
                    Capacity old=box->buffer;
                    if ((uint64_t)value<=old.bytes) abort();
                    size_t size=aux_capacity(0,(size_t)value,old.bytes,INT64_MAX);
                    if (!size) abort();
                    void *data=client_resize(L,old.data,old.bytes,size);
                    if (data) {
                        box->buffer=(Capacity){data,size};
                        result=(int64_t)size;
                    } else {
                        --format_depth;
                        box->header.offset=0;
                        result=-1;
                    }
                }
            }
            memcpy(reply+16,&result,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_BEGIN_READ || status == LX_PUBLISH_READ ||
            status == LX_GROW_READ || status == LX_BEGIN_RESULT ||
            status == LX_SCRATCH_RESULT) {
            unsigned char reply[40]="readbox";
            /* reply_frame_fits bounds the optional first inline block. */
            int64_t result;
            if (status==LX_BEGIN_RESULT) {
                int64_t tid;
                if (!transfer(L->fd,&tid,sizeof(tid),0) || tid<0) abort();
                lua_State *active=try_thread_state(L,tid);
                result=active ? begin_result(active,&read_box,value) : 0;
                result_box=result==1;
                read_used=0;
            } else if (status==LX_SCRATCH_RESULT) {
                /* The scanned bytes belong to the registered userdata.
                 * A replacement closer can retain them or release them
                 * through close_buffer, just like a luaL_Buffer. */
                if (!result_box || !read_box || !read_box->header.id ||
                    (uint64_t)n>=read_box->buffer.bytes ||
                    !transfer(L->fd,read_box->buffer.data,(size_t)n,0)) abort();
                read_box->header.offset=0;
                read_box=NULL;
                result_box=0;
                result=1;
            } else if (status==LX_BEGIN_READ) {
                result=begin_read(L,&read_box,value);
                read_used=0;
            } else if (status==LX_GROW_READ) {
                if (n && read_box) abort();
                result=grow_read(L,&read_box,value);
                if (result>0) {
                    read_used=(size_t)value;
                    if (n && !transfer(L->fd,read_box->buffer.data,(size_t)n,0)) abort();
                } else drain_payload(L,(size_t)n,NULL);
            } else if (result_box) {
                result=publish_box(L,&read_box,(size_t)n,1);
                result_box=0;
            } else result=finish_read(L,&read_box,(size_t)n);
            memcpy(reply+16,&result,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_LINE_STACK) {
            int64_t tid;
            if (!transfer(L->fd,&tid,8,0) || tid<0) abort();
            lua_State *t=try_thread_state(L,tid);
            size_t bytes=stack_bytes((size_t)value);
            if (t && bytes>t->stack.bytes) {
                void *data=client_resize(t,t->stack.data,t->stack.bytes,bytes);
                if (data) {
                    t->stack.data=data;
                    t->stack.bytes=(uint32_t)bytes;
                    t->callback_growth|=1;
                }
            }
            unsigned char reply[40]="linestack";
            int64_t actual=t ? t->stack.bytes : 0;
            memcpy(reply+16,&actual,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_RESERVE_FRAMES) {
            int64_t tid;
            if (n!=8 || !transfer(L->fd,&tid,8,0) || tid<0) abort();
            lua_State *t=try_thread_state(L,tid);
            unsigned char reply[40]="framecount";
            int64_t total=t ? (int64_t)extend_frames(t,(size_t)value) : -1;
            memcpy(reply+16,&total,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_RETAIN_FRAME || status == LX_RELEASE_FRAME) {
            lua_State *t=try_thread_state(L,value);
            if (!t) abort();
            int ok=status==LX_RETAIN_FRAME ? retain_record(t->frames) : release_record(t->frames);
            if (!ok) abort();
            continue;
        }
        if (status == LX_RESET_FRAMES) {
            lua_State *t=try_thread_state(L,value);
            if (!t) abort();
            cancel_continuations(t,0);
            reset_records(t->frames);
            continue;
        }
        if (status == LX_RESET_STACK) {
            /* Self-close unwinds past lua_closethread. The worker has
             * now finished the close methods and needs the actual size. */
            lua_State *t=try_thread_state(L,value);
            if (!t) abort();
            (void)reset_stack_size(t);
            unsigned char reply[40]="resetstack";
            int64_t actual=t->stack.bytes;
            memcpy(reply+16,&actual,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_READ_TEXT) {
            read_text(L,reader,(int)value);
            continue;
        }
        if (status == LX_SEARCH_PATH) {
            unsigned char reply[40]="pathready";
            int64_t code=package_paths(try_thread_state(L,value));
            memcpy(reply+16,&code,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_SEARCH) {
            search_scope(L,value);
            continue;
        }
        if (status == LX_SEARCH_STEP) {
            search_step(L,search,(int)value);
            continue;
        }
        if (status == LX_PRINT) {
            print_reply(L,value,(size_t)n);
            continue;
        }
        if (status == LX_FILE_OPERATION || status == LX_WRITE_FILE || status == LX_WRITE_STRING) {
            temporary_reply(L,value,status,(size_t)n);
            continue;
        }
        if (status == LX_WRITE_STREAM || status == LX_BUFFER_STREAM) {
            /* reply_frame_fits has checked both indices and the payload. */
            FILE *streams[]={stdin,stdout,stderr};
            FILE *stream=streams[value%3];
            int64_t action=value/3, error=0, written=0;
            if (status==LX_BUFFER_STREAM) {
                uint64_t size;
                const int modes[]={_IONBF,_IOFBF,_IOLBF};
                if (!transfer(L->fd,&size,8,0)) abort();
                errno=0;
                if (setvbuf(stream,NULL,modes[action],(size_t)size))
                    error=stream_error(errno);
            } else {
                errno=0;
                error=drain_counted(L,(size_t)n,stream,&written);
                if (!error && action && fflush(stream))
                    error=stream_error(errno);
            }
            unsigned char reply[40]="streamdone";
            memcpy(reply+16,&error,8);
            memcpy(reply+24,&written,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_DETACH_STREAM && !n) {
            detach_file(L,value);
            continue;
        }
        if (status == LX_NEW_STREAM) {
            if (n || value<0 || value>4) abort();
            unsigned char reply[40]="streamready";
            int64_t id=0, size=sizeof(luaL_Stream);
            size_t offset=userdata_offset(0,_Alignof(HostAlign));
            size_t bytes=userdata_bytes(0,_Alignof(HostAlign),sizeof(luaL_Stream));
            HostObject *obj=shared(L)->next_object==INT64_MAX ? NULL :
                constructor_alloc(L,LUA_TUSERDATA,bytes);
            if (obj) {
                id=publish_userdata(L,obj,bytes,offset);
                luaL_Stream *stream=(luaL_Stream *)((unsigned char *)obj+offset);
                if (value>=3) {
                    int result=attach_file(L,id,stream,value==4);
                    if (result<=0) {
                        dispose_object(L,object_slot(L,id));
                        id=result;
                    }
                } else {
                    stream->f=value==0 ? stdin : value==1 ? stdout : stderr;
                    stream->closef=standard_noclose;
                }
            }
            memcpy(reply+16,&id,8);
            memcpy(reply+24,&size,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_DISPLAY) {
            unsigned char tag;
            if (n!=1 || !transfer(L->fd,&tag,1,0)) abort();
            pointer_reply(L,value,tag);
            continue;
        }
        if (status == LX_NEW_PATTERN) {
            if (n || value!=576) abort();
            unsigned char reply[40]="matchready";
            size_t offset=userdata_offset(0,_Alignof(HostAlign));
            size_t bytes=userdata_bytes(0,_Alignof(HostAlign),(size_t)value);
            HostObject *obj=shared(L)->next_object==INT64_MAX ? NULL :
                constructor_alloc(L,LUA_TUSERDATA,bytes);
            int64_t id=0;
            if (obj) {
                id=publish_userdata(L,obj,bytes,offset);
                memset((unsigned char *)obj+offset,0,(size_t)value);
            }
            memcpy(reply+16,&id,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_NEW_RANDOM) {
            unsigned char initial[32], reply[40]="rngready";
            if (n!=32 || !transfer(L->fd,initial,32,0)) abort();
            size_t offset=userdata_offset(0,_Alignof(HostAlign));
            size_t bytes=userdata_bytes(0,_Alignof(HostAlign),32);
            HostObject *obj=shared(L)->next_object==INT64_MAX ? NULL :
                constructor_alloc(L,LUA_TUSERDATA,bytes);
            int64_t id=0;
            if (obj) {
                id=publish_userdata(L,obj,bytes,offset);
                memcpy((unsigned char *)obj+offset,initial,32);
            }
            memcpy(reply+16,&id,8);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_READ_RANDOM || status == LX_WRITE_RANDOM || (status==LX_DONE && n==32 && !strcmp(op,"udid"))) {
            HostObject *obj=*object_slot(L,value);
            if (obj->bytes<obj->offset || obj->bytes-obj->offset!=32) abort();
            unsigned char *words=(unsigned char *)obj+obj->offset;
            if (status==LX_READ_RANDOM) {
                unsigned char reply[40]="rngdata";
                int64_t size=32;
                memcpy(reply+16,&value,8);
                memcpy(reply+32,&size,8);
                if (n || !transfer(L->fd,reply,sizeof(reply),1) ||
                    !transfer(L->fd,words,32,1)) abort();
            } else {
                if (n!=32 || !transfer(L->fd,words,32,0)) abort();
                if (!status) return value;
            }
            continue;
        }
        if (status == LX_STRING_COPY) {
            /* The VM is still inside a native call. A refusal must drain
             * the bytes and reply before guest error handling can run. */
            if (*copy_slot(L,value)) abort();
            unsigned char reply[40]="objectready";
            size_t size=string_allocation((size_t)n);
            reserve_copy(owner(L),(size_t)n);
            Buffer *buf=size ? constructor_alloc(L,LUA_TSTRING,size) : NULL;
            if (buf) {
                size_t prefix=copy_prefix((size_t)n);
                if (!transfer(L->fd,buf->bytes+prefix,n,0)) abort();
                buf->bytes[prefix+n]=0;
                publish_copy(owner(L),buf,value,(size_t)n);
                memcpy(reply+16,&value,8);
            } else drain_payload(L,(size_t)n,0);
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_NEW_TABLE || status == LX_NEW_CLOSURE || status == LX_BEGIN_RESIZE ||
            status == LX_PARSER_CHILD || status == LX_PARSER_UPVALUES || status == LX_PARSER_LEXER ||
            status == LX_PARSER_CACHE || status == LX_PARSER_RESIZE || status == LX_PARSER_CODE ||
            status == LX_PARSER_FINISH || status == LX_UPVALUE_CELL) {
            int accepted;
            if (status == LX_PARSER_CHILD) {
                unsigned char close;
                if (!transfer(L->fd,&close,1,0) || close>1) abort();
                Identity *node=*identity_slot(L,value);
                if (!node || node->id>=0) abort();
                PrototypeAddress *main=((FunctionAddress *)node)->prototype;
                accepted=!main || (close ? close_parser_child(L,main,client_resize)
                                         : open_parser_child(L,main,client_resize)>0);
            } else if (status == LX_PARSER_CODE) {
                unsigned char code_request;
                if (n!=1 || !transfer(L->fd,&code_request,1,0) || (code_request>>1)>PARSER_CODE_FINISH_TWO_INTEGERS) abort();
                PrototypeAddress *main;
                if (value==1) {
                    main=reader && reader->pending ? reader->pending->prototype : NULL;
                    if (!main || !main->active_child) abort();
                } else {
                    Identity *node=*identity_slot(L,value);
                    if (!node || node->id>=0) abort();
                    main=((FunctionAddress *)node)->prototype;
                }
                accepted=resize_parser_code(L,main,code_request);
            } else if (status == LX_UPVALUE_CELL) {
                Identity *cell=constructor_alloc_once(L,UPVALUE_TAG,UPVALUE_BYTES);
                if (cell) {
                    *cell=(Identity){shared(L)->upvalue_cells,value};
                    shared(L)->upvalue_cells=cell;
                }
                accepted=cell!=NULL;
            } else if (status == LX_PARSER_FINISH) {
                unsigned char request[2];
                if (n!=sizeof(request) || !transfer(L->fd,request,sizeof(request),0) ||
                    request[0]<1 || request[0]>4 || !request[1] ||
                    (request[0]>2 && request[1]!=1) || (request[1]>5 && request[1]!=8)) abort();
                PrototypeAddress *main;
                if (value==1) {
                    main=reader && reader->pending ? reader->pending->prototype : NULL;
                } else {
                    Identity *node=*identity_slot(L,value);
                    if (!node || node->id>=0) abort();
                    main=((FunctionAddress *)node)->prototype;
                }
                /* A guest reader may have installed a custom allocator after
                 * its parser was created without materialized vectors. */
                if (!main) {
                    if (value==1) abort();
                    accepted=1;
                } else if (request[0]==4) {
                    if (main->active_child) abort();
                    accepted=!main->children.data || resize_parser_vector(
                        L,&main->children,main->child_count*sizeof(PrototypeAddress *));
                } else {
                    if (!main->code.data || !main->lineinfo.data || !main->upvalues.data)
                        abort();
                    Capacity *block=request[0]==1 ? &main->code :
                                    request[0]==2 ? &main->lineinfo : &main->upvalues;
                    size_t bytes=MAIN_UPVALUE_BYTES;
                    if (request[0]<=2) {
                        size_t unit=request[0]==1 ? sizeof(uint32_t) : 1;
                        size_t capacity=request[1]==5 ? 8 : INITIAL_LINEINFO_BYTES;
                        if (block->bytes!=unit*capacity) abort();
                        bytes=unit*request[1];
                    }
                    accepted=resize_parser_vector(L,block,bytes);
                }
            } else if (status == LX_PARSER_CACHE) {
                if (n) abort();
                accepted=register_table_header(L,value,0)!=NULL;
            } else if (status == LX_PARSER_UPVALUES) {
                unsigned char finish;
                if (n!=1 || !transfer(L->fd,&finish,1,0)) abort();
                accepted=resize_parser_upvalues(L,value,finish);
            } else if (status == LX_PARSER_LEXER) {
                uint64_t size;
                if (!transfer(L->fd,&size,sizeof(size),0)) abort();
                accepted=parser_lexer(L,value,size,reader ? reader->lexer : NULL);
            } else {
                uint64_t layout[4];
                if ((n!=16 && (status!=LX_NEW_CLOSURE || n!=32)) ||
                    !transfer(L->fd,layout,n,0)) abort();
                if (status==LX_BEGIN_RESIZE || status==LX_PARSER_RESIZE) {
                    accepted=begin_resize(L,&pending,value,layout,
                                          status==LX_PARSER_RESIZE ? constructor_alloc_once
                                                                   : constructor_alloc,
                                          status==LX_PARSER_RESIZE);
                } else {
                    accepted=register_constructor(L,value,status==LX_NEW_CLOSURE,layout,
                                                  n==32 ? layout+2 : NULL);
                }
            }
            unsigned char reply[40]="objectready";
            int64_t id=accepted ? value : 0;
            memcpy(reply+16,&id,sizeof(id));
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_RESERVE_FINALIZERS) {
            /* A negative request comes from Lua collectgarbage, with
             * no enclosing lua_gc to consume the sweep flag. */
            int64_t levels;
            if (n!=8 || !transfer(L->fd,&levels,8,0)) abort();
            int32_t previous=L->levels;
            L->levels=(int32_t)levels;
            reserve_finalizers(L,(size_t)(value<0 ? -value : value),value>0);
            L->levels=previous;
            continue;
        }
        if (status == LX_NEW_THREAD && !n) {
            /* Snapshot extraspace at creation. A rejected allocation must
             * return to the VM's protected call, never longjmp past it. */
            if (value<=0) abort();
            unsigned char reply[40]="threadready";
            int64_t id=try_thread_state(L,value) ? value : 0;
            memcpy(reply+16,&id,sizeof(id));
            if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
            continue;
        }
        if (status == LX_POLL_HOOKS && !n) {
            send_hook_updates(L);
            continue;
        }
        if (status == LX_RELEASE_UPVALUE_CELL) {
            Identity **slot=&shared(L)->upvalue_cells;
            while (*slot && (*slot)->id!=value) slot=&(*slot)->next;
            if (!*slot) abort();
            release_upvalue_cell(L,slot);
            continue;
        }
        if (status == LX_RELEASE_IDENTITY && !n) {
            release_identity(L,identity_slot(L,value));
            continue;
        }
        if (status == LX_RELEASE_THREAD && !n) {
            release_thread(L,value);
            continue;
        }
        if (status == LX_RELEASE_COPY && !n) {
            release_copy(L,copy_slot(L,value));
            continue;
        }
        if (status == LX_DISPOSE && !n) {
            dispose_handle(L,value);
            continue;
        }
        if (status == LX_WARNING) {
            /* Forward an existing Lua string without charging the
             * client allocator for the transport copy. */
            char local[256];
            char *message=(size_t)n<sizeof(local) ? local : malloc((size_t)n+1);
            if (message) {
                if (n && !transfer(L->fd,message,(size_t)n,0)) abort();
                message[n]=0;
                warning_reply(L,message,(int)value);
                if (message!=local) free(message);
            } else {
                drain_payload(L,(size_t)n,NULL);
                warning_reply(L,NULL,0);
            }
            continue;
        }
        if (status == LX_NUMBER_STRING) {
            if (conversion>=0 || strcmp(op,"tostring") ||
                    !transfer(L->fd,&prior_number,sizeof(prior_number),0)) abort();
            conversion=(int)(value&1);
            collect_conversion=(value&2)!=0;
            continue;
        }
        int ordinary = status == LX_DONE && string_id(value).kind==STRING_COPY &&
            (!strcmp(op,"tostring") || !strcmp(op,"parsersource"));
        /* An empty payload either reuses the published ID or installs
         * the first ordinary empty string, which has a real header. */
        if (ordinary && !n && *copy_slot(L,value)) {
            return copy_result(L,*copy_slot(L,value),collect_conversion,a,value);
        }
        if (n || ordinary) {
            size_t prefix = ordinary ? copy_prefix((size_t)n) : 0;
            size_t size = ordinary ? string_allocation((size_t)n) : sizeof(Buffer)+(size_t)n+1;
            if (!size) abort();
            if (ordinary) reserve_copy(owner(L),(size_t)n);
            /* The serialized chunk is transport storage. Lua streams it
             * to the writer without a guest allocation. */
            int private = status == LX_DONE && !strcmp(op,"dump");
            Buffer *buf = private ? malloc(size)
                : client_resize(L,NULL,ordinary ? LUA_TSTRING : 0,size);
            if (!buf) {
                drain_payload(L,(size_t)n,status==LX_OUTPUT ? stdout : NULL);
                if (status == LX_OUTPUT) continue;
                if (ordinary) {
                    /* Finish draining the failed export before collecting.
                     * The stack slot or load scope still owns the string. */
                    request(L,"forgetstring",value,0,NULL,0);
                    if (!retried) {
                        retried=1;
                        request(L,"emergency",0,0,NULL,0);
                        goto retry_request;
                    }
                    if (conversion>=0)
                        request(L,"restorenumber",a,conversion,
                                (const char *)&prior_number,sizeof(prior_number));
                }
                client_oom(L);
            }
            if (!transfer(L->fd,buf->bytes+prefix,n,0)) abort();
            buf->bytes[prefix+n] = 0;
            if (status == LX_OUTPUT) {
                fwrite(buf->bytes,1,n,stdout);
                client_resize(L,buf,size,0);
                continue;
            }
            if (private) {
                buf->len = n;
                shared(L)->dump = buf;
                return value;
            }
            if (ordinary) {
                publish_copy(owner(L),buf,value,(size_t)n);
                return copy_result(L,buf,collect_conversion,a,value);
            }
            /* Debug metadata may remain visible after the next API call. */
            unsigned bucket=string_bucket(L,buf->bytes,(size_t)n);
            Buffer *it=shared(L)->strings[bucket];
            while (it && (it->len!=(size_t)n || memcmp(it->bytes,buf->bytes,n))) it=it->next;
            if (it) {
                client_resize(L,buf,size,0);
                L->data=it->bytes;
            } else {
                buf->len=n;
                buf->next=shared(L)->strings[bucket];
                shared(L)->strings[bucket]=buf;
                L->data=buf->bytes;
            }
        }
        if (status != LX_DONE) lua_error(L);
        return value;
    }
}

/* Keep a real inline luaL_Buffer alive for the nested search. Its
 * address stays in the pointer catalog, including across recursion.
 * The worker acknowledges completion on both success and failure. */
static void search_scope(lua_State *L,int64_t tid) {
    luaL_Buffer msg;
    lua_State *active=try_thread_state(L,tid);
    int64_t token=active ? try_pointer_handle(active,&msg) : 0;
    if (!token) {
        unsigned char reply[40]="findloader";
        if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
        return;
    }
    msg.L=active;
    msg.b=msg.init.b;
    msg.size=sizeof(msg.init.b);
    msg.n=2;
    memcpy(msg.b,"\n\t",2);
    exchange_scope(active,"findloader",token,0,NULL,0,NULL,NULL,NULL,NULL,&msg,NULL);
}

static int64_t exchange_into(lua_State *L, const char *op, int64_t a, int64_t b,
                             const char *data, size_t len, const char *name, const char *mode,
                             const FixedInput *fixed_input, const TextTarget *target) {
    return exchange_scope(L,op,a,b,data,len,name,mode,fixed_input,target,NULL,NULL);
}

static int64_t exchange(lua_State *L, const char *op, int64_t a, int64_t b,
                        const char *data, size_t len, const char *name, const char *mode,
                        const FixedInput *fixed_input) {
    return exchange_into(L,op,a,b,data,len,name,mode,fixed_input,NULL);
}

static int64_t request(lua_State *L, const char *op, int64_t a, int64_t b,
                       const char *data, size_t len) {
    return exchange(L,op,a,b,data,len,NULL,NULL,NULL);
}

#define R(op,a,b) request(L,op,a,b,NULL,0)

void lua_close(lua_State *L) { L=thread_state(L,0); R("finish",0,0); release(L); }
void luaL_openselectedlibs(lua_State *L,int load,int preload) {
    if (!(preload & ~load)) {
        R("open",load,0);
        return;
    }
    // Preload the actual C entry points. The function identity and the
    // selected library must survive a rename in package.preload.
    static const luaL_Reg libraries[] = {
        {"_G",luaopen_base}, {LUA_LOADLIBNAME,luaopen_package},
        {LUA_COLIBNAME,luaopen_coroutine}, {LUA_DBLIBNAME,luaopen_debug},
        {LUA_IOLIBNAME,luaopen_io}, {LUA_MATHLIBNAME,luaopen_math},
        {LUA_OSLIBNAME,luaopen_os}, {LUA_STRLIBNAME,luaopen_string},
        {LUA_TABLIBNAME,luaopen_table}, {LUA_UTF8LIBNAME,luaopen_utf8}
    };
    // Mixed selections are observable through registry metatables.
    // Visit in mask order and pin the initial preload table throughout.
    luaL_getsubtable(L,LUA_REGISTRYINDEX,LUA_PRELOAD_TABLE);
    for (size_t i=0;i<sizeof(libraries)/sizeof(*libraries);++i) {
        if (load & (1u<<i)) {
            luaL_requiref(L,libraries[i].name,libraries[i].func,1);
            lua_pop(L,1);
        } else if (preload & (1u<<i)) {
            lua_pushcfunction(L,libraries[i].func);
            lua_setfield(L,-2,libraries[i].name);
        }
    }
    lua_pop(L,1);
}
lua_Number lua_version(lua_State *L) { (void)L; return LUA_VERSION_NUM; }
void luaL_checkversion_(lua_State *L,lua_Number v,size_t size) {
    if (size != LUAL_NUMSIZES)
        luaL_error(L, "core and library have incompatible numeric types");
    else if (v != lua_version(L))
        luaL_error(L, "version mismatch: app. needs %f, Lua core provides %f", v, lua_version(L));
}
int lua_gettop(lua_State *L) { return R("top",0,0); }
void lua_settop(lua_State *L,int i) { R("resize",i,0); }
void lua_toclose(lua_State *L,int i) { R("toclose",i,0); }
void lua_closeslot(lua_State *L,int i) { R("closeslot",i,0); }
int lua_absindex(lua_State *L,int i) { return i>0 || i<=LUA_REGISTRYINDEX ? i : lua_gettop(L)+i+1; }
int lua_checkstack(lua_State *L,int n) {
    if (n<0) return 0;
    size_t capacity=stack_slots(L->stack.bytes);
    int64_t target=R("checkstack",n,capacity);
    if (!target) return 0;
    size_t limit=0;
    if (!L->handler) limit=1+(size_t)lua_gettop(L)+(size_t)n;
    if (target==1) {
        if (limit>L->stack.base_limit) L->stack.base_limit=limit;
        return 1;
    }
    size_t bytes=stack_bytes((size_t)target);
    /* Lua disables emergency collection while stack pointers move. */
    void *data=client_resize(L,L->stack.data,L->stack.bytes,bytes);
    if (!data) return 0;
    L->stack.data=data; L->stack.bytes=(uint32_t)bytes;
    if (limit>L->stack.base_limit) L->stack.base_limit=limit;
    if (L->handler) L->callback_growth|=1;
    R("stackbytes",bytes,0);
    return 1;
}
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
    double n; restore_number(&n,bits); return n;
}
const char *lua_tolstring(lua_State *L,int i,size_t *len) {
    StringId result=string_id(R("tostring",i,0));
    if (result.kind==STRING_OOM) return memory_error_text(L,len);
    if (result.kind==STRING_EXTERNAL) {
        External *e=*external_slot(L,result.handle);
        if (len) *len=e->len;
        return e->data;
    }
    if (len) *len=L->length;
    return result.kind==STRING_MISSING ? NULL : L->data;
}
lua_Unsigned lua_rawlen(lua_State *L,int i) { return R("rawlen",i,0); }
void lua_pushnil(lua_State *L) { R("push",0,0); }
void lua_pushboolean(lua_State *L,int n) { R("push",1,!!n); }
void lua_pushinteger(lua_State *L,lua_Integer n) { R("push",3,n); }
void lua_pushnumber(lua_State *L,lua_Number n) {
    R("push",5,number_bits(&n));
}
static const char *push_string_copy(lua_State *L,const char *s,size_t n,int *step) {
    if (!string_allocation(n)) {
        lua_pushliteral(L,"memory allocation error: block too big");lua_error(L);
    }
    *step=request(L,"push",4,1,s,n)!=0;
    return lua_tostring(L,-1);
}

const char *lua_pushlstring(lua_State *L,const char *s,size_t n) {
    int step;
    const char *text=push_string_copy(L,s,n,&step);
    if (step) R("allocationgc",0,0);
    return text;
}
static int64_t push_cstring(lua_State *L,const char *s,int check_gc) {
    /* Lua uses the low unsigned-int bits modulo 53. Only the row
     * number, never the address, goes to the VM. */
    unsigned bucket=(unsigned)(uintptr_t)s % 53;
    return request(L,"cstring",bucket,check_gc,s,strlen(s));
}

const char *lua_pushstring(lua_State *L,const char *s) {
    if (!s) {
        if (R("push",0,1)) R("allocationgc",0,0);
        return NULL;
    }
    int64_t step=push_cstring(L,s,1);
    const char *text=lua_tostring(L,-1);
    if (step) R("allocationgc",0,0);
    return text;
}

static void push_field_key(lua_State *L,const char *key) {
    (void)push_cstring(L,key,0);
    /* Enforce a custom allocator's quota for the lookup key. The
     * default allocator needs no C-visible copy of temporary keys. */
    if (shared(L)->alloc!=luaL_alloc) (void)lua_tostring(L,-1);
}
/* Every builtin needs its own real, callable C address. IDs are determined
 * by the VM's initial sorted catalog, independent of client lookup order,
 * the lifetime of a state, and subsequent changes to its globals. */
static int invoke_native(lua_State *L,int index) {
    int args=lua_gettop(L);
    int results=(int)R("native",index,1);
    if (results<0) return 0;  /* exhausted native iterator */
    if (results) return results;
    lua_insert(L,1);
    lua_call(L,args,LUA_MULTRET);
    return lua_gettop(L);
}
#define NATIVE_ROW(F,x) \
    F(x,0) F(x,1) F(x,2) F(x,3) F(x,4) F(x,5) F(x,6) F(x,7) \
    F(x,8) F(x,9) F(x,a) F(x,b) F(x,c) F(x,d) F(x,e) F(x,f)
#define NATIVE_ROWS(F) \
    NATIVE_ROW(F,0) NATIVE_ROW(F,1) NATIVE_ROW(F,2) NATIVE_ROW(F,3) \
    NATIVE_ROW(F,4) NATIVE_ROW(F,5) NATIVE_ROW(F,6) NATIVE_ROW(F,7) \
    NATIVE_ROW(F,8) NATIVE_ROW(F,9) NATIVE_ROW(F,a) NATIVE_ROW(F,b) \
    NATIVE_ROW(F,c) NATIVE_ROW(F,d) NATIVE_ROW(F,e) NATIVE_ROW(F,f)
#define NATIVE_FUNC(x,y) \
    static int native_##x##y(lua_State *L) { return invoke_native(L,0x##x##y); }
NATIVE_ROWS(NATIVE_FUNC)
#define NATIVE_ADDR(x,y) native_##x##y,
static const lua_CFunction natives[]={ NATIVE_ROWS(NATIVE_ADDR) };
_Static_assert(sizeof(natives)/sizeof(*natives)==256,"native_handle entry count");
#undef NATIVE_ADDR
#undef NATIVE_FUNC
#undef NATIVE_ROWS
#undef NATIVE_ROW

/* The client reservation is private until the worker publishes the
 * closure. Release it if the worker fails before that publication. */
static int64_t push_reserved_closure(lua_State *L,int64_t handle,int n,
                                     FunctionAddress *closure,size_t bytes) {
    jmp_buf scope;
    jmp_buf *previous=L->handler;
    L->handler=&scope;
    int raised;
    switch (setjmp(scope)) {
    case 0: {
        int64_t id=R("closure",handle,n);
        L->handler=previous;
        return id;
    }
    case 1: raised=1; break;
    case 2: raised=2; break;
    case 3: raised=3; break;
    case 4: raised=4; break;
    default: abort();
    }
    L->handler=previous;
    client_resize(L,closure,bytes,0);
    if (previous) longjmp(*previous,raised);
    return lua_error(L);
}

void lua_pushcclosure(lua_State *L,lua_CFunction fn,int n) {
    if (n<0 || n>255) client_oom(L);
    if (!n) {
        for (size_t j=0;j<sizeof(natives)/sizeof(*natives);++j) {
            if (fn==natives[j]) { R("native",j,0); return; }
        }
    }
    int64_t handle=try_callback_handle(L,fn);
    if (!handle) client_oom(L);
    if (!n) {
        R("closure",handle,0);
        return;
    }
    /* Upvalues must remain visible if the C allocation is refused. */
    size_t bytes=closure_extent((size_t)n,1);
    FunctionAddress *closure=retry_resize(L,NULL,LUA_TFUNCTION,bytes);
    if (!closure) client_oom(L);
    int64_t id=push_reserved_closure(L,handle,n,closure,bytes);
    if (!id || id==INT64_MIN) abort();
    closure->bytes=bytes;
    closure->prototype=NULL;
    publish_function(L,id<0 ? -id : id,closure);
    if (id<0) R("allocationgc",0,0);
}
static lua_CFunction callback_address(lua_State *L,int64_t h) {
    if (h<0) {
        uint64_t index=pointer_index(h);
        return index<sizeof(natives)/sizeof(*natives) ? natives[index] : NULL;
    }
    return h && (uint64_t)h<=shared(L)->count ? callback_at(L,h-1) : NULL;
}
lua_CFunction lua_tocfunction(lua_State *L,int i) {
    return callback_address(L,R("cfunc",i,0));
}
int lua_iscfunction(lua_State *L,int i) { return R("isc",i,0); }
int lua_getglobal(lua_State *L,const char *k) { push_field_key(L,k); return R("get",0,0); }
void lua_setglobal(lua_State *L,const char *k) { push_field_key(L,k);R("setfield",0,0); }
int lua_gettable(lua_State *L,int i) { return R("get",i,0); }
int lua_rawget(lua_State *L,int i) { return R("rawget",i,0); }
void lua_settable(lua_State *L,int i) { R("set",i,0); }
void lua_rawset(lua_State *L,int i) { R("rawset",i,0); }
int lua_getfield(lua_State *L,int i,const char *k) {
    i=lua_absindex(L,i);push_field_key(L,k);return lua_gettable(L,i);
}
void lua_setfield(lua_State *L,int i,const char *k) {
    i=lua_absindex(L,i);push_field_key(L,k);R("setfield",i,0);
}
int lua_geti(lua_State *L,int i,lua_Integer k) {
    return R("geti",i,k);
}
int lua_rawgeti(lua_State *L,int i,lua_Integer k) {
    return R("rawgeti",i,k);
}
void lua_seti(lua_State *L,int i,lua_Integer k) {
    R("seti",i,k);
}
void lua_rawseti(lua_State *L,int i,lua_Integer k) {
    R("rawseti",i,k);
}
void lua_createtable(lua_State *L,int narr,int nrec) {
    if (narr<0) narr=0;
    if (nrec<0) nrec=0;
    if ((!narr && !nrec) || shared(L)->alloc==luaL_alloc) {
        int64_t id=R("createtable",narr,nrec);
        int64_t key=table_identity(id);
        if (!key) abort();
        identity(L,key,LUA_TTABLE);
        if (id<0) R("allocationgc",0,0);
        return;
    }
    /* Custom allocators may impose both per-request and live-byte
     * quotas. Hold the two reservations until the table is swept. They
     * are separate from Rust storage and never accessed by the worker. */
    int64_t id=R("tablelayout",narr,nrec);
    ObjectAddress *address=(ObjectAddress *)identity(L,id,LUA_TTABLE);
    for (int i=0; i<2; ++i) {
        uint64_t bytes=shared(L)->table_layout[i];
        if (!bytes) continue;
        void *part=bytes<=SIZE_MAX ? retry_resize(L,NULL,0,(size_t)bytes) : NULL;
        if (!part) {
            release_identity(L,identity_slot(L,id));
            client_oom(L);
        }
        address->capacity[i]=(Capacity){part,(size_t)bytes};
    }
    request(L,"tablecommit",narr,nrec,(const char *)&id,sizeof(id));
}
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
    if (op < 0 || op > LUA_GCPARAM) return -1;
    va_list ap;
    va_start(ap, op);
    if (op == LUA_GCPARAM) {
        int parameter = va_arg(ap, int);
        int value = va_arg(ap, int);
        va_end(ap);
        if (parameter < 0 || parameter >= LUA_GCPN) return -1;
        return R("gcparam",parameter,value);
    }
    size_t amount = op == LUA_GCSTEP ? va_arg(ap, size_t) : 0;
    va_end(ap);
    int result=R("gc",op,amount);
    if ((op==LUA_GCCOLLECT && result>=0) || (op==LUA_GCSTEP && result>0)) {
        shrink_copies(owner(L));
        if (L==owner(L) && !L->handler && L->callback_growth==1) {
            size_t bytes=shrink_callback_stack(L,1+(size_t)lua_gettop(L));
            if (bytes) R("stackbytes",bytes,0);
        }
        for (lua_State *t=owner(L); t; t=t->next_thread)
            if (t!=L || !(t->callback_growth&2)) shrink_frames(t);
    }
    if (result>=0 && (op==LUA_GCCOLLECT || op==LUA_GCSTEP)) L->callback_growth&=1;
    return result;
}

void lua_setwarnf(lua_State *L, lua_WarnFunction fn, void *ud) {
    lua_State *main = owner(L);
    shared(main)->warn_fn = fn;
    shared(main)->warn_ud = ud;
    /* Forward once per state. Replacing or disabling a callback, even
     * from inside the warning callback itself, stays local. */
    if (fn && !shared(main)->warn_forward) {
        R("setwarn",1,0);
        shared(main)->warn_forward = 1;
    }
}

void lua_warning(lua_State *L, const char *msg, int more) {
    lua_State *main = owner(L);
    if (shared(main)->warn_fn) shared(main)->warn_fn(shared(main)->warn_ud, msg, more);
}

static void default_warning(void *ud, const char *msg, int more) {
    lua_State *L = ud;
    if (!shared(L)->warn_cont && !more && *msg == '@') {
        if (!strcmp(msg, "@off")) shared(L)->warn_enabled = 0;
        else if (!strcmp(msg, "@on")) shared(L)->warn_enabled = 1;
        return;
    }
    if (!shared(L)->warn_enabled) return;
    if (!shared(L)->warn_cont) fputs("Lua warning: ", stderr);
    fputs(msg, stderr);
    if (!more) fputc('\n', stderr);
    shared(L)->warn_cont = more;
}

static void init_default_warning(lua_State *L) {
    lua_setwarnf(L, default_warning, L);
}

/* Rust appends callback boundaries to the serialized chunk. Only the
 * prefix is public. A high bit identifies a newly saved string. */
static int visit_dump(lua_State *L,lua_Writer write,void *ud,const Buffer *block) {
    uint32_t count;
    if (block->len<4) abort();
    memcpy(&count,block->bytes+block->len-4,4);
    size_t size=dump_payload(block->len,count), start=0;
    if (!size) abort();
    lua_newtable(L);
    int anchor=lua_gettop(L);
    lua_Integer saved=0;
    int status=0;
    for (size_t i=0;i<count;i++) {
        uint32_t word;
        memcpy(&word,block->bytes+size+i*4,4);
        int literal=(int)(word>>31);
        size_t end=word & UINT32_C(0x7fffffff);
        if (!dump_range(size,start,end,literal)) abort();
        /* A stopped dump still records the remaining strings. */
        if (!status) status=write(L,block->bytes+start,end-start,ud);
        if (literal) {
            if (block->bytes[end-1]) abort();
            request(L,"push",LUA_TSTRING,0,block->bytes+start,end-start-1);
            lua_pushinteger(L,++saved);
            lua_rawset(L,anchor);
        }
        start=end;
    }
    if (start!=size) abort();
    return status ? status : write(L,NULL,0,ud);
}

/* A writer can call the API, dump a second function or raise to the
 * enclosing handler. Keep the current dump private to this invocation. */
static int write_dump(lua_State *L, lua_Writer write, void *ud, Buffer *block) {
    jmp_buf scope;
    jmp_buf *previous = L->handler;
    volatile int rc = 0;
    volatile int raised = 0;
    if (previous) L->handler = &scope;
    switch (setjmp(scope)) {
    case 0:
        rc = visit_dump(L,write,ud,block);
        break;
    case 1: raised = 1; break;
    case 2: raised = 2; break;
    case 3: raised = 3; break;
    case 4: raised = 4; break;
    default: abort();
    }
    L->handler = previous;
    free(block);
    if (raised) longjmp(*previous,raised);
    return rc;
}

int lua_dump(lua_State *L,lua_Writer write,void *ud,int strip) {
    int top=lua_gettop(L);
    if (R("dump",strip,1)) return 1;
    Buffer *block=shared(L)->dump;
    if (!block) abort();
    shared(L)->dump=NULL;
    int rc=write_dump(L,write,ud,block);
    lua_settop(L,top);
    return rc;
}
static int call_client(lua_State *L,int nargs,int results,int err,
                       lua_KContext ctx,lua_KFunction k,const char *op) {
    int64_t errslot=err ? lua_absindex(L,err) : 0;
    R("callhandler",errslot,0);
    if (!k || !L->handler || !lua_isyieldable(L)) {
        const char *command=op[0]=='c' ? "call" : "pcall";
        if (!errslot) return R(command,nargs,results);
        return request(L,command,nargs,results,(const char *)&errslot,sizeof(errslot));
    }
    int64_t handle=save_k(L,k,ctx);
    int64_t boundary[]={handle,errslot};
    int status=(int)request(L,op,nargs,results,(const char *)boundary,
                            errslot ? sizeof(boundary) : sizeof(handle));
    if(status==LUA_YIELD) longjmp(*L->handler,3);
    take_k(L,handle,unpark_frame(L->frames,handle));
    return status;
}
int lua_pcallk(lua_State *L,int nargs,int results,int err,lua_KContext ctx,lua_KFunction k) {
    int status=call_client(L,nargs,results,err,ctx,k,"pcallk");
    recover_frames(L,status);
    return status;
}
void lua_callk(lua_State *L,int nargs,int results,lua_KContext ctx,lua_KFunction k) {
    int status = call_client(L,nargs,results,0,ctx,k,"callk");
    if (status == LUA_ERRMEM && L->handler) longjmp(*L->handler, 4);
    if (status) lua_error(L);
}
lua_CFunction lua_atpanic(lua_State *L,lua_CFunction fn) {
    lua_CFunction old=shared(L)->panic; shared(L)->panic=fn; return old;
}
int lua_error(lua_State *L) {
    if(L->handler) longjmp(*L->handler,1);
    if(shared(L)->panic) shared(L)->panic(L);
    abort();
}
void luaL_checktype(lua_State *L,int i,int t) {
    if (lua_type(L, i) != t) luaL_typeerror(L, i, lua_typename(L, t));
}
lua_Integer luaL_checkinteger(lua_State *L,int i) {
    int ok; lua_Integer n=lua_tointegerx(L,i,&ok);
    if (!ok) {
        if (lua_isnumber(L, i)) luaL_argerror(L, i, "number has no integer representation");
        else luaL_typeerror(L, i, "number");
    }
    return n;
}
lua_Number luaL_checknumber(lua_State *L,int i) {
    int ok; lua_Number n=lua_tonumberx(L,i,&ok);
    if (!ok) luaL_typeerror(L, i, "number");
    return n;
}
const char *luaL_checklstring(lua_State *L,int i,size_t *n) {
    const char *s=lua_tolstring(L,i,n);
    if (!s) luaL_typeerror(L, i, "string");
    return s;
}

/* Upvalue IDs must round-trip through both the C and debug library
 * interfaces. Keep the address stable even after the closure is dropped,
 * as its light-userdata value can still be a table key. A negative stored
 * ID marks a separately allocated node. Wire IDs are always positive. */
static void *try_upvalue_address(lua_State *L, int64_t id) {
    if (!id) return NULL;
    lua_State *main=owner(L);
    for (Identity *node=shared(main)->upvalues; node; node=node->next)
        if (node->id==id || node->id==-id) return node;
    Identity *node;
    if (shared(main)->remaining_upvalues) {
        StateBox *box=lua_getextraspace(main);
        node=&box->initial_upvalues[--shared(main)->remaining_upvalues];
    } else {
        node=client_resize(L,NULL,0,sizeof(*node));
        if (!node) return NULL;
        id=-id;
    }
    *node=(Identity){shared(main)->upvalues,id};
    shared(main)->upvalues=node;
    return node;
}

static void *upvalue_address(lua_State *L,int64_t id) {
    void *p=try_upvalue_address(L,id);
    if (!p && id) client_oom(L);
    return p;
}

/* An external string identifies its wrapper, even if a different
 * wrapper borrows the exact same bytes. */
static void *string_identity(lua_State *L,int64_t wire) {
    StringId id=string_id(wire);
    switch (id.kind) {
    case STRING_MISSING: return NULL;
    case STRING_EMPTY: return &shared(L)->copies;
    case STRING_OOM: return shared(L)->memory_error;
    case STRING_EXTERNAL: return *external_slot(L,id.handle);
    case STRING_COPY: return *copy_slot(L,id.handle);
    }
    abort();
}

/* The guest is still formatting text. Resolve handles locally without
 * entering a new request and return only the printable suffix. */
static void pointer_reply(lua_State *L,int64_t id,unsigned tag) {
    void *p=NULL;
    int ok=1;
    switch (tag) {
    case LUA_TSTRING: p=string_identity(L,id);break;
    case LUA_TLIGHTUSERDATA:
        if (id<0) {
            uint64_t i=pointer_index(id);
            if (i>=shared(L)->npointers) abort();
            p=(void *)shared(L)->pointers[i];
        } else if (id) {
            p=try_upvalue_address(L,id);
            ok=p!=NULL;
        }
        break;
    case LUA_TTABLE:
    case LUA_TFUNCTION: {
        Identity **slot=identity_slot(L,id);
        if (!*slot) {
            ObjectAddress *obj=constructor_alloc(L,(int)tag,sizeof(*obj));
            if (!obj) { ok=0;break; }
            *obj=(ObjectAddress){.identity={NULL,id}};
            *slot=&obj->identity;
        }
        p=*slot;
        break;
    }
    case LUA_TUSERDATA:
        if (id) {
            HostObject *obj=*object_slot(L,id);
            p=(unsigned char *)obj+(obj->offset ? obj->offset : sizeof(*obj));
        }
        break;
    case LUA_TTHREAD:
        p=try_thread_state(L,id);
        ok=p!=NULL;
        break;
    case 9: p=(void *)(uintptr_t)callback_address(L,id);break;
    case 10: { /* FILE* display uses the stream, not the userdata address. */
        HostObject *obj=*object_slot(L,id);
        if (!stream_payload_fits(obj->bytes,obj->offset)) abort();
        luaL_Stream *stream=(luaL_Stream *)((unsigned char *)obj+obj->offset);
        if (stream->closef) p=stream->f;
        break;
    }
    default: abort();
    }
    char text[64];
    int n=0;
    if (tag==10 && !p) n=snprintf(text,sizeof(text),"closed");
    else if (ok) n=snprintf(text,sizeof(text),"%p",p);
    if (n<0 || (size_t)n>=sizeof(text)) abort();
    unsigned char reply[40]="pointertext";
    int64_t len=n, null_pointer=ok && p==NULL;
    memcpy(reply+16,&id,8);
    memcpy(reply+24,&null_pointer,8);
    memcpy(reply+32,&len,8);
    if (!transfer(L->fd,reply,sizeof(reply),1) || !transfer(L->fd,text,(size_t)n,1)) abort();
}

/* Pointer identity stays in this address space. */
static int64_t try_pointer_handle(lua_State *L,void *p) {
    lua_State *main=owner(L);
    size_t i=0;
    for (Identity *node=shared(main)->upvalues; node; node=node->next) {
        if (node==p) {
            return node->id<0 ? -node->id : node->id;
        }
    }
    while (i<shared(main)->npointers && shared(main)->pointers[i]!=(uintptr_t)p) ++i;
    if (i==shared(main)->npointers) {
        if (i==shared(main)->pointer_capacity) {
            uintptr_t *ptrs=grow_catalog(L,shared(main)->pointers,i,INITIAL_HANDLES,sizeof(*ptrs));
            if (!ptrs) return 0;
            shared(main)->pointers=ptrs;
            shared(main)->pointer_capacity=2*i;
        }
        shared(main)->pointers[shared(main)->npointers++]=(uintptr_t)p;
    }
    return pointer_handle(i);
}

void lua_pushlightuserdata(lua_State *L,void *p) {
    /* Zero is neither an upvalue identity nor a pointer catalog entry. */
    if (!p) { R("push",2,0); return; }
    int64_t handle=try_pointer_handle(L,p);
    if (!handle) client_oom(L);
    R("push",2,handle);
}
void *lua_touserdata(lua_State *L,int i) {
    if(lua_type(L,i)==LUA_TUSERDATA) {
        int64_t id=R("udid",i,0);
        if (!id) return NULL;
        HostObject *obj=*object_slot(L,id);
        return (unsigned char *)obj+(obj->offset ? obj->offset : sizeof(*obj));
    }
    int64_t h=R("ptr",i,0);
    if (h>=0) return upvalue_address(L,h);
    uint64_t index=pointer_index(h);
    return index<shared(L)->npointers ? (void *)shared(L)->pointers[index] : NULL;
}
int lua_rawgetp(lua_State *L,int i,const void *key) {
    i=lua_absindex(L,i); lua_pushlightuserdata(L,(void*)key); return lua_rawget(L,i);
}
void lua_rawsetp(lua_State *L,int i,const void *key) {
    i=lua_absindex(L,i); lua_pushlightuserdata(L,(void*)key);lua_insert(L,-2);lua_rawset(L,i);
}
lua_Integer luaL_len(lua_State *L,int i) {
    int ok;
    lua_len(L, i);
    lua_Integer n = lua_tointegerx(L, -1, &ok);
    if (!ok) luaL_error(L, "object length is not an integer");
    lua_pop(L, 1);
    return n;
}
void luaL_setfuncs(lua_State *L,const luaL_Reg *f,int n) {
    luaL_checkstack(L, n, "too many upvalues");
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
    if (lua_isnone(L, i)) luaL_argerror(L, i, "value expected");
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
    if (!lua_checkstack(L, n)) {
        if (msg) luaL_error(L, "stack overflow (%s)", msg);
        else luaL_error(L, "stack overflow");
    }
}
int luaL_newmetatable(lua_State *L,const char *name) {
    if(luaL_getmetatable(L,name)!=LUA_TNIL) return 0;
    lua_pop(L,1);
    lua_createtable(L,0,2);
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
/* Allocate the main closure and prototype before refilling the reader.
 * A valid 5.5.1 binary header and its upvalue count are sufficient
 * to reach these allocations before reading the prototype body. */
static void reserve_parser_closure(lua_State *L,const char *source,size_t size,
                                   const char *mode,ObjectAddress *anchor,
                                   FunctionAddress *volatile *pending) {
    enum { HEADER_BYTES=40 };
    if (*pending) return;
    size_t slots=1;
    if (size && source[0]==LUA_SIGNATURE[0]) {
        if (size<=HEADER_BYTES || (mode && !strpbrk(mode,"bB")) ||
            !request(L,"binarymore",0,0,source,HEADER_BYTES+1)) return;
        slots=(unsigned char)source[HEADER_BYTES];
    } else if (mode && !strchr(mode,'t')) return;
    size_t bytes=closure_extent(slots,0);
    FunctionAddress *fn=retry_resize(L,NULL,LUA_TFUNCTION,bytes);
    if (!fn) client_oom(L);
    fn->bytes=bytes;
    fn->prototype=NULL;
    *pending=fn;
    if (shared(L)->alloc!=luaL_alloc) {
        /* Anchoring the main closure inserts the first hash node before
         * the prototype allocation. The parser table owns that storage. */
        if (!anchor->capacity[0].data) {
            void *node=retry_resize(L,NULL,0,ANCHOR_NODE_BYTES);
            if (!node) client_oom(L);
            anchor->capacity[0]=(Capacity){node,ANCHOR_NODE_BYTES};
        }
        fn->prototype=retry_resize(L,NULL,PROTOTYPE_TAG,PROTOTYPE_BYTES);
        if (!fn->prototype) client_oom(L);
        *fn->prototype=(PrototypeAddress){.owners=1};
    }
}

/* The undumper saves each new string under its numeric index in the
 * anchor table. Reserve the first split array before refilling input. */
static void reserve_binary_anchor_array(lua_State *L,const char *source,size_t size,
                                        int fixed,ObjectAddress *anchor) {
    if (shared(L)->alloc==luaL_alloc || anchor->capacity[1].data ||
        !request(L,"binarystring",fixed,0,source,size)) return;
    void *array=retry_resize(L,NULL,0,ANCHOR_ARRAY_BYTES);
    if (!array) client_oom(L);
    anchor->capacity[1]=(Capacity){array,ANCHOR_ARRAY_BYTES};
}

/* Both buffer and reader loads protect the complete parse, including
 * handling chunk names, modes and the loaded function's C address.
 * A borrowed contiguous buffer needs no second copy on the C side. */
static int protected_load(lua_State *L,lua_Reader read_fn,void *ud,
                          const char *input,size_t input_len,const char *name,const char *mode) {
    /* The checkpoint precedes the protected parser and its first
     * allocation. Re-read the caller top after any finalizer. */
    int base=(int)R("loadtop",read_fn==NULL,0);
    int reading=L->reading;
    L->reading=1;
    jmp_buf scope;
    jmp_buf *previous=L->handler;
    char *volatile bytes=NULL;
    volatile Capacity lexer={0};
    FixedInput *volatile parts=NULL;
    FunctionAddress *volatile pending=NULL;
    volatile size_t capacity=0;
    int status;
    L->handler=&scope;
    switch (setjmp(scope)) {
    case 4: status=LUA_ERRMEM; break;
    default: status=LUA_ERRRUN; break;
    case 0: {
        size_t size=0;
        size_t threshold=1;
        int fixed=0, text=0;
        /* Lua publishes a parser anchor before entering the first reader.
         * Its table allocation can fail even for a contiguous input. */
        ObjectAddress *anchor=(ObjectAddress *)identity(L,R("parseranchor",0,0),LUA_TTABLE);
        const char *source=read_fn ? NULL : input;
        while (read_fn) {
            size_t len=0;
            const char *chunk=read_fn(L,ud,&len);
            if (!chunk || !len) break;
            if (!size && mode) {
                int binary=chunk[0]==LUA_SIGNATURE[0];
                fixed=binary && strchr(mode,'B');
                if (!fixed && !strchr(mode,binary ? 'b' : 't')) {
                    /* One byte determines the mismatch. Do not ask for
                     * more input or allocate a copy of the rejected body. */
                    source=chunk;
                    size=1;
                    break;
                }
            }
            if (!size && chunk[0]!=LUA_SIGNATURE[0]) {
                /* The parser requests the remaining blocks itself. */
                text=1;
                source=chunk;
                size=len;
                break;
            }
            size_t target=reader_capacity(size,len,capacity,LUNOX_PAYLOAD_LIMIT);
            if (!target) client_oom(L);
            if (target>capacity) {
                char *p=client_resize(L,bytes,capacity,target);
                if (!p && target>size+len) {
                    target=size+len;
                    p=client_resize(L,bytes,capacity,target);
                }
                if (!p) client_oom(L);
                capacity=target;
                bytes=p;
            }
            if (fixed && read_fn!=aux_read) {
                FixedInput *part=client_resize(L,NULL,0,sizeof(*part));
                if (!part) client_oom(L);
                *part=(FixedInput){parts,chunk,size,len};
                parts=part;
            }
            memcpy(bytes+size,chunk,len);
            size+=len;
            source=bytes;
            reserve_parser_closure(L,source,size,mode,anchor,&pending);
            if (pending && (fixed || size>=threshold))
                reserve_binary_anchor_array(L,source,size,fixed,anchor);
            if (fixed) {
                if (!request(L,"fixedmore",0,0,source,size)) break;
            } else if (source[0]==LUA_SIGNATURE[0] && size>=threshold) {
                threshold=(size_t)request(L,"binarymore",0,0,source,size);
                if (!threshold) break;
            }
        }
        /* A name length of -1 reuses the
         * source (luaL_loadstring). A mode length of -1 denotes NULL. */
        size_t len=read_fn ? size : input_len;
        reserve_parser_closure(L,source,len,mode,anchor,&pending);
        if (!read_fn && pending && len && source[0]==LUA_SIGNATURE[0]) {
            reserve_binary_anchor_array(L,source,len,mode && strchr(mode,'B'),anchor);
        }
        const char *label=name ? name : "?";
        if (pending && (!len || source[0]!=LUA_SIGNATURE[0]) &&
            shared(L)->alloc!=luaL_alloc) {
            /* The prototype acquires its source before lexer setup. */
            unsigned bucket=(unsigned)(uintptr_t)label % 53;
            request(L,"parsersource",bucket,0,label,strlen(label));
            void *buffer=retry_resize(L,NULL,0,LEXER_BUFFER_BYTES);
            if (!buffer) client_oom(L);
            lexer=(Capacity){buffer,LEXER_BUFFER_BYTES};
            R("parsercache",anchor->capacity[0].bytes,0);
            /* VARARGPREP grows both instruction and line-info vectors
             * before the lexer reads the first token. */
            if (pending->prototype) {
                void *code=retry_resize(L,NULL,0,INITIAL_CODE_BYTES);
                if (!code) client_oom(L);
                pending->prototype->code=(Capacity){code,INITIAL_CODE_BYTES};
                void *lineinfo=retry_resize(L,NULL,0,INITIAL_LINEINFO_BYTES);
                if (!lineinfo) client_oom(L);
                pending->prototype->lineinfo=(Capacity){lineinfo,INITIAL_LINEINFO_BYTES};
                void *upvalues=retry_resize(L,NULL,0,INITIAL_UPVALUE_BYTES);
                if (!upvalues) client_oom(L);
                pending->prototype->upvalues=(Capacity){upvalues,INITIAL_UPVALUE_BYTES};
            }
        }
        int64_t namesize=(int64_t)strlen(label);
        int64_t modesize=mode ? (int64_t)strlen(mode) : -1;
        if (label==source && (size_t)namesize==len) {
            namesize=-1;
            label=NULL;
        }
        FixedInput contiguous={NULL,source,0,len};
        TextReader reader={read_fn,ud,pending,&lexer};
        int64_t result=exchange_scope(L,text ? "loadreader" : "loadbuffer",namesize,modesize,
                                      source,len,label,mode,read_fn ? parts : &contiguous,
                                      NULL,NULL,&reader);
        if (result<0 && result!=INT64_MIN) {
            if (pending) {
                publish_function(L,-result,pending);
                pending=NULL;
            } else {
                identity(L,-result,LUA_TFUNCTION);
            }
            status=LUA_OK;
        } else {
            status=(int)result;
            if (status==LUA_ERRSYNTAX) (void)lua_tostring(L,-1);
        }
        break;
    }
    }
    L->handler=previous;
    L->reading=reading;
    if (lexer.data) client_resize(L,lexer.data,lexer.bytes,0);
    if (pending) release_function(L,pending);
    while (parts) {
        FixedInput *part=parts;
        parts=part->previous;
        client_resize(L,part,sizeof(*part),0);
    }
    client_resize(L,bytes,capacity,0);
    if (status==LUA_ERRRUN && R("isloadmem",-1,0)) status=LUA_ERRMEM;
    /* Keep only the new function or error above the caller's prefix. */
    if (R("loadend",0,0)>base+1) {
        lua_replace(L,base+1);
        lua_settop(L,base+1);
    }
    return status;
}

int lua_load(lua_State *L,lua_Reader read_fn,void *ud,const char *name,const char *mode) {
    return protected_load(L,read_fn,ud,NULL,0,name,mode);
}

int luaL_loadbufferx(lua_State *L,const char *s,size_t n,const char *name,const char *mode) {
    return protected_load(L,NULL,NULL,s,n,name,mode);
}

int luaL_loadstring(lua_State *L,const char *s) {
    return luaL_loadbufferx(L,s,strlen(s),s,"t");
}

/* A userdata block stays in the host. The worker owns its metatable,
 * user values, reachability and finalizer scheduling. */
void *lua_newuserdatauv(lua_State *L,size_t size,int slots) {
    lua_State *main=owner(L);
    if (slots<0 || slots>65535 || shared(main)->next_object==INT64_MAX) {
        lua_pushliteral(L,"invalid userdata size");lua_error(L);
    }
    size_t offset=userdata_offset((uint16_t)slots,_Alignof(HostAlign));
    size_t bytes=userdata_bytes((uint16_t)slots,_Alignof(HostAlign),size);
    if (!bytes) {
        lua_pushliteral(L,"memory allocation error: block too big");lua_error(L);
    }
    HostObject *obj=retry_resize(L,NULL,LUA_TUSERDATA,bytes);
    if (!obj) client_oom(L);
    int64_t id=publish_userdata(L,obj,bytes,offset);
    void *p=(unsigned char *)obj+offset;
    if (size) memset(p,0,size);
    request(L,"ud",size,slots,(const char *)&id,sizeof(id));
    return p;
}
int lua_getiuservalue(lua_State *L,int i,int n) { return R("getuv",i,n); }
int lua_setiuservalue(lua_State *L,int i,int n) { return R("setuv",i,n); }
void *luaL_testudata(lua_State *L,int i,const char *name) {
    void *p=lua_touserdata(L,i);
    if(!p || !lua_getmetatable(L,i)) return NULL;
    luaL_getmetatable(L,name);
    int same=lua_rawequal(L,-1,-2);
    lua_pop(L,2);
    return same?p:NULL;
}
void *luaL_checkudata(lua_State *L,int i,const char *name) {
    void *p=luaL_testudata(L,i,name);
    if (!p) luaL_typeerror(L, i, name);
    return p;
}

#define MODULE(symbol,name) int symbol(lua_State *L) { request(L,"library",0,0,name,sizeof(name)-1);return 1; }
MODULE(luaopen_base,"_G")
MODULE(luaopen_package,"package")
MODULE(luaopen_coroutine,"coroutine")
MODULE(luaopen_debug,"debug")
MODULE(luaopen_io,"io")
MODULE(luaopen_math,"math")
MODULE(luaopen_os,"os")
MODULE(luaopen_string,"string")
MODULE(luaopen_table,"table")
MODULE(luaopen_utf8,"utf8")

void luaL_requiref(lua_State *L,const char *name,lua_CFunction open_fn,int global) {
    if(lua_getfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE)!=LUA_TTABLE) {
        lua_pop(L,1);lua_newtable(L);lua_pushvalue(L,-1);
        lua_setfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE);
    }
    lua_getfield(L,-1,name);
    if(!lua_toboolean(L,-1)) {
        lua_pop(L,1);
        lua_pushcfunction(L,open_fn);lua_pushstring(L,name);lua_call(L,1,1);
        lua_pushvalue(L,-1);lua_setfield(L,-3,name);
    }
    lua_remove(L,-2);
    if(global) { lua_pushvalue(L,-1);lua_setglobal(L,name); }
}

#include "debug.inc"
#include "buffer.inc"
#include "auxiliary.inc"

#include "threads.inc"
