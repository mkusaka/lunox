/* Exercise the actual auxiliary read buffer with an infallible transport
 * and a single failure injected at any allocation or resize. Symbolic
 * counts cover two 1 KiB blocks above the inline threshold. Chunked
 * reads exercise up to three preparations and the 1.5x growth case. */
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include "../c-host/bounds.h"
#include "../c-host/resize_types.h"

enum { LUA_TUSERDATA=7, LUA_TSTRING=4, LUAL_BUFFERSIZE=1024 };
typedef struct External {
    struct External *next;
    int64_t handle;
    const char *data;
    size_t len;
} External;
typedef struct { External base; int dispose; void *ud; } OwnedExternal;
typedef struct {
    int fd, alloc;
    void *alloc_ud;
    int64_t next_external;
    External *external[HOST_BUCKETS];
} lua_State;
#define shared(L) (L)

static lua_State *owner(lua_State *L) { return L; }
static void *constructor_alloc(lua_State *,int,size_t);
static void *client_resize(lua_State *,void *,size_t,size_t);
static int transfer(int,void *,size_t,int);
#include "../c-host/read_box.inc"

static ReadBox box;
static OwnedExternal out;
static char data[4609];
static size_t live, transferred;
static unsigned reject, attempts;
static int boxed, published;

static void *constructor_alloc(lua_State *L,int tag,size_t bytes) {
    (void)L;
    if (++attempts==reject) return NULL;
    if (tag==LUA_TUSERDATA) {
        assert(!boxed && bytes==sizeof(box));
        boxed=1;
        return &box;
    }
    assert(tag==LUA_TSTRING && bytes==sizeof(out));
    assert(!published && boxed && live);
    published=1;
    return &out;
}

static void *client_resize(lua_State *L,void *p,size_t old,size_t bytes) {
    (void)L;
    assert(boxed);
    if (p==&box) {
        assert(old==sizeof(box) && !bytes);
        boxed=0;
        return NULL;
    }
    assert((p==data && live) || (!p && !live));
    assert(old==live && bytes<=sizeof(data));
    if (bytes && ++attempts==reject) return NULL;
    live=bytes;
    return live ? data : NULL;
}

static int transfer(int fd,void *p,size_t len,int writing) {
    (void)fd;
    assert(!writing && p==data && len<=live && !transferred);
    transferred=len;
    return 1;
}

/* Model a successful registration before entering a caller read.
 * This changes ownership of the header only, never of the byte block. */
static void capture_box(ReadBox *pending) {
    assert(pending==&box && !pending->header.id);
    pending->header=(HostObject){NULL,1,sizeof(*pending),sizeof(HostObject)};
}

int main(void) {
    size_t count,len;
    _Bool full,chunks,capture,preserve;
    __CPROVER_havoc_object(&count);
    __CPROVER_havoc_object(&len);
    __CPROVER_havoc_object(&full);
    __CPROVER_havoc_object(&chunks);
    __CPROVER_havoc_object(&reject);
    __CPROVER_havoc_object(&capture);
    __CPROVER_havoc_object(&preserve);
    __CPROVER_assume(count>1024 && count<=3072);
    __CPROVER_assume(chunks ? len>=1024 && len<4096 :
        len<=count || (preserve && capture && count==1025 && len==1536));
    lua_State state={.alloc=7,.next_external=full ? INT64_MAX : 0};
    data[len]=1;  /* require an explicit terminator at publication */
    ReadBox *pending=NULL;
    int64_t status;
    if (chunks) {
        status=grow_read(&state,&pending,1024);
        assert((status>0)==(reject!=1 && reject!=2));
        if (status>0 && capture) capture_box(pending);
        if (status>0 && len>=2048) {
            assert(status==2049);
            status=grow_read(&state,&pending,2048);
            assert((status>0)==(reject!=3));
        }
        if (status>0 && len>=3072) {
            assert(status==3073);
            status=grow_read(&state,&pending,3072);
            assert((status>0)==(reject!=4));
            if (status>0) assert(status==4609);
        }
        if (status>0) assert((size_t)status==live);
    }
    else {
        status=begin_read(&state,&pending,(int64_t)count);
        assert((status==1)==(reject!=1 && reject!=2));
        if (status==1) assert(live>count);
        if (status>0 && capture) capture_box(pending);
    }
    if (status>0) {
        assert(pending==&box && boxed && live>=len);
        if (live==len) assert(preserve && capture && len==1536);
        size_t prior=live;
        unsigned shrink=attempts+1;
        status=preserve ? publish_box(&state,&pending,len,1)
                        : finish_read(&state,&pending,len);
        assert(transferred==len);
        int refused=prior!=len+1 && reject==shrink;
        assert((status==-1)==refused);
        int retained=refused && preserve && capture;
        assert((!published && live!=0)==retained);
        if (retained) {
            assert(!pending && boxed && !published && !state.external[1]);
            assert(box.header.id==1 && !box.header.offset);
            assert(box.buffer.data==data && box.buffer.bytes==prior && live==prior);
            /* Model the later closer by releasing the still-owned byte block
             * independently of the registered header. A retry is a no-op. */
            drop_read(&state,&box);
            assert(!live && !box.buffer.data && !box.buffer.bytes && boxed);
            drop_read(&state,&box);
            assert(!live && boxed);
        }
        assert((status==1)==(!full && (!reject || reject>attempts)));
    }
    assert(!pending && boxed==(capture && reject!=1 && reject!=2));
    if (boxed) {
        assert(box.header.id==1 && !box.header.offset && box.header.bytes==sizeof(box));
        assert(!box.buffer.data && !box.buffer.bytes);
        /* A later sweep reclaims only the registered header. */
        client_resize(&state,&box,box.header.bytes,0);
        assert(!boxed);
    }
    if (status==1) {
        assert(published && state.external[1]==&out.base);
        assert(out.base.handle==-1 && out.base.data==data);
        assert(out.base.len==len && live==len+1 && !data[len]);
        assert(out.dispose==state.alloc && out.ud==state.alloc_ud);
    }
    else assert(!published && !live && !state.external[1]);
    return 0;
}
