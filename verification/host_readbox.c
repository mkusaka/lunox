/* Exercise the actual auxiliary read buffer with an infallible transport
 * and a single failure injected at any allocation or resize. Symbolic
 * counts cover the first two 1 KiB blocks above the inline threshold. */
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
    External *external[256];
} lua_State;

static lua_State *owner(lua_State *L) { return L; }
static void *constructor_alloc(lua_State *,int,size_t);
static void *client_resize(lua_State *,void *,size_t,size_t);
static int transfer(int,void *,size_t,int);
#include "../c-host/read_box.inc"

static ReadBox box;
static OwnedExternal out;
static char data[3073];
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
    assert(!writing && p==data && len<live && !transferred);
    transferred=len;
    return 1;
}

int main(void) {
    size_t count,len;
    _Bool full;
    __CPROVER_havoc_object(&count);
    __CPROVER_havoc_object(&len);
    __CPROVER_havoc_object(&full);
    __CPROVER_havoc_object(&reject);
    __CPROVER_assume(count>1024 && count<=3072 && len<=count);
    lua_State state={.alloc=7,.next_external=full ? INT64_MAX : 0};
    data[len]=1;  /* require an explicit terminator at publication */
    ReadBox *pending=NULL;
    int64_t status=begin_read(&state,&pending,(int64_t)count);
    assert((status==1)==(reject!=1 && reject!=2));
    if (status==1) {
        assert(pending==&box && boxed && live>count);
        status=finish_read(&state,&pending,len);
        assert(transferred==len);
        assert((status==1)==(!full && (!reject || reject>attempts)));
    }
    assert(!pending && !boxed);
    if (status==1) {
        assert(published && state.external[1]==&out.base);
        assert(out.base.handle==-1 && out.base.data==data);
        assert(out.base.len==len && live==len+1 && !data[len]);
        assert(out.dispose==state.alloc && out.ud==state.alloc_ud);
    }
    else assert(!published && !live && !state.external[1]);
    return 0;
}
