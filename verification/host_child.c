/* Production child construction with a projected state, a single live
 * sibling and a returning transport. Each of four attempts can fail. */
#include <assert.h>
#include <string.h>
#include "../c-host/bounds.h"
#include "../c-host/resize_types.h"

enum { LUA_MINSTACK=20, LUA_TTHREAD=8, LUA_EXTRASPACE=8 };
typedef struct lua_State {
    struct lua_State *main, *next_thread;
    int64_t tid;
    int fd;
    Capacity stack;
} lua_State;
typedef struct { unsigned char extra[8]; lua_State state; } ThreadBox;
static ThreadBox parent, child;
static lua_State sibling;
static unsigned mask, attempts, requests;
static int held, stacked, prefix;
static unsigned char stack[720];

static lua_State *owner(lua_State *L) { return L->main ? L->main : L; }
static void init_hook_updates(lua_State *L) { assert(L==&child.state); }
static void *lua_getextraspace(lua_State *L) {
    assert(L==&parent.state);
    return parent.extra;
}

static void *client_resize(lua_State *L,void *ptr,size_t old,size_t bytes) {
    assert(owner(L)==&parent.state && parent.state.next_thread==&sibling);
    if (ptr) {
        assert(ptr==&child && old==sizeof(child) && !bytes && held && !stacked);
        held=0;
        return NULL;
    }
    assert(attempts<4);
    if (mask & (1u << attempts++)) return NULL;
    if (old==LUA_TTHREAD) {
        assert(!held && bytes==sizeof(child));
        held=1;
        prefix=(int)attempts;
        return &child;
    }
    assert(held && !stacked && !old && bytes==sizeof(stack));
    stacked=1;
    return stack;
}

static int64_t request(lua_State *L,const char *op,int64_t a,int64_t b,const char *p,size_t n) {
    assert(L==&sibling && op[0]=='e' && !a && !b && !p && !n);
    assert(!stacked && parent.state.next_thread==&sibling);
    assert((!held && attempts==1) || (held && attempts==(unsigned)prefix+1));
    ++requests;
    return 0;
}
#include "../c-host/child_alloc.inc"

int main(void) {
    unsigned choice;
    __CPROVER_havoc_object(&choice);
    __CPROVER_havoc_object(&parent.extra);
    mask=choice&15u;
    int direct=(choice&16u)!=0;
    sibling.main=&parent.state;
    sibling.tid=1;
    parent.state.fd=7;
    parent.state.next_thread=&sibling;
    assert(acquire_thread(&sibling,0,direct)==&parent.state);
    assert(acquire_thread(&sibling,1,direct)==&sibling);
    assert(!acquire_thread(&sibling,-1,direct) && !attempts);
    lua_State *t=acquire_thread(&sibling,2,direct);
    unsigned first=1u+(mask&1u);
    unsigned second=(mask&3u)==3 ? 0 : 1u+((mask>>first)&1u);
    int success=second && ((mask>>first)&3u)!=3;
    assert(attempts==first+second);
    assert(requests==(direct ? (first==2)+(unsigned)(second==2) : 0u));
    assert(held==success && stacked==success);
    if (success) {
        assert(t==&child.state && t->main==&parent.state && t->tid==2 && t->fd==7);
        assert(t->stack.data==stack && t->stack.bytes==720);
        assert(!memcmp(parent.extra,child.extra,8));
        assert(parent.state.next_thread==t && t->next_thread==&sibling);
        assert(acquire_thread(&sibling,2,direct)==t && attempts==first+second);
    } else assert(!t && parent.state.next_thread==&sibling);
    return 0;
}
