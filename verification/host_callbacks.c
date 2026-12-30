/* Exercise the real state-local callback lookup and publication code.
 * Use two inline slots to cover moving the stack, refusing its first
 * overflow and moving the heap block on the next growth. */
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { INITIAL_HANDLES=2 };
typedef struct State lua_State;
typedef int (*lua_CFunction)(lua_State *);
typedef struct {
    size_t count, callback_capacity;
    lua_CFunction *callbacks;
} GlobalState;
struct State {
    lua_State *main;
    struct { void *data; size_t bytes; } stack;
    GlobalState global;
};
static lua_State *owner(lua_State *L) { return L->main; }
static GlobalState *shared(lua_State *L) { return &owner(L)->global; }
static lua_CFunction heap[4], moved[8];
static unsigned deny, attempts;
static void *grow_catalog(lua_State *L,void *data,size_t n,size_t initial,size_t width) {
    assert(initial==2 && width==sizeof(lua_CFunction));
    assert((n==2 && data==owner(L)->stack.data) || (n==4 && data==heap));
    ++attempts;
    if (deny) return NULL;
    if (n==2) {
        memcpy(heap,data,2*sizeof(*heap));
        return heap;
    }
    memcpy(moved,data,4*sizeof(*heap));
    return moved;
}
#include "../c-host/callback_catalog.inc"

static int a(lua_State *L) { (void)L; return 1; }
static int b(lua_State *L) { (void)L; return 2; }
static int c(lua_State *L) { (void)L; return 3; }
static int d(lua_State *L) { (void)L; return 4; }
static int e(lua_State *L) { (void)L; return 5; }

static void check(unsigned mask) {
    lua_CFunction first[2], relocated[2];
    lua_State root={&root,{first,sizeof(first)},{0,2,NULL}};
    lua_State child={.main=&root};
    lua_State *L=(mask&1) ? &child : &root;
    attempts=0;
    assert(try_callback_handle(&root,a)==1);
    assert(try_callback_handle(L,b)==2);
    memcpy(relocated,first,sizeof(first));
    root.stack.data=relocated;
    first[0]=first[1]=e;
    assert(try_callback_handle(L,a)==1 && !attempts);
    deny=mask&2;
    if (deny) {
        assert(!try_callback_handle(L,c));
        assert(root.global.count==2 && root.global.callback_capacity==2);
        assert(!root.global.callbacks && callback_at(L,1)==b);
    }
    deny=0;
    assert(try_callback_handle(&child,c)==3);
    assert(try_callback_handle(L,d)==4);
    assert(root.global.callbacks==heap && root.global.callback_capacity==4);
    deny=mask&4;
    if (deny) {
        assert(!try_callback_handle(L,e));
        assert(root.global.count==4 && root.global.callback_capacity==4);
        assert(root.global.callbacks==heap && callback_at(L,2)==c);
    }
    deny=0;
    assert(try_callback_handle(L,e)==5);
    assert(root.global.callbacks==moved && root.global.callback_capacity==8);
    assert(callback_at(&child,0)==a && callback_at(&root,1)==b);
    assert(callback_at(L,2)==c && callback_at(L,3)==d && callback_at(L,4)==e);
    assert(attempts==2u+!!(mask&2)+!!(mask&4));
}
int main(void) {
#ifdef __CPROVER__
    unsigned mask;
    __CPROVER_havoc_object(&mask);
    check(mask);
#else
    for (unsigned mask=0;mask<8;mask++) check(mask);
#endif
}
