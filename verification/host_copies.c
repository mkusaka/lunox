/* Check both directions of production rehashing with a small array.
 * Addresses are distinct. Symbolic low bits control every collision. */
#include <assert.h>
#include <limits.h>
#include <string.h>
#include "../c-host/bounds.h"
typedef struct Buffer {
    struct Buffer *next;
    size_t len;
    int64_t id;
} Buffer;
typedef struct {
    Buffer **copies;
    size_t copy_count, copy_capacity;
} lua_State;
#define shared(L) (L)
enum { COPY_BUCKETS=2 };
static Buffer *a[2], *b[4];
static unsigned failures, attempts;

static void *client_resize(lua_State *L,void *p,size_t old,size_t size) {
    assert(p==L->copies && old==L->copy_capacity*sizeof(Buffer *));
    assert(attempts<2);
    if (failures & (1u<<attempts++)) return NULL;
    if (p==a) {
        assert(size==sizeof(b));
        return b;
    }
    assert(p==b && size==sizeof(a));
    return a;
}
#include "../c-host/copy_table.inc"

int main(void) {
    unsigned bits;
    __CPROVER_havoc_object(&bits);
    failures=bits&3u;
    lua_State L={a,0,2};
    Buffer one, two, three;
    int64_t x=4+(bits>>2&3u), y=8+(bits>>4&3u), z=12+(bits>>6&3u);
    publish_copy(&L,&one,x,3);
    publish_copy(&L,&two,y,40);
    publish_copy(&L,&three,z,41);
    assert(L.copy_count==2);
    reserve_copy(&L,41);
    assert(!attempts);
    reserve_copy(&L,1);
    assert(L.copy_capacity==(failures==3 ? 2 : 4));
    assert(attempts==1+(failures&1u));
    if (L.copy_capacity==4) {
        failures=(bits>>8)&1u;
        attempts=0;
        resize_copies(&L,2);
        assert(L.copy_capacity==(failures ? 4 : 2));
    }
    unsigned seen=0;
    for (size_t i=0;i<L.copy_capacity;++i) {
        for (Buffer *p=L.copies[i];p;p=p->next) {
            assert((size_t)p->id%L.copy_capacity==i);
            unsigned flag=p==&one ? 1u : p==&two ? 2u : 4u;
            assert((flag!=4u || p==&three) && !(seen&flag));
            seen|=flag;
        }
    }
    assert(seen==7 && one.id==x && two.id==y && three.id==z);
    assert(one.len==3 && two.len==40 && three.len==41 && L.copy_count==2);
}
