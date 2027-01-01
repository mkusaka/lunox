/* Execute the public adapter's actual two-part transaction. The identity
 * catalog has one entry. Old and new live allocations are disjoint tokens.
 * Their requested byte counts are symbolic and checked at every release. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include "../c-host/resize_types.h"

enum { LUA_TTABLE = 5, luaL_alloc = 1 };
typedef struct { int alloc; } lua_State;
static lua_State *owner(lua_State *L) { return L; }

static ObjectAddress object;
static Identity *entry;
static unsigned char tokens[4];
static size_t live[4];
static int attempts, reject, created;

static Identity **identity_slot(lua_State *L, int64_t id) {
    (void)L;
    assert(id == 3);
    return &entry;
}

static void *constructor_alloc(lua_State *L, int tag, size_t bytes) {
    (void)L;
    assert(bytes && attempts < 3);
    if (++attempts == reject) return NULL;
    if (tag == LUA_TTABLE) {
        assert(!entry && bytes == sizeof(object));
        return &object;
    }
    assert(tag == 0 && created < 2);
    int i = 2 + created++;
    live[i] = bytes;
    return &tokens[i];
}

static void client_resize(lua_State *L, void *data, size_t bytes, size_t target) {
    (void)L;
    assert(!target && bytes);
    for (int i = 0; i < 4; ++i) {
        if (data == &tokens[i]) {
            assert(live[i] == bytes);
            live[i] = 0;
            return;
        }
    }
    assert(0);
}

static void release_identity(lua_State *L, Identity **slot) {
    (void)L;
    assert(*slot == &object.identity);
    assert(!object.capacity[0].data && !object.capacity[1].data);
    *slot = NULL;
}

#define shared(L) owner(L)
#include "../c-host/resize.inc"

static void transaction(size_t hash, size_t array, size_t h, size_t a,
                        int existing, int custom, int parser, int deny, int confirm) {
    lua_State L = {.alloc = !custom};
    int backed = custom || parser;
    object = (ObjectAddress){.identity = {NULL, 3}};
    entry = existing ? &object.identity : NULL;
    attempts = created = 0;
    reject = deny;
    size_t old[] = {existing ? hash : 0, existing ? array : 0};
    uint64_t layout[] = {h, a};
    for (int i = 0; i < 2; ++i) {
        live[i + 2] = 0;
        live[i] = old[i];
        if (old[i]) object.capacity[i] = (Capacity){&tokens[i], old[i]};
    }
    PendingResize pending = {0};
    int ok = begin_resize(&L, &pending, 3, layout, constructor_alloc, parser);
    int required = !existing + (backed && h != 0) + (backed && a && a != old[1]);
    assert(ok == (deny == 0 || deny > required));
    if (ok) {
        assert(pending.address == &object && pending.id == 3);
        for (int i = 0; i < 2; ++i) assert(live[i] == old[i]);
        finish_resize(&L, &pending, confirm);
    }
    int commit = ok && confirm;
    assert(!pending.address && !pending.id && !pending.fresh);
    assert((entry != NULL) == (existing || commit));
    if (entry) assert(entry == &object.identity && entry->id == 3);
    for (int i = 0; i < 2; ++i) {
        Capacity part = object.capacity[i];
        size_t expected = !commit ? old[i] : (backed ? (size_t)layout[i] : 0);
        assert(part.bytes == expected);
        assert((part.data != NULL) == (expected != 0));
        if (!commit || (backed && i == 1 && array == a && existing))
            assert(part.data == (old[i] ? &tokens[i] : NULL));
        else if (expected)
            assert(part.data == &tokens[2] || part.data == &tokens[3]);
    }
    for (int i = 0; i < 4; ++i) {
        int references = 0;
        for (int j = 0; j < 2; ++j) {
            Capacity part = object.capacity[j];
            if (part.data == &tokens[i]) {
                assert(part.bytes == live[i]);
                ++references;
            }
        }
        assert(references == (live[i] != 0));
    }
}

#ifdef VERIFY_RESIZE
static size_t any_size(void) {
    size_t n;
    __CPROVER_havoc_object(&n);
    return n;
}
int main(void) {
    transaction(any_size(), any_size(), any_size(), any_size(),
                any_size() != 0, any_size() != 0, any_size() != 0,
                (int)(any_size() % 4), any_size() != 0);
}
#else
int main(void) {
    const size_t cases[] = {0, 1, 31, 1024, SIZE_MAX};
    for (int i = 0; i < 625; ++i)
        for (int b = 0; b < 64; ++b)
            transaction(cases[i % 5], cases[(i / 5) % 5], cases[(i / 25) % 5],
                        cases[i / 125], b & 1, (b >> 1) & 1, (b >> 2) & 1,
                        (b >> 3) & 3, b >> 5);
}
#endif
