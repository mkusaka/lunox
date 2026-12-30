/* Single-step checks of the actual C dispatcher with arbitrary slot
 * occupancy. Interleavings are covered separately by the Loom and
 * Verus models. No external Lua headers are required by this harness. */
#include <assert.h>
typedef struct lua_State lua_State;
typedef struct lua_Debug lua_Debug;
typedef void (*lua_Hook)(lua_State *, lua_Debug *);
#include "../c-host/hook_updates.h"

static int arbitrary_int(void) {
    int v;
    __CPROVER_havoc_object(&v);
    return v;
}
static void callback(lua_State *L, lua_Debug *ar) {
    (void)L;
    (void)ar;
}

int main(void) {
    HookSlot slots[HOOK_SLOTS];
    int occupied[HOOK_SLOTS], masks[HOOK_SLOTS], counts[HOOK_SLOTS];
    lua_Hook hooks[HOOK_SLOTS];
    int old = arbitrary_int();
    __CPROVER_assume(old >= 0 && old <= HOOK_SLOTS);
    int first = -1;
    for (int i = 0; i < HOOK_SLOTS; ++i) {
        occupied[i] = arbitrary_int() != 0;
        if (!occupied[i] && first < 0) first = i;
        atomic_init(&slots[i].busy, occupied[i]);
        hooks[i] = slots[i].hook = arbitrary_int() ? callback : NULL;
        masks[i] = slots[i].mask = arbitrary_int();
        counts[i] = slots[i].count = arbitrary_int();
    }
    __CPROVER_assume(!old || occupied[old - 1]);
    atomic_int latest, pending;
    atomic_init(&latest, old);
    atomic_init(&pending, 0);
    int mask = arbitrary_int(), count = arbitrary_int();
    __CPROVER_assume(mask >= 0 && mask <= 15);
    lua_Hook hook = arbitrary_int() ? callback : NULL;
    publish_hook(slots, &latest, &pending, hook, mask, count);
    if (first < 0) {
        assert(atomic_load(&latest) == old && !atomic_load(&pending));
    } else {
        assert(atomic_load(&latest) == first + 1 && atomic_load(&pending));
        HookSlot *reader = take_hook(slots, &latest);
        assert(reader == &slots[first]);
        assert(atomic_load(&reader->busy));
        assert(reader->hook == (mask ? hook : NULL));
        assert(reader->mask == (hook ? mask : 0));
        assert(reader->count == count);
        release_hook(reader);
        assert(!take_hook(slots, &latest));
        if (old) occupied[old - 1] = 0;
    }
    for (int i = 0; i < HOOK_SLOTS; ++i) {
        assert(atomic_load(&slots[i].busy) == occupied[i]);
        if (i != first) {
            assert(slots[i].hook == hooks[i]);
            assert(slots[i].mask == masks[i]);
            assert(slots[i].count == counts[i]);
        }
    }
}
