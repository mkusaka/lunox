#ifndef LUNOX_HOOK_UPDATES_H
#define LUNOX_HOOK_UPDATES_H
#include <stddef.h>
#include <stdatomic.h>

/* A writer, a signal interrupting it, one pending update and a
 * concurrent reader can each own a slot. Publication transfers exclusive
 * access to the payload. The hook itself never leaves the C client. */
enum { HOOK_SLOTS = 4 };
typedef struct {
    atomic_int busy;
    lua_Hook hook;
    int mask, count;
} HookSlot;

static inline void publish_hook(HookSlot *updates, atomic_int *latest, atomic_int *pending,
                                lua_Hook hook, int mask, int count) {
    for (int i=0; i<HOOK_SLOTS; ++i) {
        HookSlot *slot=&updates[i];
        int free_slot=0;
        if (!atomic_compare_exchange_strong(&slot->busy,&free_slot,1)) continue;
        slot->hook=mask ? hook : NULL;
        slot->mask=hook ? (unsigned char)mask : 0;
        slot->count=count;
        int previous=atomic_exchange(latest,i+1);
        if (previous) atomic_store(&updates[previous-1].busy,0);
        atomic_store(pending,1);
        return;
    }
}

static inline HookSlot *take_hook(HookSlot *updates, atomic_int *latest) {
    int index=atomic_exchange(latest,0);
    return index ? &updates[index-1] : NULL;
}

static inline void release_hook(HookSlot *slot) {
    atomic_store(&slot->busy,0);
}
#endif
