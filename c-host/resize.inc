/* An approved rehash holds both layouts until the VM has reserved its
 * own storage. Only the array can be reused across a rehash. */
typedef struct {
    ObjectAddress *address;
    Capacity replacement[2];
    int64_t id;
    int fresh;
} PendingResize;

static void finish_resize(lua_State *L,PendingResize *pending,int commit) {
    for (int i=0; i<2; ++i) {
        Capacity *slot=&pending->address->capacity[i];
        Capacity part=pending->replacement[i];
        if (part.data==slot->data) continue;
        if (commit) {
            Capacity old=*slot;
            *slot=part;
            part=old;
        }
        if (part.data) client_resize(L,part.data,part.bytes,0);
    }
    if (pending->fresh && !commit)
        release_identity(L,identity_slot(L,pending->id));
    *pending=(PendingResize){0};
}

static int begin_resize(lua_State *L,PendingResize *pending,int64_t id,uint64_t layout[2],
                        void *(*allocate)(lua_State *,int,size_t),int parser) {
    Identity **slot=identity_slot(L,id);
    ObjectAddress *address=(ObjectAddress *)*slot;
    /* An earlier lua_topointer could have failed after the peer
     * assigned its wire ID. Publish a local address on this retry. */
    int fresh=!address;
    if (fresh) {
        address=allocate(L,LUA_TTABLE,sizeof(*address));
        if (!address) return 0;
        *address=(ObjectAddress){.identity={NULL,id}};
        *slot=&address->identity;
    }
    if (address->identity.id!=id) abort();
    *pending=(PendingResize){.address=address,.id=id,.fresh=fresh};
    /* Parser anchors can outlive a reader's allocator change. Keep the
     * backing that the worker's parser layout describes. */
    if (!parser && shared(L)->alloc==luaL_alloc) return 1;
    for (int i=0; i<2; ++i) {
        if (!layout[i]) continue;
        if (i==1 && layout[i]==address->capacity[i].bytes) {
            pending->replacement[i]=address->capacity[i];
            continue;
        }
        void *part=layout[i]<=SIZE_MAX ? allocate(L,0,(size_t)layout[i]) : NULL;
        if (!part) {
            finish_resize(L,pending,0);
            return 0;
        }
        pending->replacement[i]=(Capacity){part,(size_t)layout[i]};
    }
    return 1;
}
