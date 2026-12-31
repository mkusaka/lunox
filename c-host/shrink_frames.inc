/* The C callbacks below hold records in the list. Lua and library
 * activations have no state here but keep their share of it in use. */
static size_t used_frames(lua_State *L,CallFrame ***slot) {
    size_t used=0;
    *slot=&L->frames;
    while (**slot && (frame_busy(**slot) || used<(size_t)L->levels)) {
        used++;
        *slot=&(**slot)->next;
    }
    return used;
}

/* The first unused record survives a sweep. Subsequent unused
 * records are released in pairs, keeping every other one. */
static size_t sweep_frames(lua_State *L) {
    CallFrame **slot;
    size_t count=used_frames(L,&slot);
    CallFrame *keep=*slot;
    if (!keep || !keep->next) return 0;
    while (keep) {
        count++;
        if (!keep->next) break;
        CallFrame *drop=keep->next;
        keep->next=drop->next;
        client_resize(L,drop,sizeof(*drop),0);
        keep=keep->next;
    }
    return count;
}
static void shrink_frames(lua_State *L) {
    size_t count=sweep_frames(L);
    if (count) request(L,"framebytes",count*sizeof(CallFrame),0,NULL,0);
}

/* Lua shrinks the unused CallInfo suffix when recovering a protected
 * error. A resumed error bypasses the ordinary lua_pcallk return. */
static void recover_frames(lua_State *L,int status) {
    if (status>LUA_YIELD) shrink_frames(L);
}

/* Leave the slot at the end of the list. */
static size_t count_frames(lua_State *L,CallFrame ***end) {
    size_t total=0;
    for (*end=&L->frames;**end;*end=&(**end)->next) total++;
    return total;
}

/* Add records up to the requested count without raising an error.
 * Whatever was acquired before a refusal stays in the list. */
static size_t extend_frames(lua_State *L,size_t target) {
    CallFrame **end;
    size_t total=count_frames(L,&end);
    while (total<target) {
        CallFrame *fresh=client_resize(L,NULL,0,sizeof(*fresh));
        if (!fresh) break;
        *fresh=(CallFrame){0};
        *end=fresh;
        end=&fresh->next;
        total++;
    }
    return total;
}

/* luaD_checkminstack keeps a partially acquired pair after failure.
 * The worker needs the committed size on either outcome. */
static int reserve_frames(lua_State *L,size_t *total) {
    CallFrame **slot;
    size_t used=used_frames(L,&slot);
    if (used>=198) {
        *total=count_frames(L,&slot);
        return 0;
    }
    *total=extend_frames(L,used+2);
    return *total>=used+2;
}
