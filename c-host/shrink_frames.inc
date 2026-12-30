/* The first unused record survives a sweep. Subsequent unused
 * records are released in pairs, keeping every other one. */
static size_t sweep_frames(lua_State *L) {
    CallFrame *keep=L->frames;
    size_t count=0;
    while (keep && frame_busy(keep)) { count++; keep=keep->next; }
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

/* luaD_checkminstack keeps a partially acquired pair after failure.
 * The worker needs the committed size on either outcome. */
static int reserve_frames(lua_State *L,size_t *total) {
    CallFrame **slot=&L->frames;
    size_t depth=0;
    while (*slot && frame_busy(*slot)) { depth++; slot=&(*slot)->next; }
    *total=depth;
    while (*slot) {
        (*total)++;
        slot=&(*slot)->next;
    }
    if (depth>=198) return 0;
    while (*total<depth+2) {
        CallFrame *fresh=client_resize(L,NULL,0,sizeof(*fresh));
        if (!fresh) return 0;
        *fresh=(CallFrame){0};
        *slot=fresh;
        slot=&fresh->next;
        (*total)++;
    }
    return 1;
}
