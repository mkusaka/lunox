/* The first unused record survives a sweep. Subsequent unused
 * records are released in pairs, keeping every other one. */
static void shrink_frames(lua_State *L) {
    CallFrame *keep=L->frames;
    size_t count=0;
    while (keep && keep->handler) { count++; keep=keep->next; }
    if (!keep || !keep->next) return;
    while (keep) {
        count++;
        if (!keep->next) break;
        CallFrame *drop=keep->next;
        keep->next=drop->next;
        client_resize(L,drop,sizeof(*drop),0);
        keep=keep->next;
    }
    request(L,"framebytes",count*sizeof(CallFrame),0,NULL,0);
}
