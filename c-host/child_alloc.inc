/* Only between complete requests. An in-flight payload or an outstanding
 * callback acknowledgement must never be interrupted by this exchange. */
static void *retry_resize(lua_State *L,void *ptr,size_t old,size_t bytes) {
    void *result=client_resize(L,ptr,old,bytes);
    if (!result && bytes) {
        request(L,"emergency",0,0,NULL,0);
        result=client_resize(L,ptr,old,bytes);
    }
    return result;
}

/* Charge the initial stack before publishing a new state. The main
 * state is not complete yet, so its first refusal is terminal. */
static int init_stack(lua_State *L, lua_State *caller) {
    size_t bytes=stack_bytes(2*LUA_MINSTACK);
    void *p=caller ? retry_resize(caller,NULL,0,bytes) : client_resize(L,NULL,0,bytes);
    if (!p && !caller && L!=owner(L)) p=client_resize(L,NULL,0,bytes);
    if (!p) return 0;
    L->stack.data=p; L->stack.bytes=(uint32_t)bytes;
    return 1;
}

/* Handles are stable while the Lua thread is reachable. Child handles
 * borrow the socket, allocator and all cross-thread object identities. */
static lua_State *acquire_thread(lua_State *L, int64_t tid, int between_requests) {
    lua_State *main = owner(L);
    if (!tid) return main;
    if (tid < 0) return NULL;
    for (lua_State *t=main->next_thread; t; t=t->next_thread)
        if (t->tid == tid) return t;
    ThreadBox *box = between_requests
        ? retry_resize(L,NULL,LUA_TTHREAD,sizeof(*box))
        : client_resize(L,NULL,LUA_TTHREAD,sizeof(*box));
    if (!box && !between_requests) box=client_resize(L,NULL,LUA_TTHREAD,sizeof(*box));
    if (!box) return NULL;
    memset(box,0,sizeof(*box));
    memcpy(box->extra,lua_getextraspace(main),LUA_EXTRASPACE);
    lua_State *t = &box->state;
    init_hook_updates(t);
    t->main = main;
    if (!init_stack(t,between_requests ? L : NULL)) {
        client_resize(L,box,sizeof(*box),0);
        return NULL;
    }
    t->fd = main->fd;
    t->tid = tid;
    t->next_thread = main->next_thread;
    main->next_thread = t;
    return t;
}
