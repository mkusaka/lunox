/* Lua values live in the worker. The unused prefix of the main stack
 * reservation survives every stack resize, including lua_closethread.
 * Recompute the address after any movement. No child or call frame keeps
 * a pointer into this storage. Only indices cross the channel. */
static unsigned char *callback_storage(lua_State *L) {
    if (shared(L)->callbacks) return (unsigned char *)shared(L)->callbacks;
    lua_State *main=owner(L);
    if (!main->stack.data || main->stack.bytes<INITIAL_HANDLES*sizeof(lua_CFunction)) abort();
    return main->stack.data;
}

static lua_CFunction callback_at(lua_State *L,size_t index) {
    lua_CFunction fn;
    memcpy(&fn,callback_storage(L)+index*sizeof(fn),sizeof(fn));
    return fn;
}

static int64_t try_callback_handle(lua_State *L,lua_CFunction fn) {
    GlobalState *g=shared(L);
    for (size_t i=0; i<g->count; ++i)
        if (callback_at(L,i)==fn) return (int64_t)i+1;
    if (g->count==g->callback_capacity) {
        lua_CFunction *p=grow_catalog(L,callback_storage(L),g->count,INITIAL_HANDLES,sizeof(fn));
        if (!p) return 0;
        g->callbacks=p;
        g->callback_capacity=2*g->count;
    }
    memcpy(callback_storage(L)+g->count*sizeof(fn),&fn,sizeof(fn));
    return (int64_t)++g->count;
}
