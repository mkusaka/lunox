static size_t reset_stack_size(lua_State *L) {
    cancel_continuations(L,0);
    reset_records(L->frames);
    L->stack.base_limit=0;
    L->callback_growth=0;
    /* Reset to the base frame. On a refused shrink keep the previous
     * block and capacity, as luaD_reallocstack does. */
    if (L->stack.data) {
        size_t bytes=stack_bytes(1+LUA_MINSTACK);
        void *data=client_resize(L,L->stack.data,L->stack.bytes,bytes);
        if (data) {
            L->stack.data=data; L->stack.bytes=(uint32_t)bytes;
            return bytes;
        }
    }
    return 0;
}
