lua_State *lua_newthread(lua_State *L) {
    /* The completed request has rooted the new child on L. Issue any
     * emergency request through L before publishing its C wrapper. */
    int64_t tid=R("newthread",0,0);
    lua_State *t=acquire_thread(L,tid,1);
    if (!t && tid>=0) client_oom(L);
    return t;
}
lua_State *lua_tothread(lua_State *L,int idx) { return thread_state(L,R("tothread",idx,0)); }
int lua_pushthread(lua_State *L) { return (int)R("pushthread",0,0); }
int lua_status(lua_State *L) { return L->hook_yielded ? LUA_YIELD : (int)R("status",0,0); }
void lua_xmove(lua_State *from,lua_State *to,int n) {
    if (from==to || !n) return;
    if (owner(from)!=owner(to) || n<0) abort();
    request(from,"xout",n,0,NULL,0);
    request(to,"xin",0,0,NULL,0);
}
int lua_resume(lua_State *L,lua_State *from,int nargs,int *nresults) {
    if(from && owner(from)!=owner(L)) abort();
    int status=(int)R("resume",nargs,0);
    if (L->resume_count==-1 && status==LUA_ERRRUN) return status;
    if (L->resume_count<0 || L->resume_count>INT_MAX) abort();
    *nresults=(int)L->resume_count;
    return status;
}
int lua_closethread(lua_State *L,lua_State *from) {
    if(from && owner(from)!=owner(L)) abort();
    int status=(int)R("reset",0,0);
    cancel_continuations(L,0);
    L->stack.base_limit=0;
    L->callback_growth=0;
    /* Reset to the base frame. On a refused shrink keep the previous
     * block and capacity, as luaD_reallocstack does. */
    if (L->stack.data) {
        size_t bytes=stack_bytes(1+LUA_MINSTACK);
        void *data=client_resize(L,L->stack.data,L->stack.bytes,bytes);
        if (data) {
            L->stack.data=data; L->stack.bytes=(uint32_t)bytes;
            R("stackbytes",bytes,0);
        }
    }
    return status;
}
int lua_yieldk(lua_State *L,int n,lua_KContext ctx,lua_KFunction k) {

    if(!L->handler || !lua_isyieldable(L))
        return luaL_error(L, L->tid ? "attempt to yield across a C-call boundary"
                                    : "attempt to yield from outside a coroutine");
    /* A line or count hook returns to the interrupted instruction. It
     * cannot supply results or install a continuation of its own. */
    if (L->yieldable_hook) {
        if (n || k) return luaL_error(L,"invalid hook yield");
        L->hook_yielded=1;
        return 0;
    }
    L->yield_count=n;
    L->continuation=k ? save_k(L,k,ctx) : 0;
    longjmp(*L->handler,2);
}
