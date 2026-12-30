/* All ordinary IDs, including long strings, share the lookup array.
 * Only short strings contribute to Lua's resize threshold. Detach the
 * chains before reallocating and reinsert into whichever block survives.
 * No string itself moves. The allocator may refuse either direction. */
static void resize_copies(lua_State *main,size_t target) {
    Buffer *pending=NULL;
    for (size_t i=0;i<shared(main)->copy_capacity;++i) {
        Buffer *p=shared(main)->copies[i];
        while (p) {
            Buffer *next=p->next;
            p->next=pending;
            pending=p;
            p=next;
        }
    }
    size_t width=sizeof(Buffer *);
    Buffer **table=client_resize(main,shared(main)->copies,shared(main)->copy_capacity*width,target*width);
    if (!table && target>shared(main)->copy_capacity)
        table=client_resize(main,shared(main)->copies,shared(main)->copy_capacity*width,target*width);
    if (table) {
        shared(main)->copies=table;
        shared(main)->copy_capacity=target;
    }
    /* The surviving block may still point into the detached chains.
     * Clear each head before relinking, including after a failed resize. */
    for (size_t i=0;i<shared(main)->copy_capacity;++i)
        shared(main)->copies[i]=NULL;
    while (pending) {
        Buffer *p=pending;
        pending=p->next;
        Buffer **slot=&shared(main)->copies[p->id % shared(main)->copy_capacity];
        p->next=*slot;
        *slot=p;
    }
}

static void reserve_copy(lua_State *main,size_t len) {
    if (!copy_prefix(len) && shared(main)->copy_count>=shared(main)->copy_capacity &&
        shared(main)->copy_capacity<=(size_t)INT_MAX/2)
        resize_copies(main,shared(main)->copy_capacity*2);
}

static void shrink_copies(lua_State *main) {
    if (shared(main)->copy_capacity>COPY_BUCKETS && shared(main)->copy_count<shared(main)->copy_capacity/4)
        resize_copies(main,shared(main)->copy_capacity/2);
}

static void publish_copy(lua_State *main,Buffer *buf,int64_t id,size_t len) {
    Buffer **slot=&shared(main)->copies[id % shared(main)->copy_capacity];
    *buf=(Buffer){*slot,len,id};
    *slot=buf;
    if (!copy_prefix(len)) ++shared(main)->copy_count;
}
