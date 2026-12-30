/* All ordinary IDs, including long strings, share the lookup array.
 * Only short strings contribute to Lua's resize threshold. Detach the
 * chains before reallocating and reinsert into whichever block survives.
 * No string itself moves. The allocator may refuse either direction. */
static void resize_copies(lua_State *main,size_t target) {
    Buffer *pending=NULL;
    for (size_t i=0;i<main->copy_capacity;++i) {
        Buffer *p=main->copies[i];
        while (p) {
            Buffer *next=p->next;
            p->next=pending;
            pending=p;
            p=next;
        }
    }
    size_t width=sizeof(Buffer *);
    Buffer **table=client_resize(main,main->copies,main->copy_capacity*width,target*width);
    if (!table && target>main->copy_capacity)
        table=client_resize(main,main->copies,main->copy_capacity*width,target*width);
    if (table) {
        main->copies=table;
        main->copy_capacity=target;
    }
    memset(main->copies,0,main->copy_capacity*width);
    while (pending) {
        Buffer *p=pending;
        pending=p->next;
        Buffer **slot=&main->copies[p->id % main->copy_capacity];
        p->next=*slot;
        *slot=p;
    }
}

static void reserve_copy(lua_State *main,size_t len) {
    if (!copy_prefix(len) && main->copy_count>=main->copy_capacity &&
        main->copy_capacity<=(size_t)INT_MAX/2)
        resize_copies(main,main->copy_capacity*2);
}

static void shrink_copies(lua_State *main) {
    if (main->copy_capacity>COPY_BUCKETS && main->copy_count<main->copy_capacity/4)
        resize_copies(main,main->copy_capacity/2);
}

static void publish_copy(lua_State *main,Buffer *buf,int64_t id,size_t len) {
    Buffer **slot=&main->copies[id % main->copy_capacity];
    *buf=(Buffer){*slot,len,id};
    *slot=buf;
    if (!copy_prefix(len)) ++main->copy_count;
}
