/* Large Lua reads reserve a luaL_Buffer box before consuming the file.
 * No Lua APIs are callable until the current request returns. The only
 * intervening messages are standard input transfers. */
typedef struct ReadBox {
    HostObject header;
    Capacity buffer;
} ReadBox;

static int64_t begin_read(lua_State *L,ReadBox **slot,int64_t count) {
    if (*slot || count<=LUAL_BUFFERSIZE) abort();
    size_t size=aux_capacity(0,(size_t)count,LUAL_BUFFERSIZE,INT64_MAX);
    if (!size) return -2;
    ReadBox *box=constructor_alloc(L,LUA_TUSERDATA,sizeof(*box));
    if (!box) return 0;
    box->buffer=(Capacity){client_resize(L,NULL,0,size),size};
    if (!box->buffer.data) {
        client_resize(L,box,sizeof(*box),0);
        return -1;
    }
    *slot=box;
    return 1;
}

static int64_t finish_read(lua_State *L,ReadBox **slot,size_t len) {
    ReadBox *box=*slot;
    if (!box || len>=box->buffer.bytes) abort();
    *slot=NULL;
    if (len && !transfer(L->fd,box->buffer.data,len,0)) abort();
    Capacity *buffer=&box->buffer;
    int64_t result=0;
    if (len+1!=buffer->bytes) {
        void *data=client_resize(L,buffer->data,buffer->bytes,len+1);
        if (data) *buffer=(Capacity){data,len+1};
        else result=-1;
    }
    lua_State *main=owner(L);
    if (!result && main->next_external<INT64_MAX) {
        OwnedExternal *e=constructor_alloc(L,LUA_TSTRING,sizeof(*e));
        if (e) {
            result=++main->next_external;
            External **head=&main->external[result%256];
            char *data=buffer->data;
            data[len]=0;
            *e=(OwnedExternal){{*head,-result,data,len},main->alloc,main->alloc_ud};
            *head=&e->base;
            buffer->data=NULL;
        }
    }
    if (buffer->data) client_resize(L,buffer->data,buffer->bytes,0);
    client_resize(L,box,sizeof(*box),0);
    return result;
}
