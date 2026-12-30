/* Large Lua reads reserve a luaL_Buffer box before consuming the file.
 * Nested calls on a caller stream have their own exchange and box.
 * The current exchange owns this one through publication or rejection. */
typedef struct ReadBox {
    HostObject header;
    Capacity buffer;
} ReadBox;

/* After exposure the userdata header belongs to Lua. Its payload is
 * emptied at publication or on failure and survives while referenced. */
static void drop_read(lua_State *L,ReadBox *box) {
    if (box->buffer.data) client_resize(L,box->buffer.data,box->buffer.bytes,0);
    if (box->header.id) {
        box->buffer=(Capacity){0};
        box->header.offset=0;
    } else client_resize(L,box,sizeof(*box),0);
}

static int64_t begin_read(lua_State *L,ReadBox **slot,int64_t count) {
    if (*slot || count<=LUAL_BUFFERSIZE) abort();
    size_t size=aux_capacity(0,(size_t)count,LUAL_BUFFERSIZE,INT64_MAX);
    if (!size) return -2;
    ReadBox *box=constructor_alloc(L,LUA_TUSERDATA,sizeof(*box));
    if (!box) return 0;
    box->header=(HostObject){0};
    box->buffer=(Capacity){client_resize(L,NULL,0,size),size};
    if (!box->buffer.data) {
        client_resize(L,box,sizeof(*box),0);
        return -1;
    }
    *slot=box;
    return 1;
}

/* read_line and read_all prepare another complete block before the
 * next read. Report actual capacity so the VM can skip spare-room checks. */
static int64_t grow_read(lua_State *L,ReadBox **slot,int64_t used) {
    if (!*slot) {
        if (used!=LUAL_BUFFERSIZE) abort();
        int64_t result=begin_read(L,slot,2*LUAL_BUFFERSIZE);
        return result==1 ? (int64_t)(*slot)->buffer.bytes : result;
    }
    ReadBox *box=*slot;
    Capacity old=box->buffer;
    if (used<0 || (size_t)used>old.bytes) abort();
    size_t bytes=aux_capacity((size_t)used,LUAL_BUFFERSIZE,old.bytes,INT64_MAX);
    if (bytes==old.bytes) return (int64_t)bytes;
    void *data=bytes ? client_resize(L,old.data,old.bytes,bytes) : NULL;
    if (!data) {
        *slot=NULL;
        drop_read(L,box);
        return bytes ? -1 : -2;
    }
    box->buffer=(Capacity){data,bytes};
    return (int64_t)bytes;
}

static int64_t publish_box(lua_State *L,ReadBox **slot,size_t len,int preserve) {
    ReadBox *box=*slot;
    /* A formatter can fill the payload exactly. In that case the
     * final resize grows it by one byte for the terminator. */
    if (!box || len>box->buffer.bytes || (!preserve && len==box->buffer.bytes)) abort();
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
    if (!result && shared(main)->next_external<INT64_MAX) {
        OwnedExternal *e=constructor_alloc(L,LUA_TSTRING,sizeof(*e));
        if (e) {
            result=++shared(main)->next_external;
            External **head=&shared(main)->external[result%HOST_BUCKETS];
            char *data=buffer->data;
            data[len]=0;
            *e=(OwnedExternal){{*head,-result,data,len},shared(main)->alloc,shared(main)->alloc_ud};
            *head=&e->base;
            buffer->data=NULL;
        }
    }
    /* A failed shrink leaves the original payload owned by the
     * registered result box. Its close slot releases it on unwind or
     * lua_closethread. Ordinary read exchanges retain no such slot. */
    if (result==-1 && preserve && box->header.id)
        box->header.offset=0;
    else
        drop_read(L,box);
    return result;
}

static int64_t finish_read(lua_State *L,ReadBox **slot,size_t len) {
    return publish_box(L,slot,len,0);
}
