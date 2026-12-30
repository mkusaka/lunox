/* A fixed Lua binary reader keeps each supplied block alive as long as
 * any resulting function or string. Store only offsets on the wire. */
typedef struct FixedInput {
    struct FixedInput *previous;
    const char *data;
    size_t begin, size;
} FixedInput;

static const char *aux_read(lua_State *,void *,size_t *);

static int64_t fixed_literal(lua_State *L,const FixedInput *part,size_t start,size_t len) {
    /* The internal FILE reader reuses a scratch buffer. Keep a worker
     * copy for this case, never a pointer into that local array. */
    if (!part) return -1;
    while (part && start<part->begin) part=part->previous;
    if (!part) abort();
    size_t offset=fixed_offset(part->begin,part->size,start,len);
    if (offset==SIZE_MAX) abort();
    const char *p=part->data+offset;
    if (p[len]) return -1;
    lua_State *main=owner(L);
    if (shared(main)->next_external==INT64_MAX) return 0;
    External *entry=constructor_alloc(L,LUA_TSTRING,sizeof(*entry));
    if (!entry) return 0;
    int64_t id=++shared(main)->next_external;
    External **head=&shared(main)->external[id%HOST_BUCKETS];
    *entry=(External){*head,id,p,len};
    *head=entry;
    return id;
}
