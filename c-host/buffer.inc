/* Lua 5.5 buffer placeholders become closeable userdata on first growth.
 * Only the caller owns the mutable bytes. The worker tracks stack slots. */
#include <limits.h>
#include <stdio.h>

#define LUNOX_BUFFER_LIMIT LUNOX_PAYLOAD_LIMIT

static _Noreturn void buffer_error(lua_State *L, const char *message) {
    lua_pushstring(L, message);
    lua_error(L);
    abort();
}

/* The normal close path and the finalizer may both run. Sweeping a
 * userdata whose metatable was removed also releases any remaining bytes. */
static int close_buffer(lua_State *L) {
    int64_t id=R("udid",1,0);
    if (id>0) release_box(L,*object_slot(L,id));
    return 0;
}

static Capacity *buffer_box(luaL_Buffer *b,int slot) {
    lua_State *L=b->L;
    if (b->b==b->init.b) {
        slot=lua_absindex(L,slot);
        Capacity *box=lua_newuserdatauv(L,sizeof(*box),0);
        *box=(Capacity){0};
        HostObject *obj=*object_slot(L,R("udid",-1,0));
        if (obj->offset!=sizeof(*obj)) abort();
        obj->offset=0;
        if (luaL_getmetatable(L,"_UBOX*")!=LUA_TTABLE) {
            lua_pop(L,1);
            lua_createtable(L,0,2);
            lua_pushcfunction(L,close_buffer);
            lua_setfield(L,-2,"__close");
            lua_pushcfunction(L,close_buffer);
            lua_setfield(L,-2,"__gc");
            lua_pushvalue(L,-1);
            lua_setfield(L,LUA_REGISTRYINDEX,"_UBOX*");
        }
        lua_setmetatable(L,-2);
        lua_replace(L,slot);
        lua_toclose(L,slot);
        return box;
    }
    int64_t id=R("udid",slot,0);
    if (!id) buffer_error(L,"missing buffer");
    HostObject *obj=*object_slot(L,id);
    if (obj->offset) buffer_error(L,"invalid buffer");
    return (Capacity *)(obj+1);
}

static char *buffer_resize(lua_State *L,Capacity *box,size_t size) {
    if (box->bytes!=size) {
        void *p=client_resize(L,box->data,box->bytes,size);
        if (!p) client_oom(L);
        *box=(Capacity){p,size};
    }
    return box->data;
}

void luaL_buffinit(lua_State *L, luaL_Buffer *b) {
    b->L = L;
    b->b = b->init.b;
    b->size = sizeof(b->init.b);
    b->n = 0;
    lua_pushlightuserdata(L,b);
}

static char *buffer_reserve(luaL_Buffer *b,size_t extra,int slot) {
    if (b->n>b->size || b->size>LUNOX_BUFFER_LIMIT || extra>=LUNOX_BUFFER_LIMIT-b->n)
        buffer_error(b->L,"resulting string too large");
    if (extra>b->size-b->n) {
        size_t capacity=b->size;
        if (capacity<=LUNOX_BUFFER_LIMIT/3*2) capacity+=capacity/2;
        size_t need=b->n+extra+1;
        if (capacity<need) capacity=need;
        int local=b->b==b->init.b;
        Capacity *box=buffer_box(b,slot);
        char *data=buffer_resize(b->L,box,capacity);
        if (local) memcpy(data,b->init.b,b->n);
        b->size=capacity;
        b->b=data;
    }
    return b->b+b->n;
}

char *luaL_prepbuffsize(luaL_Buffer *b, size_t size) {
    return buffer_reserve(b,size,-1);
}

char *luaL_buffinitsize(lua_State *L, luaL_Buffer *b, size_t size) {
    luaL_buffinit(L, b);
    return luaL_prepbuffsize(b, size);
}

void luaL_addlstring(luaL_Buffer *b, const char *s, size_t n) {
    if (!n) return;
    if (!s) buffer_error(b->L,"missing input string");
    uintptr_t source=(uintptr_t)s,base=(uintptr_t)b->b;
    size_t offset=source>=base ? source-base : SIZE_MAX;
    int alias=offset<b->size && n<=b->size-offset;
    char *dst=buffer_reserve(b,n,-1);
    memmove(dst,alias ? b->b+offset : s,n);
    b->n+=n;
}

void luaL_addstring(luaL_Buffer *b, const char *s) {
    luaL_addlstring(b, s, strlen(s));
}

void luaL_addvalue(luaL_Buffer *b) {
    size_t len = 0;
    const char *s = lua_tolstring(b->L, -1, &len);
    if (len) {
        char *dst=buffer_reserve(b,len,-2);
        memcpy(dst,s,len);
        b->n+=len;
    }
    lua_pop(b->L, 1);
}

void luaL_pushresult(luaL_Buffer *b) {
    if (b->n > b->size || b->size > LUNOX_BUFFER_LIMIT)
        buffer_error(b->L, "invalid buffer length");
    lua_State *L=b->L;
    if (b->b==b->init.b) {
        lua_pushlstring(L,b->b,b->n);
    } else {
        Capacity *box=buffer_box(b,-1);
        size_t len=b->n;
        char *data=buffer_resize(L,box,len+1);
        data[len]=0;
        void *ud;
        lua_Alloc dispose=lua_getallocf(L,&ud);
        /* The external API owns the allocation even if it raises. */
        *box=(Capacity){0};
        lua_pushexternalstring(L,data,len,dispose,ud);
        lua_closeslot(L,-2);
        lua_gc(L,LUA_GCSTEP,len);
    }
    lua_remove(L,-2);
}

void luaL_pushresultsize(luaL_Buffer *b, size_t n) {
    if (b->n > b->size || n > b->size - b->n)
        buffer_error(b->L, "invalid buffer length");
    b->n += n;
    luaL_pushresult(b);
}

void luaL_addgsub(luaL_Buffer *b, const char *s, const char *pattern, const char *replacement) {
    size_t len = strlen(pattern);
    if (!len) buffer_error(b->L, "empty replacement pattern");
    const char *match;
    while ((match = strstr(s, pattern))) {
        luaL_addlstring(b, s, (size_t)(match - s));
        luaL_addstring(b, replacement);
        s = match + len;
    }
    luaL_addstring(b, s);
}

const char *luaL_gsub(lua_State *L, const char *s, const char *pattern, const char *replacement) {
    luaL_Buffer b;
    luaL_buffinit(L, &b);
    luaL_addgsub(&b, s, pattern, replacement);
    luaL_pushresult(&b);
    return lua_tostring(L, -1);
}

const char *luaL_tolstring(lua_State *L, int i, size_t *len) {
    i = lua_absindex(L, i);
    if (luaL_callmeta(L, i, "__tostring")) {
        if (!lua_isstring(L, -1))
            luaL_error(L, "'__tostring' must return a string");
    } else {
        switch (lua_type(L, i)) {
        case LUA_TNUMBER:
        case LUA_TSTRING:
            /* Convert the duplicate, preserving the original number. */
            lua_pushvalue(L, i);
            break;
        case LUA_TBOOLEAN:
            lua_pushstring(L, lua_toboolean(L, i) ? "true" : "false");
            break;
        case LUA_TNIL:
            lua_pushliteral(L, "nil");
            break;
        default: {
            int type = luaL_getmetafield(L, i, "__name");
            const char *kind = type == LUA_TSTRING ? lua_tostring(L, -1) : luaL_typename(L, i);
            char suffix[64];
            int n = snprintf(suffix, sizeof(suffix), ": %p", (void *)lua_topointer(L, i));
            if (n < 0 || (size_t)n >= sizeof(suffix))
                buffer_error(L, "cannot format pointer");
            luaL_Buffer b;
            luaL_buffinit(L, &b);
            luaL_addstring(&b, kind);
            luaL_addlstring(&b, suffix, (size_t)n);
            luaL_pushresult(&b);
            if (type != LUA_TNIL) lua_remove(L, -2);
            break;
        }
        }
    }
    return lua_tolstring(L, -1, len);
}

int luaL_getsubtable(lua_State *L, int i, const char *name) {
    i = lua_absindex(L, i);
    if (lua_getfield(L, i, name) == LUA_TTABLE) return 1;
    lua_pop(L, 1);
    lua_newtable(L);
    lua_pushvalue(L, -1);
    lua_setfield(L, i, name);
    return 0;
}

int luaL_checkoption(lua_State *L, int i, const char *def, const char *const choices[]) {
    const char *s = def ? luaL_optstring(L, i, def) : luaL_checkstring(L, i);
    for (int j = 0; choices[j]; ++j) {
        if (!strcmp(s, choices[j])) return j;
        if (j == INT_MAX) buffer_error(L, "too many options");
    }
    return luaL_argerror(L, i, lua_pushfstring(L, "invalid option '%s'", s));
}

#undef LUNOX_BUFFER_LIMIT
