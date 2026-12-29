/* Client-side Lua 5.5 auxiliary buffers. The worker sees one placeholder
 * on the stack. Each grown buffer also belongs to the state, so an error
 * unwinding a C callback never strands a pointer to its automatic storage. */
#include <limits.h>
#include <stdio.h>

#define LUNOX_BUFFER_LIMIT LUNOX_PAYLOAD_LIMIT

static _Noreturn void buffer_error(lua_State *L, const char *message) {
    lua_pushstring(L, message);
    lua_error(L);
    abort();
}

static void buffer_release(luaL_Buffer *b) {
    if (b->b == b->init.b) return;
    Buffer **link = &owner(b->L)->scratch;
    while (*link && (*link)->bytes != b->b) link = &(*link)->next;
    if (!*link) abort();
    Buffer *node = *link;
    *link = node->next;
    client_resize(b->L, node, sizeof(*node) + node->len, 0);
    b->b = b->init.b;
    b->size = sizeof(b->init.b);
    b->n = 0;
}

void luaL_buffinit(lua_State *L, luaL_Buffer *b) {
    b->L = L;
    b->b = b->init.b;
    b->size = sizeof(b->init.b);
    b->n = 0;
    /* Never retain the address of the caller's stack object. */
    lua_pushlightuserdata(L, NULL);
}

static char *buffer_reserve(luaL_Buffer *b, size_t extra, const char *src) {
    if (b->n > b->size || b->size > LUNOX_BUFFER_LIMIT ||
        extra > LUNOX_BUFFER_LIMIT - b->n)
        buffer_error(b->L, "buffer too large");
    size_t total = b->n + extra;
    if (total > b->size) {
        size_t capacity = b->size > LUNOX_BUFFER_LIMIT / 2
                        ? LUNOX_BUFFER_LIMIT : b->size * 2;
        if (capacity < total) capacity = total;
        if (capacity > SIZE_MAX - sizeof(Buffer))
            buffer_error(b->L, "buffer too large");
        Buffer *node = client_resize(b->L, NULL, 0, sizeof(*node) + capacity);
        if (!node) client_oom(b->L);
        node->len = capacity;
        size_t old = b->n;
        memcpy(node->bytes, b->b, old);
        /* Keep the old storage alive if the input aliases the buffer. */
        if (src && extra) memcpy(node->bytes + old, src, extra);
        buffer_release(b);
        node->next = owner(b->L)->scratch;
        owner(b->L)->scratch = node;
        b->b = node->bytes;
        b->size = capacity;
        b->n = old;
    } else if (src && extra) {
        memmove(b->b + b->n, src, extra);
    }
    return b->b + b->n;
}

char *luaL_prepbuffsize(luaL_Buffer *b, size_t size) {
    return buffer_reserve(b, size, NULL);
}

char *luaL_buffinitsize(lua_State *L, luaL_Buffer *b, size_t size) {
    luaL_buffinit(L, b);
    return luaL_prepbuffsize(b, size);
}

void luaL_addlstring(luaL_Buffer *b, const char *s, size_t n) {
    if (n && !s) buffer_error(b->L, "missing input string");
    buffer_reserve(b, n, s);
    b->n += n;
}

void luaL_addstring(luaL_Buffer *b, const char *s) {
    luaL_addlstring(b, s, strlen(s));
}

void luaL_addvalue(luaL_Buffer *b) {
    size_t len = 0;
    const char *s = lua_tolstring(b->L, -1, &len);
    luaL_addlstring(b, s, len);
    lua_pop(b->L, 1);
}

void luaL_pushresult(luaL_Buffer *b) {
    if (b->n > b->size || b->size > LUNOX_BUFFER_LIMIT)
        buffer_error(b->L, "invalid buffer length");
    lua_pushlstring(b->L, b->b, b->n);
    buffer_release(b);
    lua_remove(b->L, -2);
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
