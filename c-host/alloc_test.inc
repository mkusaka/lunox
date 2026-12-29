#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

typedef union { max_align_t align; size_t size; } Allocation;
typedef struct { size_t live; int reject; } Ledger;

static void *tracked_alloc(void *ud, void *ptr, size_t old, size_t size) {
    Ledger *ledger = ud;
    Allocation *block = ptr ? (Allocation *)ptr-1 : NULL;
    if (block) assert(block->size == old);
    if (!size) {
        if (block) {
            assert(ledger->live);
            --ledger->live;
            free(block);
        }
        return NULL;
    }
    if (ledger->reject || size > SIZE_MAX-sizeof(Allocation)) return NULL;
    int fresh = !ptr;
    Allocation *p = realloc(block, sizeof(Allocation)+size);
    if (!p) return NULL;
    if (fresh) ++ledger->live;
    p->size = size;
    return p+1;
}

static void *switched_alloc(void *ud, void *ptr, size_t old, size_t size) {
    return tracked_alloc(ud, ptr, old, size);
}

static int alloc_callback(lua_State *L) {
    lua_pushliteral(L,"ok");
    return 1;
}

static int fail_external(lua_State *L) {
    void *ud = NULL;
    lua_getallocf(L, &ud);
    Ledger *strings = lua_touserdata(L, 1);
    char *s = tracked_alloc(strings, NULL, 0, 101);
    assert(s);
    memset(s, 0, 101);
    ((Ledger *)ud)->reject = 1;
    lua_pushexternalstring(L, s, 100, tracked_alloc, strings);
    return 1;
}

static const char *fail_reader(lua_State *L, void *ud, size_t *len) {
    assert(!lua_isyieldable(L));
    int *step = ud;
    if ((*step)++ == 0) {
        *len = 7;
        return "return ";
    }
    lua_pushliteral(L, "temporary");
    lua_pushliteral(L, "reader failed");
    lua_error(L);
    return NULL;
}

static int resume_owned(lua_State *L, int status, lua_KContext ctx) {
    assert(status == LUA_YIELD && ctx == 19);
    lua_pushinteger(L, ctx);
    return 1;
}

static int suspend_owned(lua_State *L) {
    int step = 0;
    assert(lua_isyieldable(L));
    assert(lua_load(L, fail_reader, &step, "=reader", "t") == LUA_ERRRUN);
    lua_pop(L, 1);
    assert(lua_isyieldable(L));
    return lua_yieldk(L, 0, 19, resume_owned);
}

static void suspend_thread(lua_State *L, lua_State *t) {
    int count = -1;
    lua_pushcfunction(t, suspend_owned);
    assert(lua_resume(t, L, 0, &count) == LUA_YIELD && count == 0);
}

static void alloc_test(void) {
    Ledger state = {0,1}, strings = {0,0};
    unsigned seed = luaL_makeseed(NULL);
    assert(!lua_newstate(tracked_alloc, &state, seed));
    assert(!state.live);
    state.reject = 0;
    lua_State *L = lua_newstate(tracked_alloc, &state, seed);
    assert(L && state.live);
    void *ud = NULL;
    assert(lua_getallocf(L, &ud) == tracked_alloc && ud == &state);
    lua_setallocf(L, switched_alloc, &state);
    assert(lua_getallocf(L, NULL) == switched_alloc);
    (void)luaL_makeseed(L);
    void *raw = luaL_alloc(NULL, NULL, 0, 24);
    assert(raw && !luaL_alloc(NULL, raw, 24, 0));

    int step = 0;
    lua_pushinteger(L, 27);
    assert(lua_load(L, fail_reader, &step, "=reader", "t") == LUA_ERRRUN);
    assert(step == 2 && lua_gettop(L) == 2 && lua_tointeger(L, 1) == 27);
    assert(!strcmp(lua_tostring(L, 2), "reader failed"));
    lua_pop(L, 2);
    lua_pushcfunction(L, fail_external);
    lua_pushlightuserdata(L, &strings);
    int status = lua_pcall(L, 1, 1, 0);
    state.reject = 0;
    assert(status != LUA_OK && !strings.live);
    lua_pop(L, 1);
    lua_pushcfunction(L, alloc_callback);
    lua_call(L, 0, 1);
    assert(!strcmp(lua_tostring(L,-1),"ok"));
    lua_pushlightuserdata(L, &state);
    assert(lua_newuserdatauv(L, 21, 0));
    assert(lua_newuserdatauv(L, 0, 0));
    luaL_Buffer b;
    char *bytes = luaL_buffinitsize(L, &b, 2*LUAL_BUFFERSIZE);
    memset(bytes, 'a', 2*LUAL_BUFFERSIZE);
    luaL_pushresultsize(&b, 2*LUAL_BUFFERSIZE);
    assert(lua_rawlen(L,-1) == 2*LUAL_BUFFERSIZE);
    static const char borrowed[] = "borrowed";
    assert(lua_pushexternalstring(L, borrowed, sizeof(borrowed)-1, NULL, NULL) == borrowed);
    for (size_t n=3; n<=96; n*=32) {
        char *s = tracked_alloc(&strings, NULL, 0, n+1);
        assert(s);
        memset(s, 'b', n);
        s[1] = s[n] = 0;
        assert(lua_pushexternalstring(L, s, n, tracked_alloc, &strings) == s);
        size_t len = 0;
        assert(lua_tolstring(L, -1, &len) == s && len == n);
    }
    memset(lua_getextraspace(L), 0x5a, LUA_EXTRASPACE);
    lua_State *t = lua_newthread(L);
    assert(t && t != L && t == lua_tothread(L, -1));
    assert(!memcmp(lua_getextraspace(t), lua_getextraspace(L), LUA_EXTRASPACE));
    memset(lua_getextraspace(t), 0, LUA_EXTRASPACE);
    assert(memcmp(lua_getextraspace(t), lua_getextraspace(L), LUA_EXTRASPACE));
    assert(lua_getallocf(t, &ud) == switched_alloc && ud == &state);
    lua_setallocf(t, tracked_alloc, &state);
    assert(lua_getallocf(L, NULL) == tracked_alloc);
    void *object = lua_newuserdatauv(t, 96, 0);
    lua_pushlightuserdata(t, &strings);
    lua_pushcfunction(t, alloc_callback);
    const char *interned = lua_pushliteral(t, "shared");
    lua_xmove(t, L, 4);
    assert(lua_touserdata(L, -4) == object);
    assert(lua_touserdata(L, -3) == &strings);
    assert(lua_tocfunction(L, -2) == alloc_callback);
    assert(lua_tostring(L, -1) == interned);
    lua_pop(L, 1);
    lua_xmove(L, t, 1);
    lua_call(t, 0, 1);
    assert(!strcmp(lua_tostring(t, -1), "ok"));
    lua_settop(L, 0);
    lua_State *cancel = lua_newthread(L), *keep = lua_newthread(L);
    suspend_thread(L, keep);
    for (int i=0; i<8; i++) {
        suspend_thread(L, cancel);
        assert(lua_closethread(cancel, L) == LUA_OK);
    }
    int count = -1;
    assert(lua_resume(keep, L, 0, &count) == LUA_OK && count == 1);
    assert(lua_tointeger(keep, -1) == 19);
    /* This final continuation must be discarded by closing the state. */
    suspend_thread(L, cancel);
    lua_close(cancel);
    assert(!state.live && !strings.live);
}
