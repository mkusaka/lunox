/* Run loader_matrix.lua unchanged against the official archive and Lunox. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static int c_loader(lua_State *L) {
    lua_getglobal(L, "matrix_guard");
    lua_pushvalue(L, 1);
    lua_call(L, 1, 1);
    lua_toclose(L, 3);

    lua_getfield(L, 2, "protect");
    int protect = lua_toboolean(L, -1);
    lua_pop(L, 1);
    int nargs = 0;
    if (lua_getfield(L, 2, "next") == LUA_TSTRING) {
        lua_getglobal(L, "require");
        lua_insert(L, -2);
        nargs = 1;
    } else {
        lua_pop(L, 1);
        lua_getglobal(L, "matrix_fail");
    }
    if (protect) {
        assert(lua_pcall(L, nargs, 1, 0) == LUA_ERRRUN);
        lua_getglobal(L, "matrix_caught");
        lua_pushvalue(L, -2);
        lua_call(L, 1, 0);
    } else {
        lua_call(L, nargs, 1);
    }
    return 1;
}

static int resume_loader(lua_State *L) {
    lua_State *T = lua_tothread(L, 1);
    assert(T);
    int n;
    int status = lua_resume(T, L, 0, &n);
    assert(n > 0 && lua_checkstack(T, 1));
    lua_pushinteger(L, status);
    lua_pushinteger(L, n);
    /* Leave a failed thread's original error and debug slots on its stack. */
    lua_pushvalue(T, -1);
    lua_xmove(T, L, 1);
    return 3;
}

static int reset_loader(lua_State *L) {
    lua_State *T = lua_tothread(L, 1);
    assert(T);
    int status = lua_resetthread(T);
    lua_pushinteger(L, status);
    if (status != LUA_OK) lua_xmove(T, L, 1);
    else lua_pushnil(L);
    return 2;
}


typedef struct {
    char binary[512];
    size_t length;
    void *anchor_node, *grown_anchor, *upvalues, *retry_garbage, *cache;
    int live, reads, anchor_attempts, refusals, protos, main_closure, phase;
    int binary_mode, enabled, seed_anchor, vector_attempts;
    size_t vector_bytes;
    int vector_contiguous, vector_phase, vector_child;
    int growth_quota, growth_attempts;
    int child_quota, child_attempts;
    int upvalue_quota, upvalue_attempts;
    int cache_quota, cache_attempts;
    int cache_reference, cache_seen, cache_syntax, cache_contiguous;
    uintptr_t cache_id;
    int retry_gc_type, freed_before_retry;
    size_t capture_garbage;
    size_t source_bytes;
    int source_attempts;
} ParserQuota;

static void *parser_alloc(void *ud, void *ptr, size_t old, size_t size) {
    ParserQuota *probe = ud;
    if (!size) {
        if (ptr) --probe->live;
        if (ptr == probe->anchor_node) probe->anchor_node = NULL;
        if (ptr == probe->grown_anchor) probe->grown_anchor = NULL;
        if (ptr == probe->upvalues) probe->upvalues = NULL;
        if (ptr == probe->retry_garbage) probe->retry_garbage = NULL;
        if (ptr == probe->cache) probe->cache = NULL;
        free(ptr);
        return NULL;
    }
    int fresh = ptr == NULL;
    int anchor_node = 0, grown_anchor = 0, cache = 0;
    int upvalues = probe->enabled && probe->upvalue_quota &&
        (fresh ? probe->phase == 3 && old == 0 && size == 64 && !probe->upvalues
               : ptr == probe->upvalues);
    if (upvalues && !fresh) {
        assert(old == 64 && size == 16 && probe->reads == 3);
        ++probe->upvalue_attempts;
        if (probe->retry_gc_type && probe->upvalue_attempts == 1)
            assert(probe->retry_garbage);
        if (probe->retry_gc_type && probe->upvalue_attempts == 2)
            probe->freed_before_retry = probe->retry_garbage == NULL;
        if (probe->upvalue_attempts <= probe->refusals) return NULL;
    }
    if (probe->enabled && fresh) {
        if (old == LUA_TFUNCTION && !probe->main_closure) {
            probe->main_closure = 1;
            probe->phase = 1;
        } else if (probe->phase == 1 && old == 0 && size == 24) {
            ++probe->anchor_attempts;
            if (!probe->vector_bytes && !probe->growth_quota && !probe->child_quota &&
                !probe->upvalue_quota && !probe->cache_quota && !probe->source_bytes &&
                probe->anchor_attempts <= probe->refusals) return NULL;
            anchor_node = 1;
            probe->phase = 2;
        } else if (old == LUA_NUMTYPES + 1) {
            if (probe->child_quota && probe->protos == 2) {
                if (++probe->child_attempts <= probe->refusals) return NULL;
            } else {
                assert(probe->phase == 2 ||
                       ((probe->child_quota || probe->vector_child) && probe->phase == 3));
            }
            ++probe->protos;
            probe->phase = 3;
        } else if (probe->cache_quota && probe->phase == 3 && old == LUA_TTABLE && size == 48) {
            assert(probe->reads == !probe->cache_contiguous && probe->anchor_node);
            ++probe->cache_attempts;
            if (probe->cache_attempts == 1 && !probe->cache_contiguous) assert(probe->retry_garbage);
            if (probe->cache_attempts == 2 && !probe->cache_contiguous) {
                probe->freed_before_retry = probe->retry_garbage == NULL;
            }
            if (!probe->growth_quota && probe->cache_attempts <= probe->refusals) return NULL;
            cache = 1;
            probe->phase = 4;
        } else if (probe->source_bytes && probe->phase == 3 && old == LUA_TSTRING &&
                   size == probe->source_bytes) {
            assert(probe->reads == 1);
            if (++probe->source_attempts <= probe->refusals) return NULL;
            probe->phase = 4;
        } else if (probe->growth_quota && probe->phase == (probe->cache_quota ? 4 : 3) &&
                   old == 0 && size == 48) {
            assert(probe->reads == !probe->cache_contiguous && probe->anchor_node);
            ++probe->growth_attempts;
            if (probe->cache_quota && !probe->cache_contiguous) {
                if (probe->growth_attempts == 1) assert(probe->retry_garbage);
                if (probe->growth_attempts == 2) probe->freed_before_retry = !probe->retry_garbage;
            }
            if (probe->growth_attempts <= probe->refusals) return NULL;
            grown_anchor = 1;
            probe->phase = 5;
        } else if (probe->vector_bytes && !probe->vector_child && probe->phase == 3 &&
                   old == 0 && size == 32) {
            probe->phase = 4;
        } else if (probe->vector_bytes && probe->phase == 4 && old == 0 && size == 16 &&
                   probe->vector_bytes != 16) {
            probe->phase = 5;
        } else if (probe->vector_bytes == 64 && probe->phase == 5 && old == 0 && size == 4) {
            probe->phase = 6;
        } else if (probe->vector_bytes == size && old == 0 &&
                   probe->phase == probe->vector_phase &&
                   (!probe->vector_child || probe->protos == 2)) {
            assert(probe->reads == !probe->vector_contiguous);
            if (!probe->vector_contiguous && probe->vector_attempts == 1)
                probe->freed_before_retry = !probe->retry_garbage;
            if (++probe->vector_attempts <= probe->refusals) return NULL;
            probe->phase = 7;
        }
    }
    void *next = realloc(ptr, size);
    if (next && fresh) ++probe->live;
    if (next && fresh && probe->capture_garbage && probe->capture_garbage == old) {
        assert(!probe->retry_garbage);
        probe->retry_garbage = next;
    }
    if (anchor_node) probe->anchor_node = next;
    if (grown_anchor) probe->grown_anchor = next;
    if (upvalues) probe->upvalues = next;
    if (cache) {
        probe->cache = next;
        probe->cache_id = (uintptr_t)next;
    }
    return next;
}

static int save_binary(lua_State *L, const void *bytes, size_t len, void *ud) {
    (void)L;
    ParserQuota *probe = ud;
    assert(len <= sizeof(probe->binary) - probe->length);
    if (len) memcpy(probe->binary + probe->length, bytes, len);
    probe->length += len;
    return 0;
}

static void drop_parser_garbage(lua_State *L, ParserQuota *probe, int type);

static const char *read_parser_quota(lua_State *L, void *ud, size_t *len) {
    ParserQuota *probe = ud;
    if (++probe->reads == 1) {
        if (probe->vector_bytes) drop_parser_garbage(L, probe, LUA_TUSERDATA);
        if (probe->seed_anchor) {
            lua_pushliteral(L, "reader key");
            lua_pushboolean(L, 1);
            lua_rawset(L, -3);
        }
        if (probe->binary_mode) {
            *len = 41;  /* Lua 5.5.1 header and main closure upvalue count. */
            assert(probe->length > *len);
            return probe->binary;
        }
        if (probe->child_quota) {
            static const char chunk[] = "local function first() return 42 end local function second( ";
            *len = sizeof(chunk) - 1;
            return chunk;
        }
        if (probe->vector_child) {
            static const char chunk[] = "return function(...) ";
            *len = sizeof(chunk) - 1;
            return chunk;
        }
        *len = sizeof("return ") - 1;
        return "return ";
    }
    if (probe->reads == 2) {
        if (probe->source_bytes) {
            // The outer source survives a nested load and collection before EOF.
            probe->enabled = 0;
            assert(luaL_loadbufferx(L, "return", 6, "=nested reader", "t") == LUA_OK);
            lua_pop(L, 1);
            lua_gc(L, LUA_GCCOLLECT);
            probe->enabled = 1;
        }
        if (probe->growth_quota) assert(!probe->anchor_node && probe->grown_anchor);
        if (probe->binary_mode) {
            *len = probe->length - 41;
            return probe->binary + 41;
        }
        if (probe->child_quota) {
            static const char chunk[] = ") return first() end return second()";
            *len = sizeof(chunk) - 1;
            return chunk;
        }
        if (probe->vector_child) {
            static const char chunk[] = " return 42 end";
            *len = sizeof(chunk) - 1;
            return chunk;
        }
        *len = 2;
        return "42";
    }
    return NULL;
}

static void drop_parser_garbage(lua_State *L, ParserQuota *probe, int type) {
    probe->capture_garbage = (size_t)type;
    if (type == LUA_TTABLE) lua_newtable(L);
    else lua_newuserdatauv(L, 57, 0);
    probe->capture_garbage = 0;
    assert(probe->retry_garbage);
    lua_pop(L, 1);
}

static int guest_parser_quota_reader(lua_State *L) {
    ParserQuota *probe = lua_touserdata(L, lua_upvalueindex(1));
    size_t len = 0;
    const char *chunk = read_parser_quota(L, probe, &len);
    if (probe->cache_quota) {
        if (probe->reads == 1) {
            drop_parser_garbage(L, probe, LUA_TUSERDATA);
        } else {
            assert(probe->cache);
            lua_gc(L, LUA_GCCOLLECT);
            assert(probe->cache);
        }
    }
    if (!chunk) {
        if (probe->retry_gc_type) drop_parser_garbage(L, probe, probe->retry_gc_type);
        return 0;
    }
    lua_pushlstring(L, chunk, len);
    return 1;
}

static int cache_in_anchor(lua_State *L, uintptr_t id) {
    int seen = 0;
    lua_pushnil(L);
    while (lua_next(L, -2)) {
        if (id && (uintptr_t)lua_topointer(L, -2) == id) {
            assert(lua_rawequal(L, -1, -2));
            seen = 1;
        }
        lua_pop(L, 1);
    }
    return seen;
}

static const char *read_cache_quota(lua_State *L, void *ud, size_t *len) {
    ParserQuota *probe = ud;
    const char *chunk = read_parser_quota(L, ud, len);
    assert(lua_istable(L, -1));
    if (probe->reads == 1) {
        lua_pushvalue(L, -1);
        probe->cache_reference = luaL_ref(L, LUA_REGISTRYINDEX);
        drop_parser_garbage(L, probe, LUA_TUSERDATA);
    } else if (probe->reads == 2) {
        probe->enabled = 0;
        assert(luaL_loadbufferx(L, "return", 6, "=nested cache reader", "t") == LUA_OK);
        lua_pop(L, 1);
        probe->enabled = 1;
        lua_gc(L, LUA_GCCOLLECT);
        assert(probe->cache && cache_in_anchor(L, probe->cache_id));
        probe->cache_seen = 1;
        if (probe->cache_syntax) {
            *len = 1;
            return ")";
        }
    }
    return chunk;
}

static void check_cache_attempts(const ParserQuota *probe) {
    int attempts = probe->refusals ? 2 : 1;
    assert(probe->cache_attempts == (probe->growth_quota ? 1 : attempts));
    assert(probe->growth_attempts == (probe->growth_quota ? attempts : 0));
    assert(probe->freed_before_retry == (probe->refusals != 0 && !probe->cache_contiguous));
}

static void c_parser_cache_quota(int growth) {
    for (int syntax = 0; syntax <= 1; ++syntax) {
        for (int refusals = 0; refusals <= 2; ++refusals) {
            ParserQuota probe = {
                .cache_quota = 1, .cache_syntax = syntax, .growth_quota = growth, .refusals = refusals
            };
            lua_State *L = lua_newstate(parser_alloc, &probe, 42);
            assert(L);
            lua_gc(L, LUA_GCSTOP);
            probe.enabled = 1;
            int status = lua_load(L, read_cache_quota, &probe, "=cache", "t");
            probe.enabled = 0;
            check_cache_attempts(&probe);
            if (refusals == 2) {
                assert(status == LUA_ERRMEM && probe.reads == 1 && !probe.cache_seen);
                assert(!strcmp(lua_tostring(L, -1), "not enough memory"));
            } else {
                assert(status == (syntax ? LUA_ERRSYNTAX : LUA_OK));
                assert(probe.reads == 3 && probe.cache_seen);
                if (!syntax) {
                    assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, -1) == 42);
                }
            }
            int retained = syntax && refusals != 2;
            lua_gc(L, LUA_GCCOLLECT);
            assert((probe.cache != NULL) == retained && !probe.retry_garbage);
            assert(lua_rawgeti(L, LUA_REGISTRYINDEX, probe.cache_reference) == LUA_TTABLE);
            assert(cache_in_anchor(L, probe.cache_id) == retained);
            lua_pop(L, 1);
            luaL_unref(L, LUA_REGISTRYINDEX, probe.cache_reference);
            lua_gc(L, LUA_GCCOLLECT);
            assert(!probe.cache);
            lua_close(L);
            assert(!probe.live);
        }
    }
    for (int refusals = 0; refusals <= 2; ++refusals) {
        ParserQuota probe = {
            .cache_quota = 1, .cache_contiguous = 1, .growth_quota = growth, .refusals = refusals
        };
        lua_State *L = lua_newstate(parser_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        probe.enabled = 1;
        int status = luaL_loadbufferx(L, "return 42", 9, "=cache contiguous", "t");
        probe.enabled = 0;
        check_cache_attempts(&probe);
        assert(status == (refusals == 2 ? LUA_ERRMEM : LUA_OK));
        if (status == LUA_OK) {
            assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, -1) == 42);
        }
        lua_gc(L, LUA_GCCOLLECT);
        assert(!probe.cache);
        lua_close(L);
        assert(!probe.live);
    }
}

typedef struct {
    uintptr_t cache[5];  /* Scanner table, then main and three child caches. */
    unsigned allocated, live, growth;
    int enabled, tracked, reads, saved_anchor, syntax, refusals, attempts;
} ChildCaches;

static void *child_cache_alloc(void *ud, void *ptr, size_t old, size_t size) {
    ChildCaches *probe = ud;
    if (!size) {
        if (ptr) {
            --probe->live;
            for (int i = 0; i < probe->tracked; ++i) {
                if (probe->cache[i] == (uintptr_t)ptr) probe->allocated &= ~(1u << i);
            }
        }
        free(ptr);
        return NULL;
    }
    int fresh = ptr == NULL;
    int cache = probe->enabled && fresh && old == LUA_TTABLE && size == 48;
    if (cache && probe->tracked == 4 && ++probe->attempts <= probe->refusals) return NULL;
    if (probe->enabled && fresh && old == 0) {
        if (size == 96) probe->growth |= 1;
        if (size == 200) probe->growth |= 2;
    }
    void *result = realloc(ptr, size);
    if (result && fresh) ++probe->live;
    if (result && cache) {
        assert(probe->tracked < 5);
        probe->cache[probe->tracked] = (uintptr_t)result;
        probe->allocated |= 1u << probe->tracked++;
    }
    return result;
}

static unsigned child_caches_in_anchor(lua_State *L, const ChildCaches *probe) {
    unsigned result = 0;
    for (int i = 1; i < probe->tracked; ++i) {
        unsigned bit = 1u << i;
        if ((probe->allocated & bit) && cache_in_anchor(L, probe->cache[i])) result |= bit;
    }
    return result;
}

static const char *read_child_caches(lua_State *L, void *ud, size_t *size) {
    ChildCaches *probe = ud;
    static const char *const pieces[] = {
        "return function() return function() return function( ",
        ") return 42 end, ", "2 end, ", "3 end, ", "4", NULL,
    };
    static const unsigned masks[] = {0, 0x1e, 0x0e, 0x06, 0x02, 0x02};
    int read = probe->reads++;
    assert(read < (int)(sizeof(pieces) / sizeof(*pieces)));
    if (read == 0) {
        lua_pushvalue(L, -1);
        probe->saved_anchor = luaL_ref(L, LUA_REGISTRYINDEX);
    } else {
        lua_gc(L, LUA_GCCOLLECT);
        assert(child_caches_in_anchor(L, probe) == masks[read]);
    }
    const char *piece = probe->syntax && read == 2 ? ") " : pieces[read];
    *size = piece ? strlen(piece) : 0;
    return piece;
}

static void c_parser_child_caches(void) {
    for (int mode = 0; mode < 4; ++mode) {
        ChildCaches probe = {.syntax = mode == 1, .refusals = mode >= 2 ? mode - 1 : 0};
        lua_State *L = lua_newstate(child_cache_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        lua_pushinteger(L, 528);
        probe.enabled = 1;
        int status = lua_load(L, read_child_caches, &probe, "=child caches", "t");
        probe.enabled = 0;
        assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 528);
        assert(probe.attempts == (probe.refusals ? 2 : 1));
        if (probe.refusals == 2) {
            assert(status == LUA_ERRMEM && probe.reads == 1 && probe.growth == 1);
            assert(!strcmp(lua_tostring(L, -1), "not enough memory"));
        } else {
            assert(status == (probe.syntax ? LUA_ERRSYNTAX : LUA_OK));
            assert(probe.reads == (probe.syntax ? 3 : 6) && probe.growth == 3);
        }
        lua_gc(L, LUA_GCCOLLECT);
        assert(lua_rawgeti(L, LUA_REGISTRYINDEX, probe.saved_anchor) == LUA_TTABLE);
        assert(child_caches_in_anchor(L, &probe) == (probe.syntax || probe.refusals == 2 ? 0x0e : 0));
        lua_pop(L, 1);
        luaL_unref(L, LUA_REGISTRYINDEX, probe.saved_anchor);
        lua_gc(L, LUA_GCCOLLECT);
        assert(!probe.allocated);
        lua_close(L);
        assert(!probe.live);
    }
}

typedef struct {
    char source[192];
    void *lexer, *garbage;
    size_t length, prefix, second_piece_end, capacity, released;
    int reads, live, growths, attempts, refusals, enabled, capture_garbage;
    int freed_before_retry;
} LexerQuota;

static void *lexer_alloc(void *ud, void *ptr, size_t old, size_t size) {
    LexerQuota *probe = ud;
    int fresh = ptr == NULL;
    if (!size) {
        if (ptr) --probe->live;
        if (ptr && ptr == probe->garbage) probe->garbage = NULL;
        if (ptr && ptr == probe->lexer) {
            assert(old == probe->capacity);
            probe->released = old;
            probe->lexer = NULL;
        }
        free(ptr);
        return NULL;
    }
    if (probe->enabled && !fresh && !probe->lexer && old == 32 && size == 48) {
        probe->lexer = ptr;
        probe->capacity = old;
    }
    int growth = !fresh && ptr == probe->lexer;
    if (growth) {
        assert(old == probe->capacity && size == old + old / 2);
        if (old == 48) {
            ++probe->attempts;
            if (probe->attempts == 2) probe->freed_before_retry = !probe->garbage;
            if (probe->attempts <= probe->refusals) return NULL;
        }
    }
    void *next = realloc(ptr, size);
    if (next && fresh) ++probe->live;
    if (next && fresh && probe->capture_garbage && old == LUA_TUSERDATA) probe->garbage = next;
    if (next && growth) {
        probe->lexer = next;
        probe->capacity = size;
        ++probe->growths;
    }
    return next;
}

static const char *read_lexer_quota(lua_State *L, void *ud, size_t *size) {
    LexerQuota *probe = ud;
    size_t first = probe->prefix + 32, second = probe->prefix + probe->second_piece_end;
    switch (++probe->reads) {
    case 1:
        *size = first;
        return probe->source;
    case 2:
        assert(!probe->growths);
        probe->capture_garbage = 1;
        lua_newuserdatauv(L, 57, 0);
        probe->capture_garbage = 0;
        assert(probe->garbage);
        lua_pop(L, 1);
        *size = second - first;
        return probe->source + first;
    case 3:
        assert(probe->growths == 2);
        *size = probe->length - second;
        return probe->source + second;
    default:
        assert(probe->reads == 4 && probe->growths == 3);
        *size = 0;
        return NULL;
    }
}

static int guest_lexer_quota_reader(lua_State *L) {
    LexerQuota *probe = lua_touserdata(L, lua_upvalueindex(1));
    size_t size = 0;
    const char *piece = read_lexer_quota(L, probe, &size);
    if (!piece) return 0;
    lua_pushlstring(L, piece, size);
    return 1;
}

typedef enum {
    LEXER_IDENTIFIER, LEXER_NUMERAL, LEXER_LONG_STRING, LEXER_LONG_COMMENT, LEXER_QUOTED_STRING,
    LEXER_QUOTED_ESCAPES
} LexerToken;

static void parser_lexer_quota(LexerToken token) {
    static const struct {
        size_t prefix;
        char fill;
        const char *format;
    } cases[] = {
        [LEXER_IDENTIFIER] = {6, 'a', "local %s=42;return %s"},
        [LEXER_NUMERAL] = {7, '0', "return %s"},
        [LEXER_LONG_STRING] = {8, 'a', "return #[[%s]]-37"},
        [LEXER_QUOTED_STRING] = {8, 'a', "return #\"%s\"-38"},
        [LEXER_QUOTED_ESCAPES] = {8, 'a', "return #'%s'-29"},
        [LEXER_LONG_COMMENT] = {2, '=', "--[%s[body\r\n]%s] return 42"},
    };
    char spelling[81];
    memset(spelling, cases[token].fill, sizeof(spelling) - 1);
    if (token == LEXER_NUMERAL) memcpy(spelling + sizeof(spelling) - 3, "42", 2);
    if (token == LEXER_LONG_STRING) {
        memcpy(spelling + 20, "\r\n", 2);
        memcpy(spelling + 60, "]=", 2);
    }
    if (token == LEXER_QUOTED_ESCAPES) {
        // The first hex digit grows the 48-byte buffer while it is saved
        // alongside the backslash and 'x'. The closing quote then needs 73 bytes.
        memcpy(spelling + 45, "\\x41", 4);
        memcpy(spelling + 66, "\\u{041}", 7);
    }
    spelling[sizeof(spelling) - 1] = '\0';
    for (int guest = 0; guest <= 1; ++guest) {
        for (int stream = 0; stream <= 1; ++stream) {
            for (int refusals = 0; refusals <= 2; ++refusals) {
                LexerQuota probe = {
                    .prefix = cases[token].prefix,
                    .second_piece_end = token == LEXER_QUOTED_ESCAPES ? 49 : 72,
                    .refusals = refusals,
                };
                int length = snprintf(probe.source, sizeof(probe.source), cases[token].format,
                                      spelling, spelling);
                assert(length > 0 && (size_t)length < sizeof(probe.source));
                probe.length = (size_t)length;
                lua_State *L = lua_newstate(lexer_alloc, &probe, 42);
                assert(L);
                lua_gc(L, LUA_GCSTOP);
                lua_pushinteger(L, 17);
                int status;
                if (guest) {
                    luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
                    lua_pop(L, 1);
                    assert(luaL_loadstring(L, "return load(..., '=lexer quota', 't')") == LUA_OK);
                    if (stream) {
                        lua_pushlightuserdata(L, &probe);
                        lua_pushcclosure(L, guest_lexer_quota_reader, 1);
                    } else lua_pushlstring(L, probe.source, probe.length);
                    probe.enabled = 1;
                    assert(lua_pcall(L, 1, 2, 0) == LUA_OK);
                    status = lua_isnil(L, 2) ? LUA_ERRMEM : LUA_OK;
                    if (status == LUA_ERRMEM) lua_remove(L, 2);
                    else lua_pop(L, 1);
                } else {
                    probe.enabled = 1;
                    status = stream ? lua_load(L, read_lexer_quota, &probe, "=lexer quota", "t")
                                    : luaL_loadbufferx(L, probe.source, probe.length, "=lexer quota", "t");
                }
                probe.enabled = 0;
                assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 17);
                assert(probe.attempts == (refusals ? 2 : 1));
                assert(!refusals || !stream || probe.freed_before_retry);
                assert(probe.reads == (stream ? (refusals == 2 ? 2 : 4) : 0));
                assert(!probe.lexer && probe.released == (refusals == 2 ? 48 : 108));
                assert(probe.growths == (refusals == 2 ? 1 : 3));
                if (refusals == 2) {
                    assert(status == LUA_ERRMEM && !strcmp(lua_tostring(L, 2), "not enough memory"));
                } else {
                    assert(status == LUA_OK);
                    assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 2) == 42);
                }
                lua_close(L);
                assert(!probe.live && !probe.garbage);
            }
        }
    }
}

static void guest_parser_cache_quota(int growth) {
    for (int refusals = 0; refusals <= 2; ++refusals) {
        ParserQuota probe = {.cache_quota = 1, .growth_quota = growth, .refusals = refusals};
        lua_State *L = lua_newstate(parser_alloc, &probe, 42);
        assert(L);
        luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
        lua_pop(L, 1);
        lua_gc(L, LUA_GCSTOP);
        assert(luaL_loadstring(L, "local read=...; return load(read, '=cache', 't')") == LUA_OK);
        lua_pushlightuserdata(L, &probe);
        lua_pushcclosure(L, guest_parser_quota_reader, 1);
        probe.enabled = 1;
        assert(lua_pcall(L, 1, 2, 0) == LUA_OK);
        probe.enabled = 0;
        check_cache_attempts(&probe);
        if (refusals == 2) {
            assert(probe.reads == 1 && lua_isnil(L, 1));
            assert((probe.cache != NULL) == growth);
            assert(!strcmp(lua_tostring(L, 2), "not enough memory"));
        } else {
            assert(probe.reads == 3 && probe.cache && lua_isnil(L, 2));
            lua_pop(L, 1);
            assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 1) == 42);
        }
        lua_gc(L, LUA_GCCOLLECT);
        assert(!probe.cache && !probe.retry_garbage);
        lua_close(L);
        assert(!probe.live);
    }
}

static void guest_parser_quota(int retry_gc_type) {
    for (int mode = retry_gc_type ? 4 : 0; mode < 5; ++mode) {
        int binary = mode == 1, growth = mode == 2, child = mode == 3, upvalues = mode == 4;
        for (int refusals = 0; refusals <= 2; ++refusals) {
            ParserQuota probe = {
                .binary_mode = binary, .refusals = refusals, .growth_quota = growth,
                .child_quota = child, .upvalue_quota = upvalues,
                .retry_gc_type = retry_gc_type
            };
            lua_State *L = lua_newstate(parser_alloc, &probe, 42);
            assert(L);
            luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
            lua_pop(L, 1);
            lua_gc(L, LUA_GCSTOP);
            if (binary) {
                assert(luaL_loadstring(L, "return 42") == LUA_OK);
                assert(lua_dump(L, save_binary, &probe, 1) == LUA_OK);
                lua_pop(L, 1);
            }
            assert(luaL_loadstring(L, "local read,mode=...; return load(read, '=quota', mode)") == LUA_OK);
            lua_pushlightuserdata(L, &probe);
            lua_pushcclosure(L, guest_parser_quota_reader, 1);
            lua_pushstring(L, binary ? "b" : "t");
            probe.enabled = 1;
            assert(lua_pcall(L, 2, 2, 0) == LUA_OK);
            probe.enabled = 0;
            if (retry_gc_type && refusals) {
                assert(probe.freed_before_retry);
                printf("descriptor refusals %d, %s freed before retry %d\n",
                       refusals, lua_typename(L, retry_gc_type), probe.freed_before_retry);
            }
            if (refusals == 2) {
                assert(lua_isnil(L, 1) && probe.protos == growth + 2 * child + upvalues);
                assert(probe.reads == (upvalues ? 3 : 1));
                assert(!strcmp(lua_tostring(L, 2), "not enough memory"));
            } else {
                assert(lua_isfunction(L, 1) && lua_isnil(L, 2) && probe.protos == 1 + 2 * child);
                assert(probe.reads == (binary ? 2 : 3));
                lua_gc(L, LUA_GCCOLLECT);
                assert(!probe.anchor_node && !probe.grown_anchor);
                lua_pop(L, 1);
                assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 1) == 42);
            }
            assert(probe.anchor_attempts == (refusals && !growth && !child && !upvalues ? 2 : 1));
            assert(probe.growth_attempts == (growth ? (refusals ? 2 : 1) : 0));
            assert(probe.child_attempts == (child ? (refusals ? 2 : 1) : 0));
            assert(probe.upvalue_attempts == (upvalues ? (refusals ? 2 : 1) : 0));
            lua_close(L);
            assert(probe.live == 0 && !probe.upvalues);
        }
    }
}

static void parser_anchor_quota(void) {
    for (int binary = 0; binary <= 1; ++binary) {
        for (int refusals = 0; refusals <= 2; ++refusals) {
            ParserQuota probe = {.binary_mode = binary, .refusals = refusals};
            lua_State *L = lua_newstate(parser_alloc, &probe, 42);
            assert(L);
            lua_gc(L, LUA_GCSTOP);
            if (binary) {
                assert(luaL_loadstring(L, "return 42") == LUA_OK);
                assert(lua_dump(L, save_binary, &probe, 1) == LUA_OK);
                lua_pop(L, 1);
            }
            lua_pushinteger(L, 19);
            probe.enabled = 1;
            int status = lua_load(L, read_parser_quota, &probe, "=quota", binary ? "b" : "t");
            probe.enabled = 0;
            assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
            if (refusals == 2) {
                assert(status == LUA_ERRMEM && probe.protos == 0 && probe.reads == 1);
                assert(!strcmp(lua_tostring(L, 2), "not enough memory"));
            } else {
                assert(status == LUA_OK && probe.protos == 1);
                assert(probe.reads == (binary ? 2 : 3));
                lua_gc(L, LUA_GCCOLLECT);
                assert(!probe.anchor_node);
                assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 2) == 42);
            }
            assert(probe.anchor_attempts == (refusals ? 2 : 1));
            lua_close(L);
            assert(probe.live == 0);
        }
    }

    ParserQuota probe = {.seed_anchor = 1};
    lua_State *L = lua_newstate(parser_alloc, &probe, 42);
    assert(L);
    assert(lua_load(L, read_parser_quota, &probe, "=quota", "t") == LUA_OK);
    assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 1) == 42);
    lua_close(L);
    assert(probe.live == 0);
}

static void parser_source_quota(void) {
    static const char *names[] = {
        "=reader source",
        "=a longer source name for an incremental Lua reader",
    };
    for (size_t i = 0; i < sizeof(names) / sizeof(*names); ++i) {
        const char *name = names[i];
        for (int refusals = 0; refusals <= 2; ++refusals) {
            size_t bytes = strlen(name) + 1 + (strlen(name) <= 40 ? 24 : 32);
            ParserQuota probe = {.source_bytes = bytes, .refusals = refusals};
            lua_State *L = lua_newstate(parser_alloc, &probe, 42);
            assert(L);
            lua_gc(L, LUA_GCSTOP);
            lua_pushinteger(L, 19);
            probe.enabled = 1;
            int status = lua_load(L, read_parser_quota, &probe, name, "t");
            probe.enabled = 0;
            assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
            assert(probe.source_attempts == (refusals ? 2 : 1));
            if (refusals == 2) {
                assert(status == LUA_ERRMEM && probe.reads == 1);
                assert(!strcmp(lua_tostring(L, 2), "not enough memory"));
            } else {
                assert(status == LUA_OK && probe.reads == 3);
                lua_gc(L, LUA_GCCOLLECT);
                lua_pushvalue(L, -1);
                lua_Debug ar;
                assert(lua_getinfo(L, ">S", &ar) && !strcmp(ar.source, name));
                assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 2) == 42);
            }
            lua_close(L);
            assert(probe.live == 0);
        }
    }
}

static void parser_initial_vector_quota(int guest, int contiguous, size_t bytes, int child) {
    const char *source = child ? "return function(...) return 42 end" : "return 42";
    for (int refusals = 0; refusals <= 2; ++refusals) {
        // VARARGPREP allocates code and line info. The main function
        // then allocates the _ENV descriptor vector.
        ParserQuota probe = {
            .refusals = refusals, .vector_bytes = bytes, .vector_contiguous = contiguous,
            .vector_phase = child ? 3 : bytes == 16 ? 4 : bytes == 4 ? 5 : 6,
            .vector_child = child,
        };
        lua_State *L = lua_newstate(parser_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        lua_pushinteger(L, 19);
        int status;
        if (guest) {
            luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
            lua_pop(L, 1);
            assert(luaL_loadstring(L, "return load(..., '=quota', 't')") == LUA_OK);
            if (contiguous) lua_pushstring(L, source);
            else {
                lua_pushlightuserdata(L, &probe);
                lua_pushcclosure(L, guest_parser_quota_reader, 1);
            }
            probe.enabled = 1;
            assert(lua_pcall(L, 1, 2, 0) == LUA_OK);
            status = lua_isnil(L, 2) ? LUA_ERRMEM : LUA_OK;
            if (status == LUA_ERRMEM) lua_remove(L, 2);
            else lua_pop(L, 1);
        } else {
            probe.enabled = 1;
            status = contiguous ? luaL_loadbufferx(L, source, strlen(source), "=quota", "t")
                                : lua_load(L, read_parser_quota, &probe, "=quota", "t");
        }
        probe.enabled = 0;
        assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
        assert(probe.vector_attempts == (refusals ? 2 : 1));
        assert(contiguous || !refusals || probe.freed_before_retry);
        assert(probe.reads == (contiguous ? 0 : (refusals == 2 ? 1 : 3)));
        if (refusals == 2) {
            assert(status == LUA_ERRMEM);
            assert(!strcmp(lua_tostring(L, 2), "not enough memory"));
        } else {
            assert(status == LUA_OK);
            if (child) assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_isfunction(L, 2));
            assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 2) == 42);
        }
        lua_close(L);
        assert(probe.live == 0);
    }
}

typedef struct {
    ParserQuota quota;
    size_t old, size;
    int attempts, refusals, fresh, contiguous;
    void *cell;
} ParserFinishQuota;

static void *parser_finish_alloc(void *ud, void *ptr, size_t old, size_t size) {
    ParserFinishQuota *probe = ud;
    if (!size && ptr == probe->cell) probe->cell = NULL;
    int target = probe->quota.enabled && (ptr == NULL) == probe->fresh &&
                 old == probe->old && size == probe->size;
    if (target) {
        assert(probe->quota.reads == (probe->contiguous ? 0 : 2));
        if (++probe->attempts == 1) assert(probe->quota.retry_garbage);
        else assert(!probe->quota.retry_garbage);
        if (probe->attempts <= probe->refusals) return NULL;
    }
    void *result = parser_alloc(&probe->quota, ptr, old, size);
    if (target && probe->fresh) probe->cell = result;
    return result;
}

static const char *read_parser_finish(lua_State *L, void *ud, size_t *len) {
    ParserFinishQuota *probe = ud;
    if (++probe->quota.reads == 1) {
        *len = 2;
        return "--";
    }
    assert(probe->quota.reads == 2);
    drop_parser_garbage(L, &probe->quota, LUA_TUSERDATA);
    *len = 0;
    return NULL;
}

static int guest_parser_finish_reader(lua_State *L) {
    ParserFinishQuota *probe = lua_touserdata(L, lua_upvalueindex(1));
    size_t len;
    const char *piece = read_parser_finish(L, probe, &len);
    if (!piece) return 0;
    lua_pushlstring(L, piece, len);
    return 1;
}

static void parser_finish_quota(int guest, int contiguous) {
    static const size_t requests[][2] = {
        {16, 8}, {4, 2}, {64, 16}, {LUA_NUMTYPES, 40}
    };
    for (size_t i = 0; i < sizeof(requests)/sizeof(requests[0]); ++i) {
        for (int refusals = 0; refusals <= 2; ++refusals) {
            ParserFinishQuota probe = {
                .old = requests[i][0], .size = requests[i][1], .refusals = refusals,
                .fresh = requests[i][0] == LUA_NUMTYPES, .contiguous = contiguous
            };
            lua_State *L = lua_newstate(parser_finish_alloc, &probe, 42);
            assert(L);
            lua_gc(L, LUA_GCSTOP);
            lua_pushinteger(L, 19);
            int status;
            if (guest) {
                luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
                lua_pop(L, 1);
                assert(luaL_loadstring(L, "return load(..., '=finish quota', 't')") == LUA_OK);
                if (contiguous) {
                    lua_pushliteral(L, "--");
                    drop_parser_garbage(L, &probe.quota, LUA_TUSERDATA);
                } else {
                    lua_pushlightuserdata(L, &probe);
                    lua_pushcclosure(L, guest_parser_finish_reader, 1);
                }
                probe.quota.enabled = 1;
                assert(lua_pcall(L, 1, 2, 0) == LUA_OK);
                status = lua_isnil(L, 2) ? LUA_ERRMEM : LUA_OK;
                if (status == LUA_ERRMEM) lua_remove(L, 2);
                else lua_pop(L, 1);
            } else {
                probe.quota.enabled = 1;
                status = lua_load(L, read_parser_finish, &probe, "=finish quota", "t");
            }
            probe.quota.enabled = 0;
            assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
            assert(probe.attempts == (refusals ? 2 : 1));
            if (refusals == 2) {
                assert(status == LUA_ERRMEM && !strcmp(lua_tostring(L, 2), "not enough memory"));
            } else {
                assert(status == LUA_OK);
                if (probe.fresh) {
                    assert(probe.cell);
                    lua_gc(L, LUA_GCCOLLECT);
                    assert(probe.cell);
                }
                assert(lua_pcall(L, 0, 0, 0) == LUA_OK);
            }
            if (probe.fresh) {
                lua_gc(L, LUA_GCCOLLECT);
                assert(!probe.cell);
            }
            lua_close(L);
            assert(!probe.quota.live && !probe.quota.retry_garbage);
            if (guest)
                printf("guest finish %s %zu to %zu, refusals %d, requests %d, status %d\n",
                       contiguous ? "buffer" : "reader", probe.old, probe.size, refusals,
                       probe.attempts, status);
        }
    }
}

static const char child_finish_source[] = "return function(...) end ";
static const char child_growth_source[] = "return function(...) return 1,2 end ";
static const char main_growth_source[] = "return 1,2 ";

typedef struct {
    size_t old, size, final_size;
} CodeResize;

static const CodeResize code_growth_resizes[] = {
    {16, 32, 20}, {4, 8, 5}, {32, 20, 20}, {8, 5, 5}
};

typedef struct {
    ParserQuota quota;
    void *vector;
    CodeResize resize;
    size_t live_bytes;
    const char *source;
    char trace[6];
    size_t trace_len;
    int attempts, refusals, contiguous, enabled, main_prototype, growth;
} CodeFinishQuota;

static void *code_finish_alloc(void *ud, void *ptr, size_t old, size_t size) {
    CodeFinishQuota *probe = ud;
    int tracked = ptr && ptr == probe->vector;
    if (tracked && !size) {
        assert(old == probe->live_bytes);
        probe->vector = NULL;
    }
    if (probe->enabled && ptr && probe->growth) {
        for (size_t i = 0; i < sizeof(code_growth_resizes) / sizeof(*code_growth_resizes); ++i) {
            const CodeResize *step = &code_growth_resizes[i];
            if (old == step->old && size == step->size) {
                assert(probe->trace_len < sizeof(probe->trace) - 1);
                probe->trace[probe->trace_len++] = '1' + (char)i;
            }
        }
    }
    int target = probe->enabled && ptr && old == probe->resize.old && size == probe->resize.size;
    if (target) {
        assert(probe->quota.reads == (probe->contiguous ? 0 : 2));
        if (++probe->attempts == 1) {
            assert(probe->quota.retry_garbage);
            probe->vector = ptr;
            probe->live_bytes = old;
        } else {
            assert(probe->attempts == 2 && probe->vector == ptr && !probe->quota.retry_garbage);
        }
        if (probe->attempts <= probe->refusals) return NULL;
    }
    void *result = parser_alloc(&probe->quota, ptr, old, size);
    if ((target || tracked) && size && result) {
        probe->vector = result;
        probe->live_bytes = size;
    }
    return result;
}

static const char *read_code_finish(lua_State *L, void *ud, size_t *len) {
    CodeFinishQuota *probe = ud;
    switch (++probe->quota.reads) {
        case 1:
            *len = strlen(probe->source);
            return probe->source;
        case 2:
            assert(!probe->attempts);
            drop_parser_garbage(L, &probe->quota, LUA_TUSERDATA);
            if (probe->main_prototype) {
                *len = 0;
                return NULL;
            }
            *len = 2;
            return "; ";
        default:
            assert(!probe->main_prototype && probe->quota.reads == 3);
            assert(probe->vector && probe->live_bytes == probe->resize.final_size);
            *len = 0;
            return NULL;
    }
}

static int guest_code_finish_reader(lua_State *L) {
    CodeFinishQuota *probe = lua_touserdata(L, lua_upvalueindex(1));
    size_t len;
    const char *piece = read_code_finish(L, probe, &len);
    if (!piece) return 0;
    lua_pushlstring(L, piece, len);
    return 1;
}

static void parser_code_finish_quota(int guest, int contiguous, const char *source,
                                     CodeResize resize) {
    int main_prototype = source == main_growth_source;
    int growth = main_prototype || source == child_growth_source;
    for (int refusals = 0; refusals <= 2; ++refusals) {
        CodeFinishQuota probe = {
            .source = source, .resize = resize,
            .refusals = refusals, .contiguous = contiguous,
            .main_prototype = main_prototype, .growth = growth
        };
        lua_State *L = lua_newstate(code_finish_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        lua_pushinteger(L, 19);
        if (guest) {
            luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
            lua_pop(L, 1);
            assert(luaL_loadstring(L, "return load(..., '=code finish', 't')") == LUA_OK);
            if (contiguous) lua_pushstring(L, source);
            else {
                lua_pushlightuserdata(L, &probe);
                lua_pushcclosure(L, guest_code_finish_reader, 1);
            }
        }
        if (contiguous) drop_parser_garbage(L, &probe.quota, LUA_TUSERDATA);
        probe.enabled = 1;
        int status;
        if (guest) {
            assert(lua_pcall(L, 1, 2, 0) == LUA_OK);
            status = lua_isnil(L, 2) ? LUA_ERRMEM : LUA_OK;
            if (status == LUA_ERRMEM) lua_remove(L, 2);
            else lua_pop(L, 1);
        } else {
            status = contiguous ? luaL_loadbufferx(L, source,
                strlen(source), "=code finish", "t")
                : lua_load(L, read_code_finish, &probe, "=code finish", "t");
        }
        probe.enabled = 0;
        assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
        assert(probe.attempts == (refusals ? 2 : 1));
        int expected_reads = main_prototype || refusals == 2 ? 2 : 3;
        assert(probe.quota.reads == (contiguous ? 0 : expected_reads));
        if (refusals == 2) {
            assert(status == LUA_ERRMEM && !strcmp(lua_tostring(L, 2), "not enough memory"));
        } else {
            assert(status == LUA_OK && probe.vector && probe.live_bytes == resize.final_size);
            if (!main_prototype) {
                assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_isfunction(L, 2));
            }
            lua_gc(L, LUA_GCCOLLECT);
            assert(probe.vector);
            lua_pushinteger(L, 42);
            assert(lua_pcall(L, 1, LUA_MULTRET, 0) == LUA_OK);
            assert(lua_gettop(L) == (growth ? 3 : 1));
            if (growth) {
                assert(lua_tointeger(L, 2) == 1 && lua_tointeger(L, 3) == 2);
            }
        }
        lua_gc(L, LUA_GCCOLLECT);
        assert(!probe.vector && !probe.quota.retry_garbage);
        lua_close(L);
        assert(!probe.quota.live);
        if (growth) {
            printf("%s-code-growth %s %s %zu %zu %d %d %d %d %s\n",
                   main_prototype ? "main" : "child", guest ? "guest" : "c", contiguous ? "buffer" : "reader",
                   resize.old, resize.size, refusals, probe.attempts, probe.quota.reads,
                   status, probe.trace);
        }
    }
}

static void parser_child_quota(void) {
    for (int refusals = 0; refusals <= 2; ++refusals) {
        ParserQuota probe = {.refusals = refusals, .child_quota = 1};
        lua_State *L = lua_newstate(parser_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        lua_pushinteger(L, 19);
        probe.enabled = 1;
        int status = lua_load(L, read_parser_quota, &probe, "=quota", "t");
        probe.enabled = 0;
        assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
        assert(probe.child_attempts == (refusals ? 2 : 1));
        if (refusals == 2) {
            assert(status == LUA_ERRMEM && probe.reads == 1 && probe.protos == 2);
            assert(!strcmp(lua_tostring(L, 2), "not enough memory"));
            lua_pop(L, 1);
            assert(luaL_loadstring(L, "return 42") == LUA_OK);
        } else {
            assert(status == LUA_OK && probe.reads == 3 && probe.protos == 3);
        }
        assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 2) == 42);
        lua_close(L);
        assert(probe.live == 0);
    }
}

typedef struct {
    ParserQuota quota;
    void *vector;
    int lexer_seen, nested, expand, shrink, header, refusals, attempts, headers_at_target;
} ChildVectorQuota;

static void *child_vector_alloc(void *ud, void *ptr, size_t old, size_t size) {
    ChildVectorQuota *probe = ud;
    int grow = probe->quota.enabled && !ptr && old == 0 && size == 32 &&
               !probe->vector && probe->lexer_seen &&
               probe->quota.protos == (probe->nested ? 2 : 1);
    if (probe->quota.enabled && !ptr && old == 0 && size == 32)
        probe->lexer_seen = 1;
    int resize = probe->quota.enabled && ptr && ptr == probe->vector && size;
    int expand = resize && probe->expand && old == 32 && size == 64;
    if (!size && ptr == probe->vector) probe->vector = NULL;
    if (resize && !expand)
        assert(probe->expand ? old == 64 && size == 40 : old == 32 && size == 8);
    int header = probe->quota.enabled && probe->header && !ptr && old == LUA_NUMTYPES + 1 &&
                 probe->quota.protos == 1 + probe->nested;
    if (header) assert(probe->vector);
    if ((grow && !probe->expand && !probe->shrink && !probe->header) || expand ||
        (resize && probe->shrink) || header) {
        if (++probe->attempts == 1) {
            assert(probe->quota.retry_garbage);
            probe->headers_at_target = probe->quota.protos;
        } else assert(!probe->quota.retry_garbage);
        if (probe->attempts <= probe->refusals) return NULL;
    }
    void *result = parser_alloc(&probe->quota, ptr, old, size);
    if ((grow || resize) && result) probe->vector = result;
    return result;
}

static const char *read_child_vector(lua_State *L, void *ud, size_t *len) {
    ChildVectorQuota *probe = ud;
    if (++probe->quota.reads == 1) {
        drop_parser_garbage(L, &probe->quota, LUA_TUSERDATA);
        const char *piece = probe->nested ? "return function() return function( "
                                          : "return function( ";
        *len = strlen(piece);
        return piece;
    }
    if (probe->quota.reads == 2) {
        assert(probe->vector && probe->quota.protos == (probe->nested ? 3 : 2));
        const char *piece = probe->nested ? ") return 42 end end" : ") return 42 end";
        *len = strlen(piece);
        return piece;
    }
    assert(probe->quota.reads == 3);
    return NULL;
}

static int guest_child_vector_reader(lua_State *L) {
    ChildVectorQuota *probe = lua_touserdata(L, lua_upvalueindex(1));
    size_t len = 0;
    const char *chunk = read_child_vector(L, probe, &len);
    if (!chunk) return 0;
    lua_pushlstring(L, chunk, len);
    return 1;
}

static int load_child_vector(lua_State *L, ChildVectorQuota *probe,
                             const char *source, int guest) {
    if (guest) {
        luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
        lua_pop(L, 1);
        assert(luaL_loadstring(L, "return load(..., '=child vector', 't')") == LUA_OK);
        if (source) lua_pushstring(L, source);
        else {
            lua_pushlightuserdata(L, probe);
            lua_pushcclosure(L, guest_child_vector_reader, 1);
        }
    }
    if (source) drop_parser_garbage(L, &probe->quota, LUA_TUSERDATA);
    probe->quota.enabled = 1;
    int status;
    if (guest) {
        assert(lua_pcall(L, 1, 2, 0) == LUA_OK);
        status = lua_isnil(L, -2) ? LUA_ERRMEM : LUA_OK;
        if (status == LUA_ERRMEM) lua_remove(L, -2);
        else lua_pop(L, 1);
    } else {
        status = source ? luaL_loadstring(L, source)
                        : lua_load(L, read_child_vector, probe, "=child vector", "t");
    }
    probe->quota.enabled = 0;
    return status;
}

static void parser_child_vectors(void) {
    for (int guest = 0; guest <= 1; ++guest)
    for (int nested = 0; nested <= 1; ++nested)
    for (int contiguous = 0; contiguous <= 1; ++contiguous)
    for (int target = 0; target <= 2; ++target)
    for (int refusals = 0; refusals <= 2; ++refusals) {
        ChildVectorQuota probe = {
            .quota = {.child_quota = 1}, .nested = nested, .shrink = target == 1,
            .header = target == 2, .refusals = refusals
        };
        lua_State *L = lua_newstate(child_vector_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        lua_pushinteger(L, 19);
        const char *source = nested ? "return function() return function( ) return 42 end end"
                                    : "return function( ) return 42 end";
        int status = load_child_vector(L, &probe, contiguous ? source : NULL, guest);
        assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
        assert(probe.headers_at_target == 1 + nested + probe.shrink);
        assert(probe.attempts == (refusals ? 2 : 1));
        assert(probe.quota.reads == (contiguous ? 0 : !probe.shrink && refusals == 2 ? 1 : 3));
        if (refusals == 2) {
            assert(status == LUA_ERRMEM && !strcmp(lua_tostring(L, 2), "not enough memory"));
            lua_pop(L, 1);
            assert(luaL_loadstring(L, "return 42") == LUA_OK);
        } else {
            assert(status == LUA_OK && probe.vector);
            lua_gc(L, LUA_GCCOLLECT);
            assert(probe.vector);
            for (int call = 0; call <= nested; ++call)
                assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_isfunction(L, -1));
        }
        assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 2) == 42);
        lua_gc(L, LUA_GCCOLLECT);
        assert(!probe.vector);
        lua_close(L);
        assert(!probe.quota.live && !probe.quota.retry_garbage);
    }
}

typedef struct {
    void *prototypes[4];
    int loading, count;
} PrototypeQuota;

static void *prototype_alloc(void *ud, void *ptr, size_t old, size_t size) {
    PrototypeQuota *probe = ud;
    if (!size) {
        for (int i = 0; ptr && i < probe->count; ++i)
            if (probe->prototypes[i] == ptr) probe->prototypes[i] = NULL;
        free(ptr);
        return NULL;
    }
    int prototype = probe->loading && !ptr && old == LUA_NUMTYPES + 1 && size == 128;
    void *result = realloc(ptr, size);
    if (prototype && result) {
        assert(probe->count < 4);
        probe->prototypes[probe->count++] = result;
    }
    return result;
}

static void prototype_stage(lua_State *L, const PrototypeQuota *probe, int mask) {
    lua_gc(L, LUA_GCCOLLECT);
    for (int i = 0; i < 4; ++i)
        assert((probe->prototypes[i] != NULL) == ((mask >> i) & 1));
}

static void surviving_prototypes(void) {
    const char *source =
        "return function() return function() return 41 end end,"
        " function() return 42 end";
    PrototypeQuota probe = {0};
    lua_State *L = lua_newstate(prototype_alloc, &probe, 42);
    assert(L);
    luaL_openlibs(L);
    lua_gc(L, LUA_GCSTOP);
    lua_getglobal(L, "load");
    lua_pushstring(L, source);
    probe.loading = 1;
    lua_call(L, 1, 1);
    probe.loading = 0;
    assert(lua_isfunction(L, 1) && probe.count == 4);
    prototype_stage(L, &probe, 15);
    lua_call(L, 0, 2);
    prototype_stage(L, &probe, 14);
    for (int i = 0; i < 2; ++i) {
        lua_pushvalue(L, 1);
        lua_call(L, 0, 1);
    }
    lua_remove(L, 1);
    prototype_stage(L, &probe, 12);
    lua_pushvalue(L, 1);
    lua_call(L, 0, 1);
    assert(lua_tointeger(L, -1) == 42);
    lua_pop(L, 1);
    lua_remove(L, 1);
    prototype_stage(L, &probe, 4);
    lua_call(L, 0, 1);
    assert(lua_tointeger(L, -1) == 41);
    lua_pop(L, 1);
    prototype_stage(L, &probe, 4);
    lua_pop(L, 1);
    prototype_stage(L, &probe, 0);
    lua_close(L);
    puts("surviving child prototypes");
}

static void parser_child_vector_growth(void) {
    const char *source = "return function() return 42 end, function() end, "
                         "function() end, function() end, function() end";
    for (int guest = 0; guest <= 1; ++guest)
    for (int refusals = 0; refusals <= 2; ++refusals) {
        ChildVectorQuota probe = {
            .quota = {.child_quota = 1}, .expand = 1, .refusals = refusals
        };
        lua_State *L = lua_newstate(child_vector_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        int status = load_child_vector(L, &probe, source, guest);
        assert(lua_gettop(L) == 1 && probe.headers_at_target == 5);
        assert(probe.attempts == (refusals ? 2 : 1));
        if (refusals == 2) {
            assert(status == LUA_ERRMEM && !strcmp(lua_tostring(L, 1), "not enough memory"));
        } else {
            assert(status == LUA_OK && probe.vector);
            assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_isfunction(L, 1));
            assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 1) == 42);
        }
        lua_gc(L, LUA_GCCOLLECT);
        assert(!probe.vector);
        lua_close(L);
        assert(!probe.quota.live && !probe.quota.retry_garbage);
    }
}

typedef struct {
    ParserQuota quota;
    size_t string_end;
    int attempts, refusals;
    void *array;
} BinaryAnchorQuota;

static void *binary_anchor_alloc(void *ud, void *ptr, size_t old, size_t size) {
    BinaryAnchorQuota *probe = ud;
    if (!size && ptr == probe->array) probe->array = NULL;
    int array = probe->quota.enabled && !ptr && old == 0 && size == 13;
    if (array) {
        assert(probe->quota.reads <= 1 && probe->quota.protos == 1);
        if (++probe->attempts <= probe->refusals) return NULL;
    }
    void *result = parser_alloc(&probe->quota, ptr, old, size);
    if (array) probe->array = result;
    return result;
}

static const char *read_binary_anchor(lua_State *L, void *ud, size_t *len) {
    (void)L;
    BinaryAnchorQuota *probe = ud;
    ParserQuota *quota = &probe->quota;
    switch (++quota->reads) {
    case 1:
        *len = probe->string_end;
        return quota->binary;
    case 2:
        assert(probe->array);
        *len = quota->length - probe->string_end;
        return quota->binary + probe->string_end;
    default:
        *len = 0;
        return NULL;
    }
}

static void binary_anchor_array_quota(int streamed, const char *mode) {
    const char literal[] = "binary array marker";
    for (int refusals = 0; refusals <= 2; ++refusals) {
        BinaryAnchorQuota probe = {.refusals = refusals};
        lua_State *L = lua_newstate(binary_anchor_alloc, &probe, 42);
        assert(L);
        lua_gc(L, LUA_GCSTOP);
        assert(luaL_loadstring(L, "return 'binary array marker'") == LUA_OK);
        assert(lua_dump(L, save_binary, &probe.quota, 1) == LUA_OK);
        lua_pop(L, 1);
        for (size_t i = 0; i + sizeof(literal) < probe.quota.length; ++i) {
            if (!memcmp(probe.quota.binary + i, literal, sizeof(literal))) {
                probe.string_end = i + sizeof(literal);
                break;
            }
        }
        assert(probe.string_end > 0);
        lua_pushinteger(L, 19);
        probe.quota.enabled = 1;
        int status = streamed ? lua_load(L, read_binary_anchor, &probe, "=quota", mode)
                              : luaL_loadbufferx(L, probe.quota.binary, probe.quota.length,
                                                 "=quota", mode);
        probe.quota.enabled = 0;
        assert(lua_gettop(L) == 2 && lua_tointeger(L, 1) == 19);
        assert(probe.attempts == (refusals ? 2 : 1));
        if (refusals == 2) {
            assert(status == LUA_ERRMEM && probe.quota.reads == streamed && !probe.array);
            assert(!strcmp(lua_tostring(L, 2), "not enough memory"));
        } else {
            assert(status == LUA_OK && probe.quota.reads == 2 * streamed);
            lua_gc(L, LUA_GCCOLLECT);
            assert(!probe.array);
            assert(lua_pcall(L, 0, 1, 0) == LUA_OK && !strcmp(lua_tostring(L, 2), literal));
        }
        lua_close(L);
        assert(probe.quota.live == 0);
    }
}

typedef struct {
    void *cells[2], *garbage;
    int live, accepted, attempts, refusals, freed, target, runtime;
    int capture_garbage, checked_retry, sweeps;
} CellQuota;

static void *cell_alloc(void *ud, void *ptr, size_t old, size_t size) {
    CellQuota *probe = ud;
    if (!size) {
        if (ptr == probe->garbage) probe->garbage = NULL;
        for (int i = 0; i < probe->accepted; ++i) {
            if (ptr && ptr == probe->cells[i]) {
                assert(old == 40);
                probe->cells[i] = NULL;
                probe->freed |= 1 << i;
            }
        }
        if (ptr) --probe->live;
        free(ptr);
        return NULL;
    }
    int cell = probe->target && !ptr && old == LUA_NUMTYPES && size == 40;
    if (cell) {
        ++probe->attempts;
        if (probe->accepted == probe->target - 1) {
            if (probe->runtime && probe->attempts == probe->target + 1) {
                assert(!probe->garbage && !probe->freed);
                probe->checked_retry = 1;
            }
            if (probe->refusals) {
                if (probe->runtime && probe->attempts == probe->target) assert(probe->garbage);
                --probe->refusals;
                return NULL;
            }
        }
    }
    int fresh = ptr == NULL;
    void *next = realloc(ptr, size);
    assert(next);
    probe->live += fresh;
    if (fresh && probe->capture_garbage && old == LUA_TUSERDATA)
        probe->garbage = next;
    if (cell) {
        assert(probe->accepted < 2);
        probe->cells[probe->accepted++] = next;
    }
    return next;
}

static void parser_cells(int guest, int binary, int refusals) {
    CellQuota probe = {.refusals = refusals};
    ParserQuota dump = {0};
    lua_State *L = lua_newstate(cell_alloc, &probe, 42);
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
    lua_pop(L, 1);
    assert(luaL_loadstring(L, "return marker") == LUA_OK);
    const char *input = "return marker";
    size_t length = strlen(input);
    if (binary) {
        assert(luaL_loadstring(L, "local x,y; return function() return x,y end") == LUA_OK);
        assert(lua_pcall(L, 0, 1, 0) == LUA_OK);
        assert(lua_dump(L, save_binary, &dump, 0) == LUA_OK);
        lua_pop(L, 1);
        input = dump.binary;
        length = dump.length;
    }

    int count = binary + 1;
    if (guest) {
        assert(luaL_loadstring(L, "return load(...)") == LUA_OK);
        lua_pushlstring(L, input, length);
        lua_pushliteral(L, "=cells");
        lua_pushstring(L, binary ? "b" : "t");
        probe.target = count;
        assert(lua_pcall(L, 3, 2, 0) == LUA_OK);
    } else {
        probe.target = count;
        int status = luaL_loadbufferx(L, input, length, "=cells", binary ? "b" : "t");
        assert(status == (refusals == 2 ? LUA_ERRMEM : LUA_OK));
    }
    probe.target = 0;
    assert(lua_isfunction(L, 1));
    assert(probe.attempts == count + (refusals != 0));
    assert(probe.accepted == count - (refusals == 2));
    assert(!probe.freed);
    if (refusals == 2) {
        if (guest) assert(lua_isnil(L, 2));
        assert(!strcmp(lua_tostring(L, -1), "not enough memory"));
        lua_settop(L, 1);
        lua_gc(L, LUA_GCCOLLECT);
        assert(probe.freed == (1 << probe.accepted) - 1);
    } else {
        if (guest) assert(lua_isnil(L, 3));
        lua_settop(L, 2);
        assert(lua_isfunction(L, 2));
        lua_upvaluejoin(L, 1, 1, 2, 1);
        assert(lua_upvalueid(L, 1, 1) == lua_upvalueid(L, 2, 1));
        lua_pop(L, 1);
        lua_gc(L, LUA_GCCOLLECT);
        assert(probe.freed == (binary ? 2 : 0));
        lua_newtable(L);
        lua_pushinteger(L, 42);
        lua_setfield(L, -2, "marker");
        assert(lua_setupvalue(L, 1, 1));
        assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 1) == 42);
        lua_gc(L, LUA_GCCOLLECT);
        assert(probe.freed == (1 << count) - 1);
    }
    printf("parser cells %s %s, refusals %d, requests %d, freed %d\n",
           guest ? "guest" : "C", binary ? "binary" : "source",
           refusals, probe.attempts, probe.freed);
    lua_close(L);
    assert(!probe.live);
}

static int drop_cell_garbage(lua_State *L) {
    CellQuota *probe = lua_touserdata(L, lua_upvalueindex(1));
    probe->capture_garbage = 1;
    lua_newuserdatauv(L, 57, 0);
    probe->capture_garbage = 0;
    assert(probe->garbage);
    lua_pop(L, 1);
    lua_pushnil(L);
    lua_pop(L, 1);
    return 0;
}

static int sweep_open_cells(lua_State *L) {
    CellQuota *probe = lua_touserdata(L, lua_upvalueindex(1));
    lua_gc(L, LUA_GCCOLLECT);
    assert(!probe->garbage && !probe->freed);
    assert(probe->accepted == 2);
    ++probe->sweeps;
    return 0;
}

static void runtime_cells(int binary, int refusals) {
    static const char program[] =
        "local prime,sweep=...; local x,y=41,43; prime(); "
        "local first=function() return x,y end; "
        "assert(first()==41); first=nil; sweep(); "
        "local second=function() return x,y end; "
        "return second,function() return function() return x end end";
    CellQuota probe = {.refusals = refusals, .runtime = 1};
    ParserQuota dump = {0};
    lua_State *L = lua_newstate(cell_alloc, &probe, 42);
    assert(L);
    lua_gc(L, LUA_GCSTOP);
    luaL_requiref(L, LUA_GNAME, luaopen_base, 1);
    lua_pop(L, 1);
    lua_pushinteger(L, 19);
    assert(luaL_loadbufferx(L, program, sizeof(program) - 1, "=open cells", "t") == LUA_OK);
    if (binary) {
        assert(lua_dump(L, save_binary, &dump, 0) == LUA_OK);
        lua_pop(L, 1);
        assert(luaL_loadbufferx(L, dump.binary, dump.length, "=open cells", "b") == LUA_OK);
    }
    lua_pushlightuserdata(L, &probe);
    lua_pushcclosure(L, drop_cell_garbage, 1);
    lua_pushlightuserdata(L, &probe);
    lua_pushcclosure(L, sweep_open_cells, 1);
    probe.target = 2;
    int status = lua_pcall(L, 2, 2, 0);
    assert(lua_tointeger(L, 1) == 19);
    assert(probe.attempts == 2 + (refusals != 0));
    assert(probe.checked_retry == (refusals != 0));
    assert(!probe.freed && !probe.garbage);
    if (refusals == 2) {
        assert(status == LUA_ERRMEM && lua_gettop(L) == 2 && probe.accepted == 1);
        assert(!probe.sweeps && !strcmp(lua_tostring(L, 2), "not enough memory"));
        lua_pop(L, 1);
    } else {
        assert(status == LUA_OK && lua_gettop(L) == 3 && probe.accepted == 2);
        assert(probe.sweeps == 1);
        assert(lua_pcall(L, 0, 1, 0) == LUA_OK);
        assert(probe.attempts == 2 + (refusals != 0));
        assert(lua_upvalueid(L, 2, 1) == lua_upvalueid(L, 3, 1));
        lua_remove(L, 2);
        lua_gc(L, LUA_GCCOLLECT);
        assert(probe.freed == 2);
        assert(lua_pcall(L, 0, 1, 0) == LUA_OK && lua_tointeger(L, 2) == 41);
        lua_pop(L, 1);
    }
    probe.target = 0;
    lua_gc(L, LUA_GCCOLLECT);
    assert(probe.freed == (1 << probe.accepted) - 1);
    printf("runtime cells %s, refusals %d, requests %d, freed %d\n",
           binary ? "binary" : "source", refusals, probe.attempts, probe.freed);
    lua_close(L);
    assert(!probe.live);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "guest-retry-gc")) {
        guest_parser_quota(LUA_TUSERDATA);
        guest_parser_quota(LUA_TTABLE);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "parser-cells")) {
        for (int guest = 0; guest <= 1; ++guest)
            for (int binary = 0; binary <= 1; ++binary)
                for (int refusals = 0; refusals <= 2; ++refusals)
                    parser_cells(guest, binary, refusals);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "guest-finish-vectors")) {
        parser_finish_quota(1, 0);
        parser_finish_quota(1, 1);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "runtime-cells")) {
        for (int binary = 0; binary <= 1; ++binary)
            for (int refusals = 0; refusals <= 2; ++refusals)
                runtime_cells(binary, refusals);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "surviving-prototypes")) {
        surviving_prototypes();
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "child-code")) {
        for (int guest = 0; guest <= 1; ++guest)
            for (int contiguous = 0; contiguous <= 1; ++contiguous) {
                parser_initial_vector_quota(guest, contiguous, 16, 1);
                parser_initial_vector_quota(guest, contiguous, 4, 1);
            }
        return 0;
    }
    if (argc == 2 && (!strcmp(argv[1], "main-code-growth") ||
                      !strcmp(argv[1], "child-code-growth"))) {
        const char *source = argv[1][0] == 'm' ? main_growth_source : child_growth_source;
        for (int guest = 0; guest <= 1; ++guest) {
            for (int contiguous = 0; contiguous <= 1; ++contiguous) {
                for (size_t i = 0; i < sizeof(code_growth_resizes) / sizeof(*code_growth_resizes); ++i) {
                    parser_code_finish_quota(guest, contiguous, source, code_growth_resizes[i]);
                }
            }
        }
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "child-finish-vectors")) {
        for (int guest = 0; guest <= 1; ++guest)
            for (int contiguous = 0; contiguous <= 1; ++contiguous) {
                parser_code_finish_quota(guest, contiguous, child_finish_source, (CodeResize){16, 8, 8});
                parser_code_finish_quota(guest, contiguous, child_finish_source, (CodeResize){4, 2, 2});
            }
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "child-vectors")) {
        parser_child_vectors();
        parser_child_vector_growth();
        return 0;
    }
    assert(argc == 1);
    parser_anchor_quota();
    parser_source_quota();
    for (int guest = 0; guest <= 1; ++guest) {
        for (int contiguous = 0; contiguous <= 1; ++contiguous) {
            parser_initial_vector_quota(guest, contiguous, 16, 0);
            parser_initial_vector_quota(guest, contiguous, 4, 0);
            parser_initial_vector_quota(guest, contiguous, 64, 0);
        }
    }
    parser_finish_quota(0, 0);
    parser_child_quota();
    parser_child_vectors();
    parser_child_vector_growth();
    surviving_prototypes();
    c_parser_child_caches();
    parser_lexer_quota(LEXER_IDENTIFIER);
    parser_lexer_quota(LEXER_NUMERAL);
    parser_lexer_quota(LEXER_LONG_STRING);
    parser_lexer_quota(LEXER_LONG_COMMENT);
    parser_lexer_quota(LEXER_QUOTED_STRING);
    parser_lexer_quota(LEXER_QUOTED_ESCAPES);
    guest_parser_quota(0);
    for (int growth = 0; growth <= 1; ++growth) {
        guest_parser_cache_quota(growth);
        c_parser_cache_quota(growth);
    }
    binary_anchor_array_quota(1, "b");
    binary_anchor_array_quota(1, "B");
    binary_anchor_array_quota(0, "b");
    binary_anchor_array_quota(0, "B");
    lua_State *L = luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    lua_register(L, "matrix_c_loader", c_loader);
    lua_register(L, "matrix_resume", resume_loader);
    lua_register(L, "matrix_reset", reset_loader);
    if (luaL_dofile(L, "c-host/loader_matrix.lua") != LUA_OK) {
        fprintf(stderr, "%s\n", lua_tostring(L, -1));
        lua_close(L);
        return 1;
    }
    lua_close(L);
    return 0;
}
