/* The Lua format language is not a printf format. Keep unsupported
 * conversions literal, and convert numbers with the VM's own rules. */
typedef struct {
    lua_State *L;
    size_t used, capacity;
    int step,copy_started;
    char *data;
    char local[LUA_IDSIZE+LUA_N2SBUFFSZ+95];
} FormatBuffer;

static void format_release(FormatBuffer *buffer) {
    if (buffer->data!=buffer->local)
        client_resize(buffer->L,buffer->data,buffer->capacity,0);
}

/* Formatting has its own inline limit and grows by the size of the
 * incoming piece. Keep the previous allocation on a refused resize. */
static void format_add(FormatBuffer *buffer,const char *text,size_t len) {
    size_t size=format_capacity(buffer->used,len,buffer->capacity,LUNOX_PAYLOAD_LIMIT);
    if (!size) client_oom(buffer->L);
    if (size!=buffer->capacity) {
        int local=buffer->data==buffer->local;
        char *next=retry_resize(buffer->L,local ? NULL : buffer->data,
                                local ? 0 : buffer->capacity,size);
        if (!next) client_oom(buffer->L);
        if (local) memcpy(next,buffer->local,buffer->used);
        buffer->data=next;
        buffer->capacity=size;
    }
    memcpy(buffer->data+buffer->used,text,len);
    buffer->used+=len;
}

static void format_byte(FormatBuffer *buffer,char ch) {
    format_add(buffer,&ch,1);
}

/* Convert a numeral on the stack without interning a temporary string.
 * A short final result may already exist even when the numeral does not. */
static void format_number(FormatBuffer *buffer) {
    char text[LUA_N2SBUFFSZ];
    unsigned size=lua_numbertocstring(buffer->L,-1,text);
    lua_pop(buffer->L,1);
    if (!size) client_oom(buffer->L);
    format_add(buffer,text,size-1);
}

static void aux_utf8(FormatBuffer *buffer, unsigned long code) {
    char encoded[6];
    size_t pos = sizeof(encoded);
    if (code <= 0x7f) {
        format_byte(buffer, (char)code);
        return;
    }
    if (code > 0x7fffffffUL) {
        luaL_error(buffer->L, "invalid UTF-8 code point");
        return;
    }
    unsigned mask = 0x3f;
    do {
        encoded[--pos] = (char)(0x80 | (code & 0x3f));
        code >>= 6;
        mask >>= 1;
    } while (code > mask);
    encoded[--pos] = (char)((0xffu ^ (2 * mask + 1)) | code);
    format_add(buffer, encoded + pos, sizeof(encoded) - pos);
}

static const char *aux_format_into(lua_State *L, FormatBuffer *buffer,
                                   const char *fmt, va_list args) {
    const char *p;
    while ((p = strchr(fmt, '%')) && p[1]) {
        format_add(buffer, fmt, (size_t)(p - fmt));
        switch (p[1]) {
        case '%': format_byte(buffer, '%'); break;
        case 'c': {
            int ch = va_arg(args, int);
            format_byte(buffer, (char)ch);
            break;
        }
        case 's': {
            const char *s = va_arg(args, const char *);
            if (!s) s="(null)";
            format_add(buffer,s,strlen(s));
            break;
        }
        case 'd':
            lua_pushinteger(L, va_arg(args, int));
            format_number(buffer);
            break;
        case 'I':
            lua_pushinteger(L, va_arg(args, lua_Integer));
            format_number(buffer);
            break;
        case 'f':
            lua_pushnumber(L, va_arg(args, lua_Number));
            format_number(buffer);
            break;
        case 'U':
            aux_utf8(buffer, va_arg(args, unsigned long));
            break;
        case 'p': {
            char addr[64];
            int n = snprintf(addr, sizeof(addr), "%p", va_arg(args, void *));
            if (n < 0 || (size_t)n >= sizeof(addr)) {
                luaL_error(L, "cannot format pointer");
                return NULL;
            }
            format_add(buffer, addr, (size_t)n);
            break;
        }
        default: format_add(buffer, p, 2); break;
        }
        fmt = p + 2;
    }
    format_add(buffer,fmt,strlen(fmt));
    buffer->copy_started=1;
    return push_string_copy(L,buffer->data,buffer->used,&buffer->step);
}

static const char *aux_protected_format(lua_State *L, FormatBuffer *buffer,
                                        const char *fmt, va_list args) {
    int top = lua_gettop(L);
    jmp_buf scope;
    jmp_buf *previous = L->handler;
    L->handler = &scope;
    if (setjmp(scope)) {
        L->handler = previous;
        format_release(buffer);
        /* Lua 5.5.1 leaves the previous top intact on allocation failure. */
        lua_settop(L, top);
        return NULL;
    }
    const char *result = aux_format_into(L, buffer, fmt, args);
    L->handler = previous;
    format_release(buffer);
    return result;
}

static const char *format_string(lua_State *L,const char *fmt,va_list args,int *step) {
    /* Keep the modified buffer outside the function that calls setjmp. */
    FormatBuffer buffer={.L=L};
    buffer.data=buffer.local;
    buffer.capacity=sizeof(buffer.local);
    const char *text=aux_protected_format(L,&buffer,fmt,args);
    *step=text ? buffer.step : !buffer.copy_started;
    return text;
}

const char *lua_pushvfstring(lua_State *L,const char *fmt,va_list args) {
    int step;
    const char *text=format_string(L,fmt,args,&step);
    if (step) R("allocationgc",0,0);
    return text;
}

const char *lua_pushfstring(lua_State *L,const char *fmt,...) {
    va_list args;
    int step;
    va_start(args,fmt);
    const char *text=format_string(L,fmt,args,&step);
    va_end(args);
    if (!text) client_oom(L);
    if (step) R("allocationgc",0,0);
    return text;
}

void luaL_where(lua_State *L, int level) {
    R("where", level, 0);
    if (shared(L)->alloc!=luaL_alloc) (void)lua_tostring(L,-1);
}

/* The source's temporary traceback must be popped even when preparing
 * the destination buffer throws. No transfer is pending during growth. */
static void copy_traceback(lua_State *L,lua_State *from) {
    size_t length=(size_t)lua_rawlen(from,-1);
    jmp_buf scope;
    jmp_buf *previous=L->handler;
    if (previous) L->handler=&scope;
    int error;
    switch (setjmp(scope)) {
    case 0: {
        luaL_Buffer buffer;
        TextTarget target={luaL_buffinitsize(L,&buffer,length),length};
        L->handler=previous;
        exchange_into(from,"dbtext",-1,0,NULL,0,NULL,NULL,NULL,&target);
        lua_pop(from,1);
        luaL_pushresultsize(&buffer,length);
        return;
    }
    case 1: error=1; break;
    case 2: error=2; break;
    case 3: error=3; break;
    case 4: error=4; break;
    default: abort();
    }
    L->handler=previous;
    lua_pop(from,1);
    longjmp(*previous,error);
}

void luaL_traceback(lua_State *L, lua_State *from, const char *msg, int level) {
    request(from, "traceback", level, msg != NULL, msg, msg ? strlen(msg) : 0);
    if (owner(L)==owner(from)) {
        /* Move the rooted value before exporting it. An allocation
         * failure must use the destination's protected call, even when
         * the inspected coroutine is suspended without a handler. */
        lua_xmove(from,L,1);
        size_t length=(size_t)lua_rawlen(L,-1);
        if (length>LUAL_BUFFERSIZE) {
            luaL_Buffer buffer;
            TextTarget target={luaL_buffinitsize(L,&buffer,length),length};
            exchange_into(L,"dbtext",-2,0,NULL,0,NULL,NULL,NULL,&target);
            luaL_pushresultsize(&buffer,length);
            lua_remove(L,-2);
        } else if (shared(L)->alloc!=luaL_alloc) (void)lua_tostring(L,-1);
    } else {
        copy_traceback(L,from);
    }
}

int luaL_error(lua_State *L, const char *fmt, ...) {
    luaL_where(L, 1);
    va_list args;
    va_start(args, fmt);
    const char *result = lua_pushvfstring(L, fmt, args);
    va_end(args);
    if (!result) client_oom(L);
    lua_concat(L, 2);
    return lua_error(L);
}

/* A protected call may have no name at its call site. Look in loaded
 * modules and their fields, including globals exposed through _G. */
static const char *aux_global_name(lua_State *L, lua_Debug *frame) {
    int top = lua_gettop(L);
    if (lua_getinfo(L, "f", frame) && lua_isfunction(L, -1) &&
        lua_getfield(L, LUA_REGISTRYINDEX, LUA_LOADED_TABLE) == LUA_TTABLE) {
        luaL_checkstack(L, 6, "not enough stack");
        lua_pushnil(L);
        while (lua_next(L, -2)) {
            if (lua_type(L, -2) == LUA_TSTRING) {
                if (lua_rawequal(L, top + 1, -1)) {
                    lua_copy(L, -2, top + 1);
                    goto found;
                }
                if (lua_istable(L, -1)) {
                    lua_pushnil(L);
                    while (lua_next(L, -2)) {
                        if (lua_type(L, -2) == LUA_TSTRING && lua_rawequal(L, top + 1, -1)) {
                            /* Join the byte strings before treating the name
                             * as a C string, including embedded NULs. */
                            lua_pop(L, 1);
                            lua_pushliteral(L, ".");
                            lua_replace(L, -3);
                            lua_concat(L, 3);
                            lua_copy(L, -1, top + 1);
                            goto found;
                        }
                        lua_pop(L, 1);
                    }
                }
            }
            lua_pop(L, 1);
        }
    }
    lua_settop(L, top);
    return "?";
found:
    /* luaL_where and message formatting can allocate. Keep the name
     * rooted until luaL_error unwinds the callback. */
    lua_settop(L, top + 1);
    const char *name = lua_tostring(L, -1);
    return !strncmp(name, LUA_GNAME ".", sizeof(LUA_GNAME)) ? name + sizeof(LUA_GNAME) : name;
}

int luaL_argerror(lua_State *L, int arg, const char *reason) {
    lua_Debug frame;
    if (!lua_getstack(L, 0, &frame) || !lua_getinfo(L, "nt", &frame))
        return luaL_error(L, "bad argument #%d (%s)", arg, reason);
    const char *name = frame.name ? frame.name : aux_global_name(L, &frame);
    if (arg <= frame.extraargs)
        return luaL_error(L, "bad extra argument #%d to '%s' (%s)", arg, name, reason);
    arg -= frame.extraargs;
    if (frame.namewhat && !strcmp(frame.namewhat, "method") && --arg == 0)
        return luaL_error(L, "calling '%s' on bad self (%s)", name, reason);
    return luaL_error(L, "bad argument #%d to '%s' (%s)", arg, name, reason);
}

int luaL_typeerror(lua_State *L, int arg, const char *expected) {
    /* A missing argument uses nil's metatable. A non-string field
     * remains on the stack during the subsequent type query. */
    const char *actual;
    if (luaL_getmetafield(L, arg, "__name") == LUA_TSTRING)
        actual = lua_tostring(L, -1);
    else {
        int type = lua_type(L, arg);
        actual = type == LUA_TLIGHTUSERDATA ? "light userdata" : lua_typename(L, type);
    }
    return luaL_argerror(L, arg, lua_pushfstring(L, "%s expected, got %s", expected, actual));
}

int luaL_fileresult(lua_State *L, int ok, const char *name) {
    int error = errno;
    if (ok) {
        lua_pushboolean(L, 1);
        return 1;
    }
    luaL_pushfail(L);
    const char *msg = error ? strerror(error) : "(no extra info)";
    if (name) lua_pushfstring(L, "%s: %s", name, msg);
    else lua_pushstring(L, msg);
    lua_pushinteger(L, error);
    return 3;
}

int luaL_execresult(lua_State *L, int status) {
    if (status && errno) return luaL_fileresult(L, 0, NULL);
    int signaled = WIFSIGNALED(status);
    int code = signaled ? WTERMSIG(status) : WIFEXITED(status) ? WEXITSTATUS(status) : status;
    if (!signaled && !code) lua_pushboolean(L, 1);
    else luaL_pushfail(L);
    lua_pushstring(L, signaled ? "signal" : "exit");
    lua_pushinteger(L, code);
    return 3;
}

typedef struct {
    FILE *file;
    size_t prefix;
    char bytes[BUFSIZ];
} AuxFile;

static const char *aux_read(lua_State *L, void *ud, size_t *size) {
    (void)L;
    AuxFile *input = ud;
    if (input->prefix) {
        *size = input->prefix;
        input->prefix = 0;
    } else {
        if (feof(input->file) || ferror(input->file)) return NULL;
        *size = fread(input->bytes, 1, sizeof(input->bytes), input->file);
    }
    return input->bytes;
}

static int aux_file_error(lua_State *L, const char *action, const char *name, int error) {
    if (error) lua_pushfstring(L, "cannot %s %s: %s", action, name, strerror(error));
    else lua_pushfstring(L, "cannot %s %s", action, name);
    lua_remove(L, -2);
    return LUA_ERRFILE;
}

static int aux_first(FILE *file, int *comment) {
    int first=getc(file);
    if (first==0xef && getc(file)==0xbb && getc(file)==0xbf) first=getc(file);
    *comment=first=='#';
    if (*comment) {
        while (first!=EOF && first!='\n') first=getc(file);
        first=getc(file);
    }
    return first;
}

int luaL_loadfilex(lua_State *L, const char *filename, const char *mode) {
    const char *chunk = filename ? lua_pushfstring(L, "@%s", filename)
                                 : lua_pushliteral(L, "=stdin");
    errno = 0;
    AuxFile input = {.file = filename ? fopen(filename, "r") : stdin};
    if (!input.file) return aux_file_error(L, "open", filename, errno);
    int comment;
    int first = aux_first(input.file, &comment);
    if (first == LUA_SIGNATURE[0]) {
        /* Named binary inputs are reopened even on POSIX. A second open
         * of a non-seekable path need not see the original first byte. */
        if (filename) {
            errno = 0;
            input.file = freopen(filename, "rb", input.file);
            if (!input.file) return aux_file_error(L, "reopen", filename, errno);
            first = aux_first(input.file, &comment);
        }
    } else if (comment) input.bytes[input.prefix++] = '\n';
    if (first != EOF) input.bytes[input.prefix++] = (char)first;
    int status = lua_load(L, aux_read, &input, chunk, mode);
    int failed = ferror(input.file);
    /* Lua discards errno from the reader and keeps only a close error. */
    errno = 0;
    if (filename) fclose(input.file);
    if (failed) {
        int error = errno;
        lua_pop(L, 1);
        return aux_file_error(L, "read", chunk + 1, error);
    }
    lua_remove(L, -2);
    return status;
}

unsigned lua_numbertocstring(lua_State *L, int i, char *buffer) {
    if (!R("numstr", i, 0) || L->length >= LUA_N2SBUFFSZ) return 0;
    memcpy(buffer, L->data, L->length);
    buffer[L->length] = '\0';
    return (unsigned)L->length + 1;
}

size_t lua_stringtonumber(lua_State *L, const char *s) {
    return (size_t)request(L, "strnum", 0, 0, s, strlen(s));
}
