/* All tokens returned by the worker are interned locally by request().
 * No host pointer is serialized. A token names a stack position only
 * while the corresponding activation is alive. */
static int64_t frame_id(const lua_Debug *ar) {
    int64_t id = 0;
    if (ar && ar->i_ci) memcpy(&id, ar->i_ci, sizeof(id));
    return id;
}

int lua_getstack(lua_State *L, int level, lua_Debug *ar) {
    if (level < 0 || !R("dbstack",level,0)) return 0;
    if (L->length != sizeof(int64_t)) abort();
    ar->i_ci = (struct CallInfo *)(void *)L->data;
    return 1;
}

static int dbgint(lua_State *L, int t, const char *k) {
    int kind = lua_getfield(L,t,k);
    int value = kind == LUA_TBOOLEAN ? lua_toboolean(L,-1) : (int)lua_tointeger(L,-1);
    lua_pop(L,1);
    return value;
}
static const char *dbgstr(lua_State *L, int t, const char *k, size_t *len) {
    lua_getfield(L,t,k);
    const char *value = lua_tolstring(L,-1,len);
    lua_pop(L,1);
    return value;
}

int lua_getinfo(lua_State *L, const char *what, lua_Debug *ar) {
    int64_t id = *what=='>' ? 0 : frame_id(ar);
    if (!request(L,"dbinfo",id,0,what,strlen(what))) return 0;
    if (*what=='>') ++what;
    int t=lua_gettop(L);
    if (strchr(what,'S')) {
        ar->source=dbgstr(L,t,"source",&ar->srclen);
        ar->what=dbgstr(L,t,"what",NULL);
        ar->linedefined=dbgint(L,t,"linedefined");
        ar->lastlinedefined=dbgint(L,t,"lastlinedefined");
        const char *s=dbgstr(L,t,"short_src",NULL);
        snprintf(ar->short_src,sizeof(ar->short_src),"%s",s?s:"");
    }
    if (strchr(what,'n')) {
        ar->name=dbgstr(L,t,"name",NULL);
        ar->namewhat=dbgstr(L,t,"namewhat",NULL);
    }
    if (strchr(what,'l')) ar->currentline=dbgint(L,t,"currentline");
    if (strchr(what,'u')) {
        ar->nups=dbgint(L,t,"nups");
        ar->nparams=dbgint(L,t,"nparams");
        ar->isvararg=dbgint(L,t,"isvararg");
    }
    if (strchr(what,'t')) {
        ar->extraargs=dbgint(L,t,"extraargs");
        ar->istailcall=dbgint(L,t,"istailcall");
    }
    if (strchr(what,'r')) {
        ar->ftransfer=dbgint(L,t,"ftransfer");
        ar->ntransfer=dbgint(L,t,"ntransfer");
    }
    if (strchr(what,'f')) lua_getfield(L,t,"func");
    if (strchr(what,'L')) lua_getfield(L,t,"activelines");
    lua_remove(L,t);
    return what[strspn(what,"flnSLrtu")]==0;
}

const char *lua_getlocal(lua_State *L, const lua_Debug *ar, int n) {
    return R("dbgetlocal",frame_id(ar),n) ? L->data : NULL;
}
const char *lua_setlocal(lua_State *L, const lua_Debug *ar, int n) {
    return R("dbsetlocal",frame_id(ar),n) ? L->data : NULL;
}
const char *lua_getupvalue(lua_State *L, int i, int n) {
    return R("dbgetup",i,n) ? L->data : NULL;
}
const char *lua_setupvalue(lua_State *L, int i, int n) {
    return R("dbsetup",i,n) ? L->data : NULL;
}
void *lua_upvalueid(lua_State *L, int i, int n) {
    return R("dbid",i,n) ? (void *)(L->data+1) : NULL;
}
void lua_upvaluejoin(lua_State *L, int i, int n, int j, int m) {
    int32_t pair[]={n,m};
    request(L,"dbjoin",i,j,(const char *)pair,sizeof(pair));
}
const void *lua_topointer(lua_State *L, int i) {
    switch (lua_type(L,i)) {
        case LUA_TLIGHTUSERDATA: case LUA_TUSERDATA: return lua_touserdata(L,i);
        case LUA_TSTRING: return lua_tostring(L,i);
        default: return R("dbptr",i,0) ? L->data+1 : NULL;
    }
}
/* The client currently owns a single synchronous running state. Errors
 * unwind through its protected call boundary, without suspending it. */
int lua_isyieldable(lua_State *L) { return !L->reading && R("dbyield",0,0); }

/* The ordinary C callback protocol transports events and Lua values.
 * The actual hook function stays entirely in this process. */
static int dispatch_hook(lua_State *L) {
    lua_Debug ar;
    const char *event=lua_tostring(L,1);
    if (!L->hook || !event || !R("dbishook",0,0) || !lua_getstack(L,0,&ar)) return 0;
    if (!strcmp(event,"call")) ar.event=LUA_HOOKCALL;
    else if (!strcmp(event,"return")) ar.event=LUA_HOOKRET;
    else if (!strcmp(event,"tail call")) ar.event=LUA_HOOKTAILCALL;
    else if (!strcmp(event,"line")) ar.event=LUA_HOOKLINE;
    else if (!strcmp(event,"count")) ar.event=LUA_HOOKCOUNT;
    else return 0;
    ar.currentline=ar.event==LUA_HOOKLINE ? (int)lua_tointeger(L,2) : -1;
    lua_settop(L,0);
    L->hook(L,&ar);
    return 0;
}

void lua_sethook(lua_State *L, lua_Hook hook, int mask, int count) {
    if (!hook || !mask) { hook=NULL; mask=0; }
    char flags[3];
    size_t n=0;
    if (mask & LUA_MASKCALL) flags[n++]='c';
    if (mask & LUA_MASKRET) flags[n++]='r';
    if (mask & LUA_MASKLINE) flags[n++]='l';
    if (hook) lua_pushcfunction(L,dispatch_hook);
    else lua_pushnil(L);
    request(L,"dbhook",0,(mask & LUA_MASKCOUNT) ? count : 0,flags,n);
    L->hook=hook;
    L->hook_count=count;
    L->hook_mask=(unsigned char)mask;
}
lua_Hook lua_gethook(lua_State *L) { return L->hook; }
int lua_gethookmask(lua_State *L) { return L->hook_mask; }
int lua_gethookcount(lua_State *L) { return L->hook_count; }
