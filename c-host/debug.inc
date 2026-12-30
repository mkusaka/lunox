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
    int tag=lua_type(L,i);
    switch (tag) {
        case LUA_TLIGHTUSERDATA: case LUA_TUSERDATA: return lua_touserdata(L,i);
        case LUA_TTHREAD: return lua_tothread(L,i);
        case LUA_TSTRING: {
            /* lua_topointer identifies the object, not its byte storage.
             * Distinct external strings can borrow the same byte array. */
            int64_t id=R("tostring",i,0);
            if (id<0 && id!=INT64_MIN) return *external_slot(L,-id);
            if (id==1) return owner(L)->copies;
            return *copy_slot(L,id);
        }
        case LUA_TTABLE: case LUA_TFUNCTION: {
            int64_t id=R("dbptr",i,0);
            if (id==2) return (const void *)(uintptr_t)lua_tocfunction(L,i);
            return id ? identity(L,id,tag) : NULL;
        }
        default: return NULL;
    }
}
/* The client currently owns a single synchronous running state. Errors
 * unwind through its protected call boundary, without suspending it. */
int lua_isyieldable(lua_State *L) { return !L->reading && R("dbyield",0,0); }

/* The ordinary C callback protocol transports events and Lua values.
 * The actual hook function stays entirely in this process. */
static int dispatch_hook(lua_State *L, int64_t handle) {
    if (handle<=0 || (uint64_t)handle>owner(L)->nhooks) abort();
    lua_Hook hook=owner(L)->hooks[handle-1];
    lua_Debug ar;
    const char *event=lua_tostring(L,1);
    if (!event || !lua_getstack(L,0,&ar)) return 0;
    if (!strcmp(event,"call")) ar.event=LUA_HOOKCALL;
    else if (!strcmp(event,"return")) ar.event=LUA_HOOKRET;
    else if (!strcmp(event,"tail call")) ar.event=LUA_HOOKTAILCALL;
    else if (!strcmp(event,"line")) ar.event=LUA_HOOKLINE;
    else if (!strcmp(event,"count")) ar.event=LUA_HOOKCOUNT;
    else return 0;
    ar.currentline=ar.event==LUA_HOOKLINE ? (int)lua_tointeger(L,2) : -1;
    lua_settop(L,0);
    hook(L,&ar);
    return 0;
}

/* Lua's hook dispatcher has a stable identity, even if the Lua closure
 * is replaced. Reinstalling it uses the guest's existing registry entry. */
static void guest_hook(lua_State *L, lua_Debug *ar) {
    R("dbinvokehook",ar->event,ar->currentline);
}

static int64_t hook_handle(lua_State *L,lua_Hook hook) {
    if (!hook) return 0;
    if (hook==guest_hook) return -1;
    lua_State *main=owner(L);
    size_t i=0;
    while (i<main->nhooks && main->hooks[i]!=hook) ++i;
    if (i==main->nhooks) {
        if (i>=SIZE_MAX/sizeof(hook)) client_oom(L);
        lua_Hook *hooks=client_resize(L,main->hooks,i*sizeof(hook),(i+1)*sizeof(hook));
        if (!hooks) client_oom(L);
        main->hooks=hooks;
        main->hooks[main->nhooks++]=hook;
    }
    return (int64_t)i+1;
}

void lua_sethook(lua_State *L, lua_Hook hook, int mask, int count) {
    if (!hook || !mask) { hook=NULL; mask=0; }
    int64_t handle=hook_handle(L,hook);
    request(L,"dbhook",(unsigned char)mask,count,(const char *)&handle,sizeof(handle));
}
lua_Hook lua_gethook(lua_State *L) {
    int64_t handle=R("dbgethook",0,0);
    if (handle==-1) return guest_hook;
    if (!handle) return NULL;
    if ((uint64_t)handle>owner(L)->nhooks) abort();
    return owner(L)->hooks[handle-1];
}
int lua_gethookmask(lua_State *L) { return (int)R("dbmask",0,0); }
int lua_gethookcount(lua_State *L) { return (int)R("dbcount",0,0); }
