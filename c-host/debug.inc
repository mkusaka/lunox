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
    const char *value = R("dbtext",-1,0) ? L->data : NULL;
    if (len) *len = L->length;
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
            if (id==INT64_MIN) return owner(L)->memory_error;
            if (id<0) return *external_slot(L,-id);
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
    const char *event=lua_tostring(L,-2);
    if (!event || !lua_getstack(L,0,&ar)) return 0;
    if (!strcmp(event,"call")) ar.event=LUA_HOOKCALL;
    else if (!strcmp(event,"return")) ar.event=LUA_HOOKRET;
    else if (!strcmp(event,"tail call")) ar.event=LUA_HOOKTAILCALL;
    else if (!strcmp(event,"line")) ar.event=LUA_HOOKLINE;
    else if (!strcmp(event,"count")) ar.event=LUA_HOOKCOUNT;
    else return 0;
    ar.currentline=ar.event==LUA_HOOKLINE ? (int)lua_tointeger(L,-1) : -1;
    lua_pop(L,2);
    L->yieldable_hook = ar.event == LUA_HOOKLINE || ar.event == LUA_HOOKCOUNT;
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
        if (i==main->hook_capacity) {
            lua_Hook *hooks=grow_catalog(L,main->hooks,i,INITIAL_HOOKS,sizeof(hook));
            if (!hooks) return INT64_MIN;
            main->hooks=hooks;
            main->hook_capacity=2*i;
        }
        main->hooks[main->nhooks++]=hook;
    }
    return (int64_t)i+1;
}

/* May interrupt the caller while it waits in request(). Never allocate,
 * acquire a lock or perform I/O here. A later setter supersedes an
 * undelivered update on the same coroutine. */
void lua_sethook(lua_State *L, lua_Hook hook, int mask, int count) {
    for (int i=0; i<HOOK_SLOTS; ++i) {
        HookSlot *slot=&L->updates[i];
        int free_slot=0;
        if (!atomic_compare_exchange_strong(&slot->busy,&free_slot,1)) continue;
        slot->hook=mask ? hook : NULL;
        slot->mask=hook ? (unsigned char)mask : 0;
        slot->count=count;
        int previous=atomic_exchange(&L->latest,i+1);
        if (previous) atomic_store(&L->updates[previous-1].busy,0);
        atomic_store(&L->main->pending_hooks,1);
        return;
    }
}

/* The caller is now outside the signal handler. Only this thread mutates
 * the hook catalog. Close the batch even if the custom allocator refuses
 * growth, so neither side can be left waiting in the nested exchange. */
static void send_hook_updates(lua_State *L) {
    int64_t failed=0;
    for (lua_State *t=owner(L); t; t=t->next_thread) {
        int index=atomic_exchange(&t->latest,0);
        if (!index) continue;
        HookSlot *slot=&t->updates[index-1];
        int64_t handle=hook_handle(t,slot->hook);
        int32_t args[2]={slot->mask,slot->count};
        atomic_store(&slot->busy,0);
        if (handle==INT64_MIN) {
            failed=1;
            continue;
        }
        unsigned char reply[40]="hookchange";
        int64_t fields[3]={t->tid,handle,sizeof(args)};
        memcpy(reply+16,fields,sizeof(fields));
        if (!transfer(L->fd,reply,sizeof(reply),1) ||
            !transfer(L->fd,args,sizeof(args),1)) abort();
    }
    unsigned char done[40]="hookdone";
    memcpy(done+16,&failed,sizeof(failed));
    if (!transfer(L->fd,done,sizeof(done),1)) abort();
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
