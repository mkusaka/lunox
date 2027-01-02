/* Fresh C states start without library effects. Direct luaopen_*
 * invocations build new tables. Only require caches a module. */
static int open_math_selected(lua_State *L) {
    luaL_openselectedlibs(L,LUA_MATHLIBK,0);
    return 0;
}

static size_t reported_bytes(lua_State *L) {
    size_t kb=(size_t)lua_gc(L,LUA_GCCOUNT);
    return kb*1024+(size_t)lua_gc(L,LUA_GCCOUNTB);
}

/* The user-value array is part of the original block. Assigning the
 * last slot must not charge an extra table or any new array storage. */
static void userdata_counts(lua_State *L, Ledger *ledger) {
    typedef union { LUAI_MAXALIGN; } Alignment;
    if (sizeof(void *)!=8 || _Alignof(Alignment)!=16) return;
    lua_gc(L,LUA_GCSTOP);
    const int slots[]={0,1,2,257,65535};
    for (size_t i=0; i<sizeof(slots)/sizeof(*slots); ++i) {
        size_t before=reported_bytes(L);
        assert(lua_newuserdatauv(L,i*13,slots[i]));
        size_t cost=ledger->userdata_bytes;
        assert(reported_bytes(L)==before+cost);
        if (slots[i]) {
            lua_pushinteger(L,73);
            assert(lua_setiuservalue(L,-2,slots[i]));
            assert(reported_bytes(L)==before+cost);
        }
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(reported_bytes(L)==before);
    }
    lua_gc(L,LUA_GCRESTART);
}

static int opened_fields, saw_preload;

static int log_library_export(lua_State *L) {
    const char *key=lua_tostring(L,2);
    ++opened_fields;
    if (opened_fields==1) assert(!strcmp(key,"assert"));
    if (opened_fields<=23) assert(lua_isfunction(L,3));
    if (opened_fields==24 || opened_fields==25) {
        assert(!strcmp(key,opened_fields==24 ? "_G" : "_VERSION"));
        assert(lua_isboolean(L,3) && !lua_toboolean(L,3));
    }
    if (opened_fields==26) assert(!strcmp(key,"require"));
    if (opened_fields==27) assert(!strcmp(key,"package"));
    if (opened_fields==28) assert(!strcmp(key,"math"));
    lua_pushvalue(L,2);
    lua_pushvalue(L,3);
    lua_rawset(L,1);
    return 0;
}

static int selected_override(lua_State *L) {
    if (strcmp(lua_tostring(L,2),"math")) return 0;
    lua_getfield(L,LUA_REGISTRYINDEX,LUA_PRELOAD_TABLE);
    lua_getfield(L,-1,"coroutine");
    saw_preload=lua_tocfunction(L,-1)==luaopen_coroutine;
    lua_pushinteger(L,49);
    return 1;
}

static void library_metatables(void) {
    for (int mixed=0; mixed<2; ++mixed) {
        lua_State *L=luaL_newstate();
        assert(L);
        opened_fields=saw_preload=0;
        luaL_getsubtable(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE);
        lua_newtable(L);
        lua_pushcfunction(L,selected_override);
        lua_setfield(L,-2,"__index");
        lua_setmetatable(L,-2);
        lua_pop(L,1);
        lua_pushglobaltable(L);
        lua_newtable(L);
        lua_pushcfunction(L,log_library_export);
        lua_setfield(L,-2,"__newindex");
        lua_setmetatable(L,-2);
        lua_pop(L,1);
        luaL_openselectedlibs(L,LUA_GLIBK|LUA_LOADLIBK|LUA_MATHLIBK,mixed ? LUA_COLIBK : 0);
        assert(opened_fields==28 && saw_preload==mixed && !lua_gettop(L));
        assert(lua_getglobal(L,"math")==LUA_TNUMBER && lua_tointeger(L,-1)==49);
        assert(lua_getglobal(L,"_VERSION")==LUA_TSTRING);
        assert(!strcmp(lua_tostring(L,-1),LUA_VERSION));
        lua_close(L);
    }
}

static void external_keys(lua_State *L) {
    Ledger storage={0};
    static const char fixed[]="an external string";
    lua_gc(L,LUA_GCSTOP);
    size_t start=reported_bytes(L);
    assert(lua_pushexternalstring(L,fixed,sizeof(fixed)-1,NULL,NULL)==fixed);
    assert(reported_bytes(L)==start+32);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(reported_bytes(L)==start);
    for (size_t len=40; len<=41; ++len) {
        lua_createtable(L,1,1);
        char *s=tracked_alloc(&storage,NULL,0,len+1);
        assert(s);
        memset(s,'z',len);
        s[7]=s[len]=0;
        size_t before=reported_bytes(L);
        assert(lua_pushexternalstring(L,s,len,tracked_alloc,&storage)==s);
        assert(reported_bytes(L)==before+48);
        lua_pushvalue(L,2);
        lua_rawseti(L,1,1);
        assert(reported_bytes(L)==before+48);
        lua_pushinteger(L,73);
        lua_rawset(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(storage.live==1);
        assert(lua_rawgeti(L,1,1)==LUA_TSTRING && lua_tostring(L,-1)==s);
        lua_pop(L,1);
        lua_pushnil(L);
        lua_rawseti(L,1,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(storage.live==(len>40));
        lua_pushnil(L);
        assert(lua_next(L,1) && lua_tointeger(L,-1)==73);
        size_t size=0;
        const char *key=lua_tolstring(L,-2,&size);
        assert(key && size==len && !key[7] && key[len-1]=='z');
        if (len>40) assert(key==s);
        lua_settop(L,0);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!storage.live);
    }
    lua_gc(L,LUA_GCRESTART);
}

static void seed_stream(lua_State *L,int idx) {
    lua_getfield(L,idx,"randomseed");
    lua_pushinteger(L,42);lua_pushinteger(L,7);
    lua_call(L,2,0);
}
static lua_Integer stream_word(lua_State *L,int idx) {
    lua_getfield(L,idx,"random");lua_pushinteger(L,0);lua_call(L,1,1);
    lua_Integer result=lua_tointeger(L,-1);lua_pop(L,1);
    return result;
}
static void random_streams(lua_State *L) {
    assert(!lua_gettop(L));
    assert(luaopen_math(L)==1 && luaopen_math(L)==1);
    seed_stream(L,1);seed_stream(L,2);
    assert(stream_word(L,1)==stream_word(L,2));
    lua_getfield(L,1,"random");
    lua_getfield(L,1,"randomseed");
    lua_getfield(L,2,"random");
    assert(!lua_rawequal(L,3,5));
    lua_CFunction random_fn=lua_tocfunction(L,3);
    assert(random_fn && random_fn==lua_tocfunction(L,5));
    assert(lua_topointer(L,3)!=lua_topointer(L,5));
    assert(lua_getupvalue(L,3,1) && lua_getupvalue(L,4,1) && lua_getupvalue(L,5,1));
    assert(lua_rawequal(L,6,7) && !lua_rawequal(L,6,8));
    assert(lua_rawlen(L,6)==32);
    unsigned char *state=lua_touserdata(L,6);
    assert(state && state==lua_topointer(L,7));
    /* Four native words after seeding with (42,7) and drawing once. */
    const uint64_t words[]={UINT64_C(0x2e815453ab545682),
        UINT64_C(0x5e43f31da50e585c),
        UINT64_C(0x50755066ffd60029),
        UINT64_C(0xeba04233e7b02dec)};
    assert(!memcmp(state,words,sizeof(words)));
    unsigned char snapshot[32];
    memcpy(snapshot,state,32);
    lua_Integer expected=stream_word(L,1);
    assert(expected==stream_word(L,2) && memcmp(snapshot,state,32));
    memcpy(state,snapshot,32);
    assert(stream_word(L,1)==expected);
    lua_pushvalue(L,6);
    lua_pushcclosure(L,random_fn,1);
    lua_pushinteger(L,0);
    lua_call(L,1,1);
    assert(lua_tointeger(L,-1)==stream_word(L,2));
    lua_pop(L,1);
    lua_pushvalue(L,8);
    assert(lua_setupvalue(L,3,1));
    assert(lua_getupvalue(L,3,1) && lua_rawequal(L,-1,8));
    lua_pop(L,1);
    memcpy(snapshot,state,32);
    (void)stream_word(L,1);
    assert(!memcmp(snapshot,state,32));
    lua_settop(L,0);
}

static void random_quotas(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    lua_gc(L,LUA_GCCOLLECT);
    size_t baseline=ledger.userdata;
    for (int i=0;i<2;i++) {
        lua_pushcfunction(L,luaopen_math);
        ledger.reject_tag=i==0 ? LUA_TUSERDATA : LUA_TFUNCTION;
        int status=lua_pcall(L,0,1,0);
        ledger.reject_tag=0;
        assert(status==LUA_ERRMEM);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        assert(ledger.userdata==baseline);
    }
    random_streams(L);
    lua_gc(L,LUA_GCCOLLECT);
    assert(ledger.userdata==baseline);
    lua_close(L);
    assert(!ledger.live);
}

/* An ordinary alias can survive in a table even if only a different
 * occurrence has ever crossed the C boundary. */
static void short_aliases(lua_State *L, Ledger *ledger) {
    static const char name[]="hidden\0alias";
    for (int as_key=0; as_key<2; ++as_key) {
        lua_newtable(L);
        const char *exported=lua_pushlstring(L,name,sizeof(name)-1);
        if (as_key) {
            lua_pushexternalstring(L,name,sizeof(name)-1,NULL,NULL);
            lua_pushinteger(L,47);
            lua_rawset(L,1);
        }
        else {
            assert(!luaL_dostring(L,"return 'hidden\\0alias'"));
            lua_rawseti(L,1,1);
        }
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_pushnil(L);
        assert(lua_next(L,1));
        ledger->reject=1;
        assert(lua_tostring(L,as_key ? -2 : -1)==exported);
        ledger->reject=0;
        lua_settop(L,0);
        lua_gc(L,LUA_GCCOLLECT);
    }
}

static void standard_descriptors(lua_State *L) {
    const char *names[]={"stdin","stdout","stderr"};
    const char *keys[]={"_IO_input","_IO_output"};
    FILE *channels[]={stdin,stdout,stderr};
    assert(!lua_gettop(L));
    assert(luaopen_io(L)==1);
    for (int i=0;i<3;i++) {
        assert(lua_getfield(L,1,names[i])==LUA_TUSERDATA);
        assert(lua_rawlen(L,-1)==sizeof(luaL_Stream));
        luaL_Stream *stream=luaL_checkudata(L,-1,LUA_FILEHANDLE);
        assert(stream && stream->f==channels[i] && stream->closef);
        assert(lua_topointer(L,-1)==stream);
        if (i<2) {
            assert(lua_getfield(L,LUA_REGISTRYINDEX,keys[i])==LUA_TUSERDATA);
            assert(lua_rawequal(L,-1,-2));
            lua_pop(L,1);
        }
        lua_pushcfunction(L,stream->closef);
        lua_pushvalue(L,-2);
        lua_call(L,1,2);
        assert(lua_isnil(L,-2) && !strcmp(lua_tostring(L,-1),"cannot close standard file"));
        lua_pop(L,3);
    }
    assert(luaopen_io(L)==1);
    for (int i=0;i<3;i++) {
        lua_getfield(L,1,names[i]);
        lua_getfield(L,2,names[i]);
        assert(!lua_rawequal(L,-1,-2));
        lua_pop(L,2);
    }
    lua_setglobal(L,"second");
    lua_setglobal(L,"first");
    luaL_openselectedlibs(L,LUA_GLIBK,0);
    assert(!luaL_dostring(L,
        "assert(first.input()==second.stdin and first.output()==second.stdout);"
        "assert(first.output(first.stderr)==first.stderr);"
        "assert(second.write('')==first.stderr and second.type(first.stdout)=='file');"
        "assert(second.input(first.stdin)==first.stdin)"));
    lua_getglobal(L,"first");
    lua_getfield(L,-1,"stderr");
    lua_getfield(L,LUA_REGISTRYINDEX,"_IO_output");
    assert(lua_rawequal(L,-1,-2));
    lua_settop(L,0);
}

static void read_quotas(lua_State *L,Ledger *ledger) {
    for (int mode=0; mode<3; ++mode) {
        assert(!luaL_dostring(L,
            "input=first.tmpfile(); input:write('abcdefghijklmnopqrstuvwxyz0123456789ABCDEF!'); "
            "input:seek('set'); first.input(input); line=input:lines(42,1)"));
        const char *script=mode==0 ? "return input:read(42,1)" :
                           mode==1 ? "return first.read(42,1)" : "return line()";
        assert(!luaL_loadstring(L,script));
        lua_pushvalue(L,1);
        ledger->reject_tag=LUA_TSTRING;
        int status=lua_pcall(L,0,2,0);
        ledger->reject_tag=0;
        assert(status==LUA_ERRMEM);
        lua_pop(L,1);
        assert(!luaL_dostring(L,"assert(input:seek()==42); input:seek('set')"));
        lua_call(L,0,2);
        ledger->reject_tag=LUA_TSTRING;
        size_t len;
        assert(lua_tolstring(L,1,&len) && len==42);
        assert(!strcmp(lua_tostring(L,2),"!"));
        ledger->reject_tag=0;
        lua_settop(L,0);
        assert(!luaL_dostring(L,"assert(input:close()); first.input(first.stdin)"));
    }
}

static void open_quotas(lua_State *L,Ledger *ledger) {
    luaL_openselectedlibs(L,LUA_OSLIBK,0);
    assert(!luaL_dostring(L,"path=os.tmpname(); local f=assert(first.open(path,'w')); "
                          "f:write('preserved'); assert(f:close())"));
    const char *scripts[]={
        "return first.open(path,'w')",
        "return first.open(path,'invalid')",
        "return first.open(path..'.absent','r')"
    };
    for (size_t i=0;i<sizeof(scripts)/sizeof(*scripts);i++) {
        assert(!luaL_loadstring(L,scripts[i]));
        ledger->reject_tag=LUA_TUSERDATA;
        int status=lua_pcall(L,0,1,0);
        ledger->reject_tag=0;
        assert(status==LUA_ERRMEM);
        lua_pop(L,1);
    }
    assert(!luaL_dostring(L,"local f=assert(first.open(path,'r')); local data=f:read('a'); "
                          "f:close(); assert(os.remove(path)); assert(data=='preserved')"));
}

static void read_buffer_quotas(lua_State *L,Ledger *ledger) {
    char data[2*LUAL_BUFFERSIZE];
    for (size_t i=0;i<sizeof(data);++i) data[i]=(char)(i%127);
    lua_pushlstring(L,data,sizeof(data));
    lua_setglobal(L,"block");
    assert(!luaL_dostring(L,"input=first.tmpfile(); input:write(block); block=nil"));
    assert(!luaL_loadstring(L,"return input:read(...)"));
    for (int mode=0;mode<4;mode++) {
        assert(!luaL_dostring(L,"assert(input:seek('set')==0)"));
        lua_pushvalue(L,1);
        lua_pushinteger(L,sizeof(data));
        if (mode==0) ledger->reject_tag=LUA_TUSERDATA;
        if (mode==1) ledger->deny_part=sizeof(data)+1;
        if (mode==2) ledger->reject_tag=LUA_TSTRING;
        int status=lua_pcall(L,1,1,0);
        ledger->deny_part=ledger->reject_tag=0;
        assert(status==(mode==3 ? LUA_OK : LUA_ERRMEM));
        assert(!luaL_dostring(L,"return input:seek()"));
        assert(lua_tointeger(L,-1)==(mode<2 ? 0 : (lua_Integer)sizeof(data)));
        lua_pop(L,1);
        if (mode==3) {
            assert(ledger->buffers==1);
            ledger->reject=1;
            size_t size;
            const char *bytes=lua_tolstring(L,2,&size);
            assert(bytes && size==sizeof(data) && !memcmp(bytes,data,size));
            ledger->reject=0;
            lua_gc(L,LUA_GCCOLLECT);
            assert(lua_tostring(L,2)==bytes && ledger->buffers==1);
        }
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!ledger->buffers);
    }
    lua_pop(L,1);
    assert(!luaL_dostring(L,"assert(input:close())"));
}

/* Iterators expose the same callable C closure even on output streams.
 * A later invalid format is reached only after a successful read. */
static void line_closures(lua_State *L, Ledger *ledger, FILE *file) {
    char data[156];
    for (size_t i=0;i<3;i++) memset(data+i*52,(int)('a'+i),52);
    assert(fwrite(data,1,sizeof(data),file)==sizeof(data));
    assert(!fseek(file,0,SEEK_SET));
    lua_getfield(L,2,"read");
    lua_pushvalue(L,2);
    lua_pushinteger(L,1);
    lua_pushliteral(L,"?");
    assert(lua_pcall(L,3,2,0)==LUA_ERRRUN && ftell(file)==1);
    lua_pop(L,1);
    assert(!fseek(file,0,SEEK_SET));
    lua_CFunction next=NULL;
    for (int stream=0;stream<3;stream++) {
        if (stream) lua_getfield(L,1,stream==1?"stdout":"stderr");
        int handle=lua_gettop(L);
        for (int trial=0;trial<2;trial++) {
            lua_getfield(L,handle,"lines");
            lua_pushvalue(L,handle);
            lua_pushinteger(L,52);
            ledger->reject_tag=trial?0:LUA_TFUNCTION;
            int status=lua_pcall(L,2,1,0);
            ledger->reject_tag=0;
            if (!trial) {
                assert(status==LUA_ERRMEM);
                lua_pop(L,1);
            }
            else assert(status==LUA_OK);
        }
        int iterator=handle+1;
        assert(lua_iscfunction(L,iterator));
        if (!stream) next=lua_tocfunction(L,iterator);
        assert(next && next==lua_tocfunction(L,iterator));
        assert(lua_getupvalue(L,iterator,1) && lua_rawequal(L,handle,-1));
        assert(lua_getupvalue(L,iterator,2) && lua_tointeger(L,-1)==1);
        assert(lua_getupvalue(L,iterator,3) && !lua_toboolean(L,-1));
        assert(lua_getupvalue(L,iterator,4) && lua_tointeger(L,-1)==52);
        if (!stream) lua_pushcclosure(L,next,4);
        else lua_pop(L,6);
    }
    lua_pushvalue(L,3);
    lua_call(L,0,1);
    assert(lua_rawlen(L,-1)==52);
    lua_pop(L,1);
    lua_pushvalue(L,4);
    lua_call(L,0,1);
    ledger->reject=1;
    size_t len;
    const char *chunk=lua_tolstring(L,-1,&len);
    assert(chunk && len==52 && !memcmp(chunk,data+52,len));
    ledger->reject=0;
    lua_pop(L,1);
    lua_pushinteger(L,1);
    assert(lua_setupvalue(L,4,4));
    lua_call(L,0,1);
    assert(!strcmp(lua_tostring(L,-1),"c"));
    lua_pop(L,1);
    lua_pushvalue(L,3);
    lua_call(L,0,1);
    assert(lua_rawlen(L,-1)==51);
    lua_pop(L,1);
    lua_call(L,0,LUA_MULTRET);
    assert(lua_gettop(L)==2);
    lua_getfield(L,2,"read");
    lua_pushvalue(L,2);
    lua_pushinteger(L,1);
    lua_pushliteral(L,"?");
    assert(lua_pcall(L,3,1,0)==LUA_OK && lua_isnil(L,3));
    lua_pop(L,1);
}

static void *chunk_allocator(void *ud,void *ptr,size_t old,size_t size) {
    Ledger *ledger=ud;
    if (ptr && old==2049 && size==3073 && ledger->deny_part==size) {
        ledger->denied=size;
        return NULL;
    }
    return tracked_alloc(ud,ptr,old,size);
}

static void chunk_quotas(lua_State *L,Ledger *ledger) {
    char data[3600];
    memset(data,'v',sizeof(data));
    data[3000]=0;
    lua_pushlstring(L,data,sizeof(data));
    lua_setglobal(L,"block");
    assert(!luaL_dostring(L,
        "input=first.tmpfile(); input:write(block); block=nil; lines=input:lines()"));
    const char *scripts[]={"return input:read('a')","return lines()"};
    for (int script=0;script<2;++script) {
        assert(!luaL_loadstring(L,scripts[script]));
        for (int mode=0;mode<3;++mode) {
            assert(!luaL_dostring(L,"input:seek('set')"));
            lua_pushvalue(L,1);
            ledger->denied=0;
            if (!mode) ledger->reject_tag=LUA_TUSERDATA;
            if (mode==1) ledger->deny_part=3073;
            lua_setallocf(L,chunk_allocator,ledger);
            int status=lua_pcall(L,0,1,0);
            lua_setallocf(L,tracked_alloc,ledger);
            ledger->deny_part=ledger->reject_tag=0;
            assert(status==(mode==2 ? LUA_OK : LUA_ERRMEM));
            if (mode==1) assert(ledger->denied==3073);
            assert(!luaL_dostring(L,"return input:seek()"));
            assert(lua_tointeger(L,-1)==(mode==2 ? 3600 : mode==1 ? 2048 : 1024));
            lua_pop(L,1);
            if (mode==2) {
                ledger->reject=1;
                size_t len;
                const char *text=lua_tolstring(L,2,&len);
                assert(text && len==sizeof(data) && !memcmp(text,data,len));
                ledger->reject=0;
            }
            lua_pop(L,1);
            lua_gc(L,LUA_GCCOLLECT);
            lua_gc(L,LUA_GCCOLLECT);
            assert(!ledger->buffers);
        }
        lua_pop(L,1);
    }
    assert(!luaL_dostring(L,"assert(input:close())"));
}

static void io_quotas(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    lua_pushcfunction(L,luaopen_io);
    ledger.reject_tag=LUA_TUSERDATA;
    int status=lua_pcall(L,0,1,0);
    ledger.reject_tag=0;
    assert(status==LUA_ERRMEM);
    lua_pop(L,1);
    standard_descriptors(L);
    read_quotas(L,&ledger);
    open_quotas(L,&ledger);
    read_buffer_quotas(L,&ledger);
    chunk_quotas(L,&ledger);
    lua_getglobal(L,"first");
    lua_getfield(L,1,"tmpfile");
    ledger.reject_tag=LUA_TUSERDATA;
    status=lua_pcall(L,0,1,0);
    ledger.reject_tag=0;
    assert(status==LUA_ERRMEM);
    lua_pop(L,1);
    lua_getfield(L,1,"tmpfile");
    assert(lua_pcall(L,0,1,0)==LUA_OK);
    luaL_Stream *stream=luaL_checkudata(L,-1,LUA_FILEHANDLE);
    assert(stream && stream->f && stream->closef);
    line_closures(L,&ledger,stream->f);
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
    lua_gc(L,LUA_GCCOLLECT);
    lua_close(L);
    assert(!ledger.live);
}

static void prototype_aliases(lua_State *L, Ledger *ledger) {
    for (int binary=0; binary<=1; ++binary) {
        assert(!luaL_loadstring(L,"return function() return 'nested\\0constant' end"));
        if (binary) {
            ConstructorChunk chunk={0};
            assert(!lua_dump(L,save_constructor,&chunk,1));
            lua_pop(L,1);
            assert(!luaL_loadbufferx(L,chunk.bytes,chunk.used,"=alias","b"));
        }
        const char *original=lua_pushlstring(L,"nested\0constant",15);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_call(L,0,1);
        lua_call(L,0,1);
        ledger->reject=1;
        size_t len;
        assert(lua_tolstring(L,1,&len)==original && len==15);
        ledger->reject=0;
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
    }
}

static void exported_counts(lua_State *L) {
    lua_gc(L,LUA_GCCOLLECT);
    lua_gc(L,LUA_GCSTOP);
    lua_createtable(L,2,0);
    char data[41];
    memset(data,'q',sizeof(data));
    data[11]=0;
    size_t start=reported_bytes(L);
    for (int n=40; n<=41; ++n) {
        size_t before=reported_bytes(L);
        const char *first=lua_pushlstring(L,data,(size_t)n);
        size_t cost=(size_t)n+(n==40 ? 25 : 33);
        assert(reported_bytes(L)==before+cost);
        lua_pushvalue(L,-1);
        lua_rawseti(L,1,n-39);
        assert(reported_bytes(L)==before+cost);
        const char *second=lua_pushlstring(L,data,(size_t)n);
        assert((first==second)==(n==40));
        lua_pop(L,2);
        assert(reported_bytes(L)==before+(n==40 ? cost : cost*2));
        lua_gc(L,LUA_GCCOLLECT);
        assert(reported_bytes(L)==before+cost);
    }
    lua_pushnil(L);
    lua_rawseti(L,1,1);
    lua_pushnil(L);
    lua_rawseti(L,1,2);
    lua_gc(L,LUA_GCCOLLECT);
    assert(reported_bytes(L)==start);
    lua_pop(L,1);
    lua_gc(L,LUA_GCRESTART);
}

static void stack_counts(lua_State *L, Ledger *ledger) {
    if (sizeof(void *)!=8 || LUA_EXTRASPACE!=8) return;
    lua_gc(L,LUA_GCSTOP);
    size_t start=reported_bytes(L);
    lua_State *t=lua_newthread(L);
    assert(reported_bytes(L)==start+936);
    if (ledger) {
        ledger->fail_growth_once=1;
        assert(!lua_checkstack(t,4096));
        assert(reported_bytes(L)==start+936);
    }
    assert(lua_checkstack(t,4096));
    assert(reported_bytes(t)==start+65848);
    assert(lua_checkstack(t,4095));
    assert(reported_bytes(L)==start+65848);
    assert(lua_closethread(t,L)==LUA_OK);
    assert(reported_bytes(L)==start+632);
    lua_pop(L,1);
    lua_gc(L,LUA_GCCOLLECT);
    assert(reported_bytes(L)==start);
    lua_gc(L,LUA_GCRESTART);
}

static int create_named_metatable(lua_State *L) {
    assert(luaL_newmetatable(L,"ledger.widget"));
    return 1;
}

static void metatable_capacity(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    if (sizeof(void *)==8) {
        lua_pushcfunction(L,create_named_metatable);
        ledger.deny_part=2*24;
        int status=lua_pcall(L,0,1,0);
        ledger.deny_part=0;
        assert(status==LUA_ERRMEM && ledger.denied==2*24);
        lua_pop(L,1);
        assert(luaL_getmetatable(L,"ledger.widget")==LUA_TNIL);
        lua_pop(L,1);
    }
    assert(luaL_newmetatable(L,"ledger.widget"));
    assert(lua_getfield(L,1,"__name")==LUA_TSTRING);
    assert(!strcmp(lua_tostring(L,-1),"ledger.widget"));
    lua_pop(L,1);
    /* __name occupies the first entry. A second raw field must fit
     * without another reservation or a second registry insertion. */
    lua_pushliteral(L,"marker");
    lua_pushinteger(L,7);
    ledger.reject=1;
    lua_rawset(L,1);
    assert(!luaL_newmetatable(L,"ledger.widget"));
    ledger.reject=0;
    assert(lua_rawequal(L,1,2));
    assert(lua_getfield(L,2,"marker")==LUA_TNUMBER && lua_tointeger(L,-1)==7);
    lua_close(L);
    assert(!ledger.live);
}

static int require_literal(lua_State *L) {
    lua_pushliteral(L,"require");
    return 1;
}

static int sparse_closure(lua_State *L) {
    int n=(int)lua_tointeger(L,1);
    assert(lua_checkstack(L,n));
    for (int i=1;i<n;++i) lua_pushnil(L);
    lua_pushinteger(L,91);
    lua_pushcclosure(L,require_literal,n);
    return 1;
}

static void closure_quotas(void) {
    for (size_t i=0;i<=5;++i) {
        Ledger ledger={0};
        lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
        assert(L);
        lua_pushcfunction(L,luaopen_package);
        /* Four searchers and require. Deny each one, including the retry. */
        ledger.deny_function=i;
        assert(lua_pcall(L,0,1,0)==(i ? LUA_ERRMEM : LUA_OK));
        ledger.deny_function=0;
        assert(ledger.function_denials==(i ? 2u : 0u));
        assert(ledger.function_bytes==48 && ledger.functions==(i ? i-1 : 5));
        lua_pop(L,1);
        assert(lua_getfield(L,LUA_REGISTRYINDEX,"_CLIBS")==LUA_TTABLE);
        lua_pop(L,1);
        lua_gc(L,LUA_GCCOLLECT);
        lua_gc(L,LUA_GCCOLLECT);
        assert(ledger.functions==(i ? 0u : 5u));
        /* Only a successful export roots the short global key. */
        lua_pushcfunction(L,require_literal);
        ledger.reject_tag=LUA_TSTRING;
        assert(lua_pcall(L,0,1,0)==(i ? LUA_ERRMEM : LUA_OK));
        ledger.reject_tag=0;
        lua_pop(L,1);
        lua_pushnil(L);
        lua_setglobal(L,"require");
        lua_gc(L,LUA_GCCOLLECT);
        lua_gc(L,LUA_GCCOLLECT);
        assert(!ledger.functions);
        lua_close(L);
        assert(!ledger.live);
    }
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    for (int n=1;n<=255;n=2*n+1) {
        for (int deny=1;deny>=0;--deny) {
            ledger.deny_function=(size_t)deny;
            ledger.function_denials=0;
            lua_pushcfunction(L,sparse_closure);
            lua_pushinteger(L,n);
            assert(lua_pcall(L,1,1,0)==(deny ? LUA_ERRMEM : LUA_OK));
            ledger.deny_function=0;
            assert(ledger.function_denials==(deny ? 2u : 0u));
            assert(ledger.function_bytes==32+16*(size_t)n);
            if (!deny) {
                assert(lua_getupvalue(L,-1,n) && lua_tointeger(L,-1)==91);
                lua_pop(L,1);
                if (n>1) {
                    assert(lua_getupvalue(L,-1,n-1) && lua_isnil(L,-1));
                    lua_pop(L,1);
                }
            }
            lua_pop(L,1);
            lua_gc(L,LUA_GCCOLLECT);
            assert(!ledger.functions);
        }
    }
    lua_close(L);
    assert(!ledger.live);
}

static void package_reentry(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_LOADLIBK|LUA_DBLIBK,0);
    assert(lua_getglobal(L,"require")==LUA_TFUNCTION);
    lua_CFunction entry=lua_tocfunction(L,-1);
    assert(entry && lua_getupvalue(L,-1,1));
    lua_pushcclosure(L,entry,1);
    lua_setglobal(L,"rebuilt");
    lua_pop(L,1);
    /* A cache miss can replace the package cell before the search starts. */
    assert(luaL_dostring(L,
        "for _,f in ipairs{require,rebuilt} do "
        "local first={searchers={function(k) return function() return 'a'..k end end}}; "
        "local second={searchers={function(k) return function() return 'b'..k end end}}; "
        "assert(debug.setupvalue(f,1,first)); "
        "local weak=setmetatable({first},{__mode='v'}); first=nil; "
        "local changes=0; package.loaded.new=nil; "
        "setmetatable(package.loaded,{__index=function(t,k) "
        "changes=changes+1; assert(debug.setupvalue(f,1,second)); "
        "collectgarbage(); collectgarbage(); assert(weak[1]==nil) end}); "
        "assert(f('new')=='bnew' and changes==1); "
        "setmetatable(package.loaded,nil) end"
    )==LUA_OK);
    lua_close(L);
}

/* The placeholder is a real luaL_Buffer during a search, including when
 * the C searcher invokes another require on the same or a child thread. */
static int inspect_search(lua_State *L) {
    lua_Debug ar;
    assert(lua_getstack(L,1,&ar));
    assert(!strcmp(lua_getlocal(L,&ar,4),"(C temporary)"));
    assert(lua_islightuserdata(L,-1));
    luaL_Buffer *msg=lua_touserdata(L,-1);
    assert(msg && msg->L==L && msg->b==msg->init.b && msg->size==LUAL_BUFFERSIZE);
    const char *k=luaL_checkstring(L,1);
    if (!strcmp(k,"inner")) {
        assert(msg->n==2 && !memcmp(msg->b,"\n\t",2));
        lua_pushlightuserdata(L,msg);
        lua_setglobal(L,"inner_marker");
    } else {
        assert(msg->n==9 && !memcmp(msg->b,"\n\tfirst\n\t",9));
        lua_getglobal(L,"require");
        lua_pushliteral(L,"inner");
        lua_call(L,1,1);
        assert(lua_tointeger(L,-1)==123);
        assert(lua_getglobal(L,"inner_marker")==LUA_TLIGHTUSERDATA);
        assert(lua_touserdata(L,-1)!=msg && msg->n==9 && !memcmp(msg->b,"\n\tfirst\n\t",9));
    }
    lua_getglobal(L,"module_loader");
    return 1;
}

static void package_frames(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    luaL_openlibs(L);
    lua_pushcfunction(L,inspect_search);
    lua_setglobal(L,"inspect_search");
    assert(luaL_dostring(L,
        "function module_loader() return 123 end; "
        "package.searchers={function(k) if k~='inner' then return 'first' end end, inspect_search}; "
        "assert(coroutine.wrap(function() return require('outer') end)()==123); "
        "local long=string.rep('!',1400); "
        "package.searchers={function() return long end,function(k) "
        "local n,v=debug.getlocal(2,4); assert(n=='(C temporary)' and type(v)=='userdata'); "
        "assert(getmetatable(v)==debug.getregistry()['_UBOX*']); "
        "saved_box=v; collectgarbage(); if k=='ok' then return module_loader end end}; "
        "assert(require('ok')==123); "
        "local ok,err=pcall(require,'missing'); "
        "assert(not ok and err==[[module 'missing' not found:]]..'\\n\\t'..long); "
        "saved_box=nil; collectgarbage(); collectgarbage()"
    )==LUA_OK);
    lua_settop(L,0);
    lua_getglobal(L,"require");
    lua_pushliteral(L,"denied");
    ledger.reject_tag=LUA_TUSERDATA;
    int status=lua_pcall(L,1,1,0);
    ledger.reject_tag=0;
    assert(status==LUA_ERRMEM && lua_gettop(L)==1);
    lua_pop(L,1);
    lua_getglobal(L,"require");
    lua_pushliteral(L,"payload");
    ledger.deny_part=LUAL_BUFFERSIZE+LUAL_BUFFERSIZE/2;
    status=lua_pcall(L,1,1,0);
    assert(ledger.denied==ledger.deny_part);
    ledger.deny_part=0;
    assert(status==LUA_ERRMEM && lua_gettop(L)==1);
    lua_pop(L,1);
    assert(luaL_dostring(L,"package.loaded.ok=nil; assert(require('ok')==123)")==LUA_OK);
    lua_close(L);
    assert(!ledger.live);
}

/* The pinned reference compiler evaluates ll_searchpath's last
 * argument first. Successful numeric conversions survive a later error. */
static void package_arguments(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    for (int search=0;search<=1;search++) {
        for (int present=0;present<=1;present++) {
            lua_State *T=lua_newthread(L);
            assert(lua_getglobal(T,"package")==LUA_TTABLE);
            assert(lua_getfield(T,-1,search ? "searchpath" : "loadlib")==LUA_TFUNCTION);
            lua_remove(T,-2);
            if (present) {
                lua_pushboolean(T,0);
                lua_pushinteger(T,123);
                lua_pushinteger(T,5);
                lua_pushinteger(T,7);
            }
            int n=0;
            assert(lua_resume(T,L,present ? 4 : 0,&n)==LUA_ERRRUN);
            assert(n==(present ? 8 : 4) && lua_gettop(T)==n && lua_rawequal(T,-1,-2));
            assert(!strcmp(lua_tostring(T,-3),search ? "package.searchpath" : "package.loadlib"));
            assert(strstr(lua_tostring(T,-1),search && !present ? "#2" : "#1"));
            if (present) {
                assert(lua_isboolean(T,1));
                for (int i=2;i<=4;i++) assert(lua_type(T,i)==(search ? LUA_TSTRING : LUA_TNUMBER));
            }
            lua_pop(L,1);
        }
    }
    lua_close(L);
}

/* An unprotected throw in a searcher or loader leaves both its Lua
 * activation and require's mutable C temporaries live until reset. */
static void package_nested_failure(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "package.searchers={function(k) if k=='search' then error('x',0) end; "
        "return function(name,info) "
        "local kept={42}; assert(name=='loader' and info[1]==19); "
        "local ok=pcall(error,'caught',0); assert(not ok); error('x',0) end,{19} end}; "
        "local co=coroutine.create(require); local ok,why=coroutine.resume(co,'loader'); "
        "assert(not ok and why=='x'); collectgarbage(); "
        "assert(debug.getinfo(co,2,'f').func==require); "
        "local label,info=debug.getlocal(co,2,5); assert(label=='(C temporary)' and info[1]==19); "
        "local n,v=debug.getlocal(co,1,3); assert(n=='kept' and v[1]==42); "
        "assert(debug.setlocal(co,2,5,{37})==label); collectgarbage(); "
        "assert(select(2,debug.getlocal(co,2,5))[1]==37); "
        "local closed,err=coroutine.close(co); assert(not closed and err=='x'); "
        "assert(debug.getinfo(co,2)==nil); "
        "package.searchers={function() local ok=pcall(error,'caught'); "
        "assert(not ok); return function() return 123 end end}; "
        "assert(coroutine.wrap(require)('ok')==123); "
        "package.searchers={function() error('x',0) end}"
    )==LUA_OK);
    for (int level=0;level<2;level++) {
        if (level) assert(luaL_dostring(L,"package.searchers={function() error('x') end}")==LUA_OK);
        lua_State *T=lua_newthread(L);
        lua_getglobal(T,"require");
        lua_pushliteral(T,"search");
        int n=0;
        assert(lua_resume(T,L,1,&n)==LUA_ERRRUN);
        assert(n==2+level && n==lua_gettop(T) && lua_rawequal(T,-1,-2));
        assert(!strcmp(lua_tostring(T,1),"x"));
        lua_Debug ar;
        assert(lua_getstack(T,2,&ar));
        assert(!strcmp(lua_getlocal(T,&ar,1),"(C temporary)"));
        assert(!strcmp(lua_tostring(T,-1),"search"));
        lua_pop(T,1);
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_pop(L,1);
    }
    lua_close(L);
}

/* A promoted search buffer is a to-be-closed slot belonging to
 * require. Unprotected errors leave it live until the caller resets. */
static void package_buffer_failure(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "local released,observed=0,nil; local reason=string.rep('!',1400); "
        "local function watch(name) "
        "local _,box=debug.getlocal(2,4); local mt=getmetatable(box); "
        "assert(mt==debug.getregistry()['_UBOX*']); local old=mt.__close; "
        "mt.__close=function(obj,err) if obj==box then "
        "released=released+1; observed=err; mt.__close=old end; return old(obj,err) end; "
        "if name=='search' then error('x',0) end; return function() error('x',0) end end; "
        "package.searchers={function() return reason end,watch}; "
        "for _,name in ipairs({'search','loader'}) do "
        "local co=coroutine.create(require); local ok,err=coroutine.resume(co,name); "
        "assert(not ok and err=='x'); collectgarbage(); assert(released==0); "
        "local closed,why=coroutine.close(co); assert(not closed and why=='x'); "
        "assert(released==1 and observed=='x'); released=0; observed=nil end; "
        "local ok,why=pcall(require,'caught'); "
        "assert(not ok and why=='x' and released==1 and observed=='x'); "
        "package.searchers[2]=function() return function() error('x',0) end end; "
        "local co=coroutine.create(require); local ok=coroutine.resume(co,'redirected'); "
        "assert(not ok); local updates=0; local weak=setmetatable({},{__mode='v'}); "
        "local replacement=setmetatable({7},{__close=function(obj,e) "
        "assert(obj[1]==7 and e=='x'); updates=updates+1 end}); "
        "weak[1]=replacement; assert(debug.setlocal(co,2,4,replacement)=='(C temporary)'); "
        "replacement=nil; collectgarbage(); collectgarbage(); assert(weak[1][1]==7); "
        "local closed,err=coroutine.close(co); assert(not closed and err=='x' and updates==1); "
        "collectgarbage(); collectgarbage(); assert(weak[1]==nil)"
    )==LUA_OK);
    assert(luaL_dostring(L,
        "local reason=string.rep('!',1400); local boxes={}; local order=''; "
        "local function search(name) local _,v=debug.getlocal(2,4); boxes[v]=name; "
        "if name=='outer' then local mt=getmetatable(v); local old=mt.__close; "
        "mt.__close=function(obj,e) old(obj,e); if boxes[obj] then "
        "order=order..boxes[obj]..e; if boxes[obj]=='inner' then error('y',0) end end end; "
        "return function() local x=require('inner'); return x end end; "
        "return function() error('x',0) end end; "
        "package.searchers={function() return reason end,search}; "
        "local co=coroutine.create(require); local ok,err=coroutine.resume(co,'outer'); "
        "assert(not ok and err=='x' and order==''); collectgarbage(); "
        "local closed,e=coroutine.close(co); "
        "assert(not closed and e=='y' and order=='innerxoutery')"
    )==LUA_OK);
    lua_close(L);
}

static int failing_native_entry(lua_State *L) {
    assert(lua_getglobal(L,"native_marker")==LUA_TTABLE);
    lua_toclose(L,-1);
    lua_pushinteger(L,57);
    lua_pushliteral(L,"native error");
    return lua_error(L);
}

static void native_comparison_failure(void) {
    for (int maximum=0;maximum<2;maximum++) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openlibs(L);
        lua_pushcfunction(L,failing_native_entry);
        lua_setglobal(L,"fail");
        lua_State *T=lua_newthread(L);
        assert(luaL_dostring(T,
            "order=''; native_marker=setmetatable({},{__close=function(_,e) "
            "assert(e=='native error'); order=order..'x' end}); "
            "local mt={__lt=fail}; a=setmetatable({},mt); b=setmetatable({},mt); "
            "return math.min,math.max,a,b"
        )==LUA_OK);
        lua_remove(T,maximum ? 1 : 2);
        int n=0;
        assert(lua_resume(T,L,2,&n)==LUA_ERRRUN);
        assert(n==6 && n==lua_gettop(T) && lua_rawequal(T,-1,-2));
        assert(lua_istable(T,3) && lua_tointeger(T,4)==57);
        assert(!strcmp(lua_tostring(T,-1),"native error"));
        lua_gc(L,LUA_GCCOLLECT);
        lua_Debug ar;
        assert(lua_getstack(T,0,&ar) && lua_getinfo(T,"f",&ar));
        assert(lua_tocfunction(T,-1)==failing_native_entry);
        lua_pop(T,1);
        assert(lua_getstack(T,1,&ar));
        for (int i=1;i<=2;i++) {
            assert(!strcmp(lua_getlocal(T,&ar,i),"(C temporary)"));
            assert(lua_rawequal(T,-1,maximum ? i : 3-i));
            lua_pop(T,1);
        }
        assert(luaL_dostring(L,"assert(order=='')")==LUA_OK);
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        assert(luaL_dostring(L,
            "assert(order=='x'); local ok,e=pcall(math.min,a,b); "
            "assert(not ok and e=='native error' and order=='xx')"
        )==LUA_OK);
        lua_close(L);
    }
}

/* If the second pair has no ordering metamethod, the primitive itself
 * owns the error and exposes any writes made during the first pair. */
static void edited_comparison_failure(void) {
    for (int maximum=0;maximum<2;maximum++) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openlibs(L);
        lua_State *T=lua_newthread(L);
        assert(luaL_dostring(T,
            "calls=0; local mt={__lt=function() calls=calls+1; "
            "assert(debug.setlocal(2,2,false)); assert(debug.setlocal(2,3,9)); "
            "collectgarbage(); return true,false end}; "
            "return math.min,math.max,setmetatable({},mt),{},{}"
        )==LUA_OK);
        lua_remove(T,maximum ? 1 : 2);
        int n=0;
        assert(lua_resume(T,L,3,&n)==LUA_ERRRUN);
        assert(n==5 && lua_gettop(T)==5 && lua_rawequal(T,4,5));
        assert(lua_istable(T,1) && lua_isboolean(T,2) && !lua_toboolean(T,2));
        assert(lua_isinteger(T,3) && lua_tointeger(T,3)==9);
        const char *expected=maximum ? "attempt to compare boolean with number"
                                     : "attempt to compare number with boolean";
        assert(!strcmp(lua_tostring(T,5),expected));
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        assert(luaL_dostring(L,"assert(calls==1)")==LUA_OK);
        lua_close(L);
    }
}

/* A later invalid field leaves the earlier bytes in a closeable box.
 * The direct resume exposes the marker while pcall closes it immediately. */
static void format_callback_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local prefix=string.rep('P',905)\n"
        "local large=string.rep('Y',1100)\n"
        "local mt=assert(debug.getregistry()['_UBOX*'])\n"
        "local old=mt.__close\n"
        "local seen,order,token={},'',{}\n"
        "mt.__close=function(box,e)\n"
        " if box==seen.inner then order=order..'i'\n"
        " elseif box==seen.outer then order=order..'o'\n"
        " elseif box==seen.redirect then order=order..'x'\n"
        " else error('unknown box') end\n"
        " old(box,e)\n"
        "end\n"
        "local function observe(level)\n"
        " local tag,box=debug.getlocal(level,3)\n"
        " assert(tag=='(C temporary)' and getmetatable(box)==mt)\n"
        " return box\n"
        "end\n"
        "local inner=setmetatable({},{__tostring=function()\n"
        " seen.inner=observe(3)\n"
        " assert(seen.inner~=seen.outer)\n"
        " collectgarbage()\n"
        " return 'nested'\n"
        "end})\n"
        "local outer=setmetatable({},{__tostring=function()\n"
        " seen.outer=observe(3)\n"
        " assert(string.format(prefix..'%s',inner)==prefix..'nested')\n"
        " assert(observe(3)==seen.outer)\n"
        " collectgarbage()\n"
        " return large\n"
        "end})\n"
        "assert(string.format(prefix..'%s',outer)==prefix..large and order=='io')\n"
        "local redirected=setmetatable({},{__tostring=function()\n"
        " seen.redirect=observe(3)\n"
        " local next=setmetatable({},{__close=function(_,e)\n"
        "  assert(e==token); order=order..'r'\n"
        " end})\n"
        " assert(debug.setlocal(2,3,next)=='(C temporary)')\n"
        " collectgarbage()\n"
        " error(token,0)\n"
        "end})\n"
        "local ok,e=pcall(string.format,prefix..'%s',redirected)\n"
        "mt.__close=old\n"
        "assert(not ok and e==token and order=='ior')\n"
        "collectgarbage()\n"));
    lua_close(L);
}

static void partial_format_close(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local text=string.rep('X',1100)\n"
        "local mt=debug.getregistry()['_UBOX*']\n"
        "local old=mt.__close\n"
        "local count,last=0,nil\n"
        "mt.__close=function(box,e)\n"
        " count=count+1; last=e; old(box,e)\n"
        "end\n"
        "local token,side={},0\n"
        "local obj=setmetatable({},{__tostring=function()\n"
        " side=side+1\n"
        " error(token,0)\n"
        "end})\n"
        "local function check(n,item,box,...)\n"
        " local before=count\n"
        " local fmt=text:sub(1,n)..item\n"
        " local ok,e=pcall(string.format,fmt,...)\n"
        " assert(not ok and count==before+box,item..' '..n)\n"
        " if box>0 then assert(e==last,item) end\n"
        " return e\n"
        "end\n"
        "check(904,'%d',0)\n"
        "check(905,'%d',1)\n"
        "check(904,'%!',0,1)\n"
        "check(905,'%!',1,1)\n"
        "check(606,'%f',0,{})\n"
        "check(607,'%f',1,{})\n"
        "check(1100,'%q',1,{})\n"
        "check(905,'%.2s',1,'a\\0b')\n"
        "assert(check(905,'%s',1,obj)==token and side==1)\n"
        "collectgarbage(); collectgarbage()\n"
        "assert(count==6 and side==1)\n"
        "mt.__close=old\n"));
    lua_close(L);
}

static void partial_substitution_close(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local base=string.rep('K',1025)\n"
        "local mt=debug.getregistry()['_UBOX*']\n"
        "local old=mt.__close\n"
        "local calls,last=0\n"
        "mt.__close=function(box,e)\n"
        " assert(getmetatable(box)==mt)\n"
        " calls,last=calls+1,e\n"
        " old(box,e)\n"
        "end\n"
        "local function bad(n,r,delta)\n"
        " local text=base:sub(1,n)..'a'\n"
        " local before=calls\n"
        " local ok,e=pcall(string.gsub,text,'a',r)\n"
        " assert(not ok and type(e)=='string')\n"
        " assert(calls==before+delta)\n"
        " if delta>0 then assert(last==e) end\n"
        "end\n"
        "bad(1024,'%',0)\n"
        "bad(1025,'%',1)\n"
        "bad(1024,'V%',1)\n"
        "bad(1025,{a=true},1)\n"
        "local entered=0\n"
        "bad(1025,function() entered=entered+1 return {} end,1)\n"
        "assert(entered==1)\n"
        "mt.__close=old\n"
    ));
    lua_close(L);
}

static void live_substitution_close(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local base=string.rep('X',1025)\n"
        "local grow=string.rep('Y',1900)\n"
        "local subject=base..'aa'\n"
        "local mt=debug.getregistry()['_UBOX*']\n"
        "local old=mt.__close\n"
        "local token,outer,inner={},nil,nil\n"
        "local closed={}\n"
        "mt.__close=function(box,e)\n"
        " closed[#closed+1]={box,e}\n"
        " old(box,e)\n"
        "end\n"
        "local calls=0\n"
        "local answer,total=string.gsub(subject,'a',function()\n"
        " calls=calls+1\n"
        " local tag,box=debug.getlocal(2,4)\n"
        " assert(tag=='(C temporary)' and getmetatable(box)==mt)\n"
        " if calls==1 then\n"
        "  outer=box\n"
        "  local copy,n=string.gsub(base..'b','b',function()\n"
        "   local _,nested=debug.getlocal(2,4)\n"
        "   assert(nested~=outer and getmetatable(nested)==mt)\n"
        "   inner=nested\n"
        "   collectgarbage()\n"
        "   return false\n"
        "  end)\n"
        "  assert(copy==base..'b' and n==1 and #closed==1 and closed[1][1]==inner)\n"
        "  return grow\n"
        " end\n"
        " assert(box==outer)\n"
        " return '!'\n"
        "end)\n"
        "assert(calls==2 and answer==base..grow..'!' and total==2)\n"
        "assert(#closed==2 and closed[2][1]==outer)\n"
        "local ok,e=pcall(string.gsub,subject,'a',function()\n"
        " local _,box=debug.getlocal(2,4)\n"
        " outer=box\n"
        " error(token,0)\n"
        "end)\n"
        "assert(not ok and e==token and #closed==3)\n"
        "assert(closed[3][1]==outer and closed[3][2]==token)\n"
        "local edits=0\n"
        "local replacement=setmetatable({}, {__close=function(_,err)\n"
        " assert(err==token)\n"
        " edits=edits+1\n"
        "end})\n"
        "local map=setmetatable({},{__index=function()\n"
        " assert(debug.setlocal(2,4,replacement)=='(C temporary)')\n"
        " collectgarbage()\n"
        " error(token,0)\n"
        "end})\n"
        "ok,e=pcall(string.gsub,subject,'a',map)\n"
        "assert(not ok and e==token and edits==1 and #closed==3)\n"
        "mt.__close=old\n"
    ));
    lua_close(L);
}

static void format_changed_arguments(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local token,entered={},0\n"
        "local second=setmetatable({},{__tostring=function()\n"
        " entered=entered+1\n"
        " assert(debug.setlocal(2,5,17)=='(C temporary)')\n"
        " return 'B'\n"
        "end})\n"
        "local first=setmetatable({},{__tostring=function()\n"
        " entered=entered+1\n"
        " assert(debug.setlocal(2,3,23)=='(C temporary)')\n"
        " assert(debug.setlocal(2,4,second)=='(C temporary)')\n"
        " collectgarbage()\n"
        " return 'A'\n"
        "end})\n"
        "for _,prefix in ipairs({'',string.rep('S',905)}) do\n"
        " local s=string.format(prefix..'%s%d%s%q',first,'bad',false,{})\n"
        " assert(s==prefix..'A23B17')\n"
        "end\n"
        "assert(entered==4)\n"
        "local source=setmetatable({},{__tostring=function()\n"
        " local later=setmetatable({},{__tostring=function() error(token,0) end})\n"
        " assert(debug.setlocal(2,3,later)=='(C temporary)')\n"
        " later=nil\n"
        " collectgarbage()\n"
        " return 'ok'\n"
        "end})\n"
        "local ok,e=pcall(string.format,'%s%s',source,'unchanged')\n"
        "assert(not ok and e==token)\n"
    ));
    lua_close(L);
}

static void inline_substitution_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local saved\n"
        "local called=0\n"
        "local function second(s)\n"
        " local _,box=debug.getlocal(2,4)\n"
        " assert(box==saved)\n"
        " called=called+1\n"
        " return 'S'\n"
        "end\n"
        "local function first(s)\n"
        " local name,box=debug.getlocal(2,4)\n"
        " assert(name=='(C temporary)' and type(box)=='userdata')\n"
        " saved=box\n"
        " assert(debug.setlocal(2,3,second)=='(C temporary)')\n"
        " return 'F'\n"
        "end\n"
        "local s,n=string.gsub('aa','a',first)\n"
        "assert(s=='FS' and n==2 and called==1)\n"
        "local marker={}\n"
        "local function changed(s)\n"
        " assert(debug.setlocal(2,1,marker)=='(C temporary)')\n"
        " return false\n"
        "end\n"
        "local v,k=string.gsub('q','q',changed)\n"
        "assert(v==marker and k==1)\n"
        "v,k=string.gsub('','',changed)\n"
        "assert(v==marker and k==1)\n"
        "v,k=string.gsub('q'..string.rep('X',1200),'q',changed)\n"
        "assert(v==marker and k==1)\n"
        "v,k=string.gsub('x','',first)\n"
        "assert(v=='FxS' and k==2 and called==2)\n"
        "local large=string.rep('Y',1100)\n"
        "local mt=debug.getregistry()['_UBOX*']\n"
        "local promoted\n"
        "local function after()\n"
        " local _,real=debug.getlocal(2,4)\n"
        " promoted=real~=saved and getmetatable(real)==mt\n"
        " return '!'\n"
        "end\n"
        "local function before()\n"
        " local _,box=debug.getlocal(2,4)\n"
        " saved=box\n"
        " debug.setlocal(2,3,after)\n"
        " return large\n"
        "end\n"
        "v,k=string.gsub('bb','b',before)\n"
        "assert(v==large..'!' and k==2 and promoted)\n"
    ));
    lua_close(L);
}

static void partial_pack_close(void) {
    for (int edit=0;edit<2;edit++) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openlibs(L);
        lua_State *T=lua_newthread(L);
        assert(luaL_dostring(T,
            "text=string.rep('x',1100); bad='a\\0b'; order=''; "
            "local mt=debug.getregistry()['_UBOX*']; local old=mt.__close; "
            "mt.__close=function(box,e) order=order..'b'; message=e; old(box,e) end; "
            "nextbox=setmetatable({},{__close=function(_,e) order=order..'r'; message=e end}); "
            "return string.pack,'c1100z',text,bad"
        )==LUA_OK);
        int n=0;
        assert(lua_resume(T,L,3,&n)==LUA_ERRRUN);
        assert(n==8 && n==lua_gettop(T) && lua_isnil(T,4));
        assert(lua_type(T,5)==LUA_TUSERDATA && lua_rawequal(T,7,8));
        assert(strstr(lua_tostring(T,8),"string contains zeros"));
        if (edit) {
            assert(lua_getglobal(T,"nextbox")==LUA_TTABLE);
            lua_replace(T,5);
        }
        assert(luaL_dostring(L,"collectgarbage(); assert(order=='')")==LUA_OK);
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_getglobal(L,"order");
        assert(!strcmp(lua_tostring(L,-1),edit ? "r" : "b"));
        lua_pop(L,1);
        assert(luaL_dostring(L,
            "assert(message:find('string contains zeros',1,true)); order=''; "
            "local ok,e=pcall(string.pack,'c1100z',text,bad); "
            "assert(not ok and e==message and order=='b'); "
            "collectgarbage(); collectgarbage(); assert(order=='b')"
        )==LUA_OK);
        lua_close(L);
    }
}

static void substitution_box_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local text=string.rep('X',2048)\n"
        "local changed=string.rep('Y',#text)\n"
        "local mt=assert(debug.getregistry()['_UBOX*'])\n"
        "local close=mt.__close\n"
        "local seen,calls,returns=nil,0,0\n"
        "mt.__close=function(x,e)\n"
        " calls=calls+1\n"
        " assert(e==nil and select(2,debug.getlocal(2,4))==x)\n"
        " seen=x\n"
        " local _,result=debug.getlocal(2,5)\n"
        " assert(result==(calls==1 and text or changed))\n"
        " assert(debug.setlocal(2,5,{calls})=='(C temporary)')\n"
        " assert((debug.setlocal(2,6,19)~=nil)==(calls==1))\n"
        " assert(debug.setlocal(2,1,'edited')=='(C temporary)')\n"
        " collectgarbage()\n"
        " close(x,e)\n"
        "end\n"
        "debug.sethook(function()\n"
        " local info=debug.getinfo(2,'fr')\n"
        " if info.func==string.gsub then\n"
        "  returns=returns+1\n"
        "  assert(select(2,debug.getlocal(2,1))=='edited')\n"
        "  assert(info.ftransfer==(returns==1 and 5 or 4) and info.ntransfer==2)\n"
        "  if returns==1 then assert(select(2,debug.getlocal(2,4))==seen) end\n"
        "  assert(select(2,debug.getlocal(2,info.ftransfer))[1]==returns)\n"
        " end\n"
        "end,'r')\n"
        "local s,n=string.gsub(text,'z','')\n"
        "assert(s[1]==1 and n==19)\n"
        "local v,k=string.gsub(text,'X','Y')\n"
        "debug.sethook()\n"
        "mt.__close=close\n"
        "assert(v[1]==2 and k==#text and calls==2 and returns==2)\n"));
    lua_close(L);
}

static void substitution_box_close(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local text=string.rep('X',2048)\n"
        "local mt=assert(debug.getregistry()['_UBOX*'],'box')\n"
        "local close=assert(mt.__close)\n"
        "local calls=0\n"
        "mt.__close=function(x,e)\n"
        " calls=calls+1\n"
        " assert(e==nil and getmetatable(x)==mt)\n"
        " local info=debug.getinfo(2,'f')\n"
        " assert(info.func==string.gsub,'owner')\n"
        " collectgarbage()\n"
        " return close(x,e)\n"
        "end\n"
        "local s,n=string.gsub(text,'z','')\n"
        "assert(s==text and n==0)\n"
        "assert(calls==1,'close count '..calls)\n"
        "local r,m=string.gsub(text,'^z','')\n"
        "assert(r==text and m==0 and calls==1,'short prefix')\n"
        "local changed,count=string.gsub(text,'X','Y')\n"
        "assert(#changed==#text and count==#text and calls==2,'publish')\n"
        "local token={}\n"
        "mt.__close=function(x,e)\n"
        " close(x,e)\n"
        " error(token,0)\n"
        "end\n"
        "local ok,err=pcall(string.gsub,text,'z','')\n"
        "mt.__close=close\n"
        "assert(not ok and err==token,'close throw')\n"));
    lua_close(L);
}

/* No floating-point operations here. Signaling NaNs, quiet NaN
 * payloads and both signed zeros must survive a stack round trip. */
static void number_payloads(void) {
    static const uint64_t words[]={
        0, UINT64_C(0x8000000000000000),
        UINT64_C(0x7ff0000000000001), UINT64_C(0xfff0000000000001),
        UINT64_C(0x7ff8000000001234), UINT64_C(0xfff8000000001234)
    };
    lua_State *L=luaL_newstate();
    assert(L);
    for (size_t k=0;k<sizeof words/sizeof words[0];++k) {
        lua_Number value;
        uint64_t result;
        int ok;
        memcpy(&value,&words[k],sizeof value);
        lua_pushnumber(L,value);
        value=lua_tonumberx(L,-1,&ok);
        memcpy(&result,&value,sizeof result);
        assert(ok && result==words[k]);
        lua_pop(L,1);
    }
    lua_close(L);
}

/* Keep the exact order independent of a potentially lossy cast. */
static void comparison_boundaries(void) {
    enum { LESS=-1, EQUAL=0, GREATER=1, UNORDERED=2 };
    static const struct {
        lua_Integer i;
        lua_Number f;
        int order, exact;
        lua_Integer converted;
    } pairs[]={
        {0, -0.0, EQUAL, 1, 0},
        {0, 0x1p-1074, LESS, 0, 0},
        {0, -0x1p-1074, GREATER, 0, 0},
        {4503599627370495LL, 0x1.fffffffffffffp51, LESS, 0, 0},
        {-4503599627370495LL, -0x1.fffffffffffffp51, GREATER, 0, 0},
        {9007199254740992LL, 0x1p53, EQUAL, 1, 9007199254740992LL},
        {9007199254740993LL, 0x1p53, GREATER, 1, 9007199254740992LL},
        {-9007199254740993LL, -0x1p53, LESS, 1, -9007199254740992LL},
        {LUA_MAXINTEGER, 0x1.fffffffffffffp62, GREATER, 1, LUA_MAXINTEGER-1023},
        {LUA_MAXINTEGER, 0x1p63, LESS, 0, 0},
        {LUA_MININTEGER, -0x1p63, EQUAL, 1, LUA_MININTEGER},
        {LUA_MININTEGER+1, -0x1p63, GREATER, 1, LUA_MININTEGER},
        {LUA_MININTEGER, -0x1.0000000000001p63, GREATER, 0, 0},
        {LUA_MAXINTEGER, INFINITY, LESS, 0, 0},
        {LUA_MININTEGER, -INFINITY, GREATER, 0, 0},
        {0, NAN, UNORDERED, 0, 0}
    };
    lua_State *L=luaL_newstate();
    assert(L);
    for (size_t k=0;k<sizeof pairs/sizeof pairs[0];++k) {
        lua_pushinteger(L,pairs[k].i);
        lua_pushnumber(L,pairs[k].f);
        for (int reverse=0;reverse<2;++reverse) {
            int a=reverse?-1:1, b=reverse?1:-1;
            int lt=pairs[k].order==(reverse?GREATER:LESS);
            int eq=pairs[k].order==EQUAL;
            assert(lua_compare(L,a,b,LUA_OPLT)==lt);
            assert(lua_compare(L,a,b,LUA_OPLE)==(lt || eq));
            assert(lua_compare(L,a,b,LUA_OPEQ)==eq);
            assert(lua_rawequal(L,a,b)==eq);
            int exact;
            assert(lua_tointegerx(L,-1,&exact)==pairs[k].converted);
            assert(exact==pairs[k].exact);
        }
        assert(lua_gettop(L)==2 && lua_isinteger(L,1) && !lua_isinteger(L,-1));
        assert(lua_tointeger(L,1)==pairs[k].i);
        lua_Number number=lua_tonumber(L,-1);
        assert(isnan(pairs[k].f)?isnan(number):number==pairs[k].f);
        if (number==0) assert(signbit(number));
        lua_pop(L,2);
    }
    lua_close(L);
}

/* A failed comparison yield leaves the caller resumable. Inspect the
 * later legal yield and the final return through the public C stack. */
static void comparison_status(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    for (int i=0;i<2;i++) {
        lua_State *T=lua_newthread(L);
        assert(luaL_loadstring(T,
            "local cmp=...;local n=0;"
            "local t=setmetatable({},{__lt=setmetatable({},{__call=function() "
            "n=n+1;assert(not coroutine.isyieldable());coroutine.yield('inside') end})});"
            "local ok,e=pcall(cmp,t,t,t);"
            "local v=coroutine.yield(ok,e,n);return cmp(v,8)")==LUA_OK);
        lua_getglobal(T,"math");lua_getfield(T,-1,i?"max":"min");lua_remove(T,-2);
        int n=0;
        assert(lua_status(T)==LUA_OK && lua_resume(T,L,1,&n)==LUA_YIELD);
        assert(lua_status(T)==LUA_YIELD && n==3);
        assert(lua_isboolean(T,-3) && !lua_toboolean(T,-3));
        assert(lua_type(T,-2)==LUA_TSTRING && lua_isinteger(T,-1) && lua_tointeger(T,-1)==1);
        assert(!strcmp(lua_tostring(T,-2),"attempt to yield across a C-call boundary"));
        lua_pop(T,n);lua_pushinteger(T,7);
        assert(lua_resume(T,L,1,&n)==LUA_OK && lua_status(T)==LUA_OK);
        assert(n==1 && lua_tointeger(T,-1)==(i?8:7));
        lua_pop(L,1);
    }
    lua_close(L);
}

static void math_comparison_slots(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(!luaL_dostring(L,
        "local x=setmetatable({},{__lt=function()\n"
        " local info=debug.getinfo(1,'n')\n"
        " assert(info.name=='lt' and info.namewhat=='metamethod'); return true\n"
        "end}); assert(x<x)\n"
        "for _,hook in ipairs({false,true}) do\n"
        "for _,f in ipairs({math.min,math.max}) do\n"
        " local mt={}\n"
        " local a,b,c=setmetatable({1},mt),setmetatable({2},mt),setmetatable({3},mt)\n"
        " local count=0\n"
        " function mt.__lt(x,y)\n"
        "  count=count+1\n"
        "  local info=debug.getinfo(1,'n')\n"
        "  assert(info.name==nil and info.namewhat=='')\n"
        "  local tag,left=debug.getlocal(2,1)\n"
        "  assert(tag=='(C temporary)' and left==a,'lhs')\n"
        "  if count==1 then\n"
        "   assert(debug.setlocal(2,2,setmetatable({20},mt))==tag)\n"
        "   assert(debug.setlocal(2,3,setmetatable({30},mt))==tag)\n"
        "   collectgarbage()\n"
        "   return true\n"
        "  end\n"
        "  assert(count==2 and x[1]==(f==math.min and 30 or 20) and y[1]==(f==math.min and 20 or 30),'order')\n"
        "  assert(debug.setlocal(2,2,{42})==tag)\n"
        "  collectgarbage();return false\n"
        " end\n"
        " local hooks=0\n"
        " if hook then\n"
        "  debug.sethook(function()\n"
        "   local info=debug.getinfo(2,'fr')\n"
        "   if info.func==f then\n"
        "    hooks=hooks+1\n"
        "    assert(info.ftransfer==4 and info.ntransfer==1,'range')\n"
        "    local _,slot=debug.getlocal(2,2)\n"
        "    local _,result=debug.getlocal(2,4)\n"
        "    assert(slot[1]==42 and result==slot,'retained')\n"
        "   end\n"
        "  end,'r')\n"
        " end\n"
        " local answer=f(a,b,c)\n"
        " if hook then debug.sethook(); assert(hooks==1,'hook') end\n"
        " assert(count==2 and answer[1]==42,'chosen')\n"
        "end\n"
        "end\n"
        "for _,extreme in ipairs({math.min,math.max}) do\n"
        " for _,kind in ipairs({'throw','index'}) do\n"
        "  local effects=0\n"
        "  local mt={}\n"
        "  local a=setmetatable({1},mt)\n"
        "  local b=setmetatable({2},mt)\n"
        "  mt.__lt=function(left,right)\n"
        "   effects=effects+1\n"
        "   if kind=='throw' then error('comparison',0) end\n"
        "   local missing=nil\n"
        "   return missing.field\n"
        "  end\n"
        "  local co=coroutine.create(extreme)\n"
        "  local ok,msg=coroutine.resume(co,a,b)\n"
        "  assert(not ok and effects==1)\n"
        "  if kind=='throw' then assert(msg=='comparison') else assert(msg:find('attempt to index',1,true)) end\n"
        "  local level=kind=='throw' and 1 or 0\n"
        "  assert(debug.getinfo(co,level,'f').func==mt.__lt,kind..' owner')\n"
        "  local l,r=a,b\n"
        "  if extreme==math.min then l,r=b,a end\n"
        "  assert(select(2,debug.getlocal(co,level,1))==l,kind..' left')\n"
        "  assert(select(2,debug.getlocal(co,level,2))==r,kind..' right')\n"
        "  assert(debug.getinfo(co,level+1,'f').func==extreme,kind..' caller')\n"
        "  assert(select(2,debug.getlocal(co,level+1,1))==a,kind..' original')\n"
        "  local closed,e=coroutine.close(co)\n"
        "  assert(not closed and e==msg and effects==1)\n"
        " end\n"
        "end\n"));
    lua_close(L);
}

static void math_comparison_gc(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK | LUA_DBLIBK | LUA_MATHLIBK,0);
    assert(!luaL_dostring(L,
        "local function probe(extreme)\n"
        " local freed = 0\n"
        " local function make()\n"
        "  return setmetatable({}, {\n"
        "   __gc = function() freed = freed + 1 end,\n"
        "   __lt = function(a,b)\n"
        "    assert(debug.setlocal(2,1,'edited'))\n"
        "    a,b = nil,nil\n"
        "    collectgarbage('collect')\n"
        "    assert(freed == 1, 'replaced argument is still rooted')\n"
        "    return false\n"
        "   end})\n"
        " end\n"
        " assert(extreme(make(),{}) == 'edited')\n"
        "end\n"
        "probe(math.min)\n"
        "probe(math.max)\n"
    ));
    lua_close(L);
}

/* A native searcher and a native loader own distinct argument layouts.
 * On failure their pending slots close before the caller's buffer. */
static void package_peer_failure(void) {
    for (int loader=0;loader<2;loader++) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openlibs(L);
        lua_pushcfunction(L,failing_native_entry);
        lua_setglobal(L,"fail");
        lua_pushboolean(L,loader);
        lua_setglobal(L,"loader");
        assert(luaL_dostring(L,
            "order=''; native_marker=setmetatable({},{__close=function(_,e) "
            "assert(e=='native error'); order=order..'peer' end}); "
            "package.searchers={fail}; if loader then "
            "local reason=string.rep('!',1400); "
            "package.searchers={function() return reason end,function() "
            "local _,box=debug.getlocal(2,4); local mt=getmetatable(box); local old=mt.__close; "
            "mt.__close=function(obj,e) if obj==box then assert(e=='native error'); "
            "order=order..'box'; mt.__close=old end; return old(obj,e) end; "
            "return fail,19 end} end"
        )==LUA_OK);
        lua_State *T=lua_newthread(L);
        lua_getglobal(T,"require");
        lua_pushliteral(T,"mod");
        int n=0;
        assert(lua_resume(T,L,1,&n)==LUA_ERRRUN);
        assert(n==5+loader && n==lua_gettop(T) && lua_rawequal(T,-1,-2));
        assert(!strcmp(lua_tostring(T,-1),"native error") && !strcmp(lua_tostring(T,1),"mod"));
        if (loader) assert(lua_tointeger(T,2)==19);
        assert(lua_istable(T,-4) && lua_tointeger(T,-3)==57);
        lua_gc(L,LUA_GCCOLLECT);
        lua_Debug ar;
        assert(lua_getstack(T,0,&ar) && lua_getinfo(T,"f",&ar));
        assert(lua_tocfunction(T,-1)==failing_native_entry);
        lua_pop(T,1);
        assert(lua_getstack(T,1,&ar));
        assert(!strcmp(lua_getlocal(T,&ar,1),"(C temporary)"));
        assert(!strcmp(lua_tostring(T,-1),"mod"));
        lua_pop(T,1);
        assert(luaL_dostring(L,"assert(order=='')")==LUA_OK);
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        assert(luaL_dostring(L,
            "local expected=loader and 'peerbox' or 'peer'; assert(order==expected); "
            "order=''; local ok,e=pcall(require,'again'); "
            "assert(not ok and e=='native error' and order==expected)"
        )==LUA_OK);
        lua_close(L);
    }
}

/* Failed nested loaders keep closeable locals until reset. A pcall
 * between the two loaders catches and closes only the inner scope. */
static void package_nested_closers(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "local function test(mode, caught, replace, implicit)\n"
        "    local seen, marker, newer = {}, {}, {}\n"
        "    local edits=0\n"
        "    local function record(name)\n"
        "        return setmetatable({name=name}, {__close=function(self,e)\n"
        "            if self.edited then edits=edits+1 end\n"
        "            seen[#seen+1]=self.name..((e==marker or (implicit and type(e)=='string')) and 'x' or e==newer and 'y' or e==nil and '-' or '?')\n"
        "            if replace and self.name=='inner' then error(newer,0) end\n"
        "        end})\n"
        "    end\n"
        "    local function factory(record,marker,caught,implicit)\n"
        "        return function(name, data)\n"
        "            local guard <close> = record(name)\n"
        "            if name=='inner' then\n"
        "                if implicit then return 42//0 end\n"
        "                error(marker,0)\n"
        "            end\n"
        "            if caught then\n"
        "                local ok,e=pcall(require,'inner')\n"
        "                assert(not ok)\n"
        "                return e\n"
        "            end\n"
        "            local v = require('inner')\n"
        "            return v\n"
        "        end\n"
        "    end\n"
        "    if mode~='source' then factory=assert(load(string.dump(factory,mode=='stripped'))) end\n"
        "    local loader=factory(record,marker,caught,implicit)\n"
        "    local save=package.searchers\n"
        "    package.searchers={function(name) return loader, name..'!' end}\n"
        "    local co=coroutine.create(require)\n"
        "    local ok, result=coroutine.resume(co,'outer')\n"
        "    local snapshot=table.concat(seen,',')\n"
        "    if not caught then\n"
        "        local level=implicit and 0 or 1\n"
        "        for _,name in ipairs({'inner','outer'}) do\n"
        "            local key,value=debug.getlocal(co,level,3)\n"
        "            assert(key and value.name==name)\n"
        "            local replacement=record(name)\n"
        "            replacement.edited=true\n"
        "            assert(debug.setlocal(co,level,3,replacement)==key)\n"
        "            collectgarbage('collect')\n"
        "            assert(select(2,debug.getlocal(co,level,3))==replacement)\n"
        "            level=level+2\n"
        "        end\n"
        "    end\n"
        "    collectgarbage('collect')\n"
        "    local closed,why=coroutine.close(co)\n"
        "    if implicit and not (caught and replace) then\n"
        "        assert(type(result)=='string' and result:find('divide by zero',1,true))\n"
        "        marker=result\n"
        "    end\n"
        "    local final = replace and newer or marker\n"
        "    assert(edits==(caught and 0 or 2))\n"
        "    assert(ok==caught and closed==caught)\n"
        "    if caught then\n"
        "        assert(result==final and why==nil)\n"
        "        assert(snapshot=='innerx,outer-')\n"
        "        assert(table.concat(seen,',')==snapshot)\n"
        "    else\n"
        "        assert(result==marker and why==final)\n"
        "        assert(snapshot=='')\n"
        "        assert(table.concat(seen,',')==(replace and 'innerx,outery' or 'innerx,outerx'))\n"
        "    end\n"
        "    package.searchers=save\n"
        "    package.loaded.outer=nil\n"
        "    package.loaded.inner=nil\n"
        "end\n"
        "for _,mode in ipairs({'source','debug','stripped'}) do\n"
        "    for _,caught in ipairs({false,true}) do\n"
        "        for _,replace in ipairs({false,true}) do\n"
        "            test(mode,caught,replace,false)\n"
        "            test(mode,caught,replace,true)\n"
        "        end\n"
        "    end\n"
        "end\n")==LUA_OK);
    lua_close(L);
}

/* A C callee owns the innermost close slot. The enclosing Lua
 * loaders keep their own editable locals until the coroutine resets. */
static int loader_fail(lua_State *L) {
    lua_toclose(L,1);
    return lua_error(L);
}

static void package_nested_peer(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    lua_register(L,"loader_fail",loader_fail);
    assert(luaL_dostring(L,
        "local function test(mode,caught,helper)\n"
        "    local seen,marker={},{}\n"
        "    local function record(name)\n"
        "        return setmetatable({name=name},{__close=function(self,e)\n"
        "            seen[#seen+1]=self.name..(e==marker and '!' or e==nil and '-' or '?')\n"
        "        end})\n"
        "    end\n"
        "    local function make(record,marker,caught,helper)\n"
        "        return function(name,data)\n"
        "            local guard <close> = record(name)\n"
        "            if name=='inner' then\n"
        "                if helper then\n"
        "                    local function nested()\n"
        "                        local guard <close> = record('helper')\n"
        "                        loader_fail(record('peer'),marker)\n"
        "                    end\n"
        "                    nested()\n"
        "                else\n"
        "                    loader_fail(record('peer'),marker)\n"
        "                end\n"
        "            end\n"
        "            if caught then\n"
        "                local ok,err=pcall(require,'inner')\n"
        "                assert(not ok and err==marker)\n"
        "                return err\n"
        "            end\n"
        "            return require('inner')\n"
        "        end\n"
        "    end\n"
        "    if mode~='source' then make=assert(load(string.dump(make,mode=='strip'))) end\n"
        "    local loader=make(record,marker,caught,helper)\n"
        "    package.searchers={function(n) return loader,n..'!' end}\n"
        "    local co=coroutine.create(require)\n"
        "    local ok,e=coroutine.resume(co,'outer')\n"
        "    assert(ok==caught and e==marker)\n"
        "    local prefix=helper and 'peer!,helper!,' or 'peer!,'\n"
        "    if not caught then\n"
        "        assert(#seen==0,table.concat(seen,','))\n"
        "        local first=helper and 2 or 1\n"
        "        for _,level in ipairs{first,first+2} do\n"
        "            local key,value=debug.getlocal(co,level,3)\n"
        "            assert(key and value.name==(level==first and 'inner' or 'outer'))\n"
        "            assert(debug.setlocal(co,level,3,record(value.name..'*'))==key)\n"
        "        end\n"
        "    else\n"
        "        assert(table.concat(seen,',')==prefix..'inner!,outer-',table.concat(seen,','))\n"
        "    end\n"
        "    collectgarbage('collect')\n"
        "    local closed,err=coroutine.close(co)\n"
        "    assert(closed==caught and (caught and err==nil or err==marker))\n"
        "    local want=caught and prefix..'inner!,outer-' or prefix..'inner*!,outer*!'\n"
        "    assert(table.concat(seen,',')==want,table.concat(seen,','))\n"
        "    package.loaded.outer=nil\n"
        "end\n"
        "for _,mode in ipairs{'source','debug','strip'} do\n"
        "    for _,helper in ipairs{false,true} do\n"
        "        test(mode,false,helper)\n"
        "        test(mode,true,helper)\n"
        "    end\n"
        "end\n")==LUA_OK);
    lua_close(L);
}

/* lua_call propagates an error through C without catching it. */
static int loader_call(lua_State *L) {
    lua_toclose(L,2);
    lua_pushvalue(L,1);
    lua_call(L,0,0);
    return 0;
}

static void package_nested_reentry(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    lua_register(L,"loader_call",loader_call);
    /* The native tail's result remains in its shared call window. */
    assert(luaL_dostring(L,
        "local function guard(n) return setmetatable({n=n},{__close=function() end}) end\n"
        "local function leaf(n)\n"
        "    local g <close> = guard(n,37)\n"
        "    local x={}\n"
        "    return x+1\n"
        "end\n"
        "local co=coroutine.create(function()\n"
        "    loader_call(function() local v=leaf(0); return v end,guard('peer'))\n"
        "end)\n"
        "local ok,err=coroutine.resume(co)\n"
        "assert(not ok and err:find('arithmetic',1,true))\n"
        "local name,guard=debug.getlocal(co,0,2)\n"
        "local slot,inactive=debug.getlocal(co,0,4)\n"
        "assert(name=='g' and slot=='(temporary)' and rawequal(inactive,guard))\n"
        "assert(not coroutine.close(co))\n")==LUA_OK);
    assert(luaL_dostring(L,
        "local function run(mode,caught,replace,kind)\n"
        "    local seen,marker,newer={},{},{}\n"
        "    local function record(name)\n"
        "        return setmetatable({name=name},{__close=function(self,e)\n"
        "            seen[#seen+1]=self.name..((e==marker or (kind~='explicit' and type(e)=='string')) and '!' or e==newer and '+' or e==nil and '-' or '?')\n"
        "            if self.name=='leaf' and replace then error(newer,0) end\n"
        "        end})\n"
        "    end\n"
        "    local function make(record,marker,caught,kind)\n"
        "        local function leaf()\n"
        "            local sub <close> = record('leaf')\n"
        "            if kind=='explicit' then error(marker,0) end\n"
        "            if kind=='division' then return 42//0 end\n"
        "            local x=nil\n"
        "            return x.missing\n"
        "        end\n"
        "        return function(name,data)\n"
        "            local guard <close> = record(name)\n"
        "            if name=='inner' then loader_call(leaf,record('peer')) end\n"
        "            if caught then\n"
        "                local ok,err=pcall(require,'inner')\n"
        "                assert(not ok)\n"
        "                return err\n"
        "            end\n"
        "            return require('inner')\n"
        "        end\n"
        "    end\n"
        "    if mode~='source' then make=assert(load(string.dump(make,mode=='strip'))) end\n"
        "    local loader=make(record,marker,caught,kind)\n"
        "    package.searchers={function(n) return loader,n..'!' end}\n"
        "    local co=coroutine.create(require)\n"
        "    local ok,e=coroutine.resume(co,'outer')\n"
        "    if kind~='explicit' and not (caught and replace) then\n"
        "        local text=kind=='division' and 'divide by zero' or 'index a nil value'\n"
        "        assert(type(e)=='string' and e:find(text,1,true),tostring(e))\n"
        "        marker=e\n"
        "    end\n"
        "    local final=replace and newer or marker\n"
        "    assert(ok==caught and e==(caught and final or marker))\n"
        "    if not caught then\n"
        "        assert(#seen==0,table.concat(seen,','))\n"
        "        for _,entry in ipairs{{1,1,'leaf'},{2,2,'peer'},{3,3,'inner'},{5,3,'outer'}} do\n"
        "            local level,index,name=table.unpack(entry)\n"
        "            if kind~='explicit' then level=level-1 end\n"
        "            local key,value=debug.getlocal(co,level,index)\n"
        "            assert(key and value.name==name,name)\n"
        "            local updated=record(name)\n"
        "            assert(debug.setlocal(co,level,index,updated)==key)\n"
        "            collectgarbage('collect')\n"
        "            assert(select(2,debug.getlocal(co,level,index))==updated)\n"
        "        end\n"
        "    end\n"
        "    local closed,err=coroutine.close(co)\n"
        "    assert(closed==caught and (caught and err==nil or err==final))\n"
        "    local suffix=replace and '+' or '!'\n"
        "    local want='leaf!,peer'..suffix..',inner'..suffix..',outer'..(caught and '-' or suffix)\n"
        "    assert(table.concat(seen,',')==want,table.concat(seen,','))\n"
        "    package.loaded.outer=nil\n"
        "end\n"
        "for _,mode in ipairs{'source','debug','strip'} do\n"
        "    for _,caught in ipairs{false,true} do\n"
        "        for _,replace in ipairs{false,true} do\n"
        "            for _,kind in ipairs{'explicit','division','index'} do\n"
        "                run(mode,caught,replace,kind)\n"
        "            end\n"
        "        end\n"
        "    end\n"
        "end\n")==LUA_OK);
    assert(luaL_dostring(L,
        "for _,mode in ipairs{'source','debug','strip'} do\n"
        " for _,kind in ipairs{'division','index'} do\n"
        " local function make(kind)\n"
        "    return function()\n"
        "        local guard <close> = setmetatable({},{__close=function() end})\n"
        "        if kind=='division' then return 1//0 end\n"
        "        local x=nil; return x.missing\n"
        "    end\n"
        " end\n"
        " if mode~='source' then make=assert(load(string.dump(make,mode=='strip'))) end\n"
        " local leaf=make(kind)\n"
        " package.searchers={function() return function(name)\n"
        "    if name=='inner' then loader_call(leaf,setmetatable({},{__close=function() end})) end\n"
        "    return require('inner')\n"
        " end end}\n"
        " local co=coroutine.create(require)\n"
        " local ok,e=coroutine.resume(co,'outer')\n"
        " assert(not ok and e:find(kind=='division' and 'divide by zero' or 'index a nil value',1,true))\n"
        " local _,guard=debug.getlocal(co,0,1)\n"
        " local _,temp=debug.getlocal(co,0,4)\n"
        " assert(temp==getmetatable(guard).__close,mode)\n"
        " local at=5\n"
        " if kind=='index' and mode~='strip' then\n"
        "    assert(select(2,debug.getlocal(co,0,at))==\" (local 'x')\")\n"
        "    at=at+1\n"
        " end\n"
        " assert(select(2,debug.getlocal(co,0,at))==e)\n"
        " assert(debug.getlocal(co,0,at+1)==nil)\n"
        " assert(not coroutine.close(co))\n"
        " end\n"
        "end\n")==LUA_OK);
    assert(luaL_dostring(L,
        "for _,mode in ipairs{'source','debug','strip'} do\n"
        "    for _,open in ipairs{false,true} do\n"
        "        local function make(open)\n"
        "            return function()\n"
        "                local guard <close> = setmetatable({},{__close=function() end})\n"
        "                local x=nil\n"
        "                if open then return x(table.unpack({1,2,3,4,5,6,7,8})) end\n"
        "                return x()\n"
        "            end\n"
        "        end\n"
        "        if mode~='source' then make=assert(load(string.dump(make,mode=='strip'))) end\n"
        "        local leaf=make(open)\n"
        "        package.searchers={function() return function(name)\n"
        "            if name=='inner' then loader_call(leaf,setmetatable({},{__close=function() end})) end\n"
        "            return require('inner')\n"
        "        end end}\n"
        "        local co=coroutine.create(require)\n"
        "        local ok,e=coroutine.resume(co,'outer')\n"
        "        assert(not ok and e:find('call a nil value',1,true))\n"
        "        local at=4\n"
        "        if open then\n"
        "            for j=1,8 do\n"
        "                assert(select(2,debug.getlocal(co,0,at))==j)\n"
        "                at=at+1\n"
        "            end\n"
        "        end\n"
        "        if mode~='strip' then\n"
        "            assert(select(2,debug.getlocal(co,0,at))==\" (local 'x')\")\n"
        "            at=at+1\n"
        "        end\n"
        "        assert(select(2,debug.getlocal(co,0,at))==e)\n"
        "        assert(debug.getlocal(co,0,at+1)==nil)\n"
        "        assert(not coroutine.close(co))\n"
        "    end\n"
        "end\n")==LUA_OK);
    assert(luaL_dostring(L,
        "for _,mode in ipairs{'source','debug','strip'} do\n"
        "    for _,depth in ipairs{1,2,3,5,8,12,16} do\n"
        "        for _,caught in ipairs{false,true} do\n"
        "            local cases={'division','explicit','meta','double','index','arith','length','compare','assign','extra','hidden','hook'}\n"
        "            local chain=depth==3 or depth==12\n"
        "            if chain then cases={'division','explicit','double'} end\n"
        "            for _,kind in ipairs(cases) do\n"
        "                local seen={}\n"
        "                local function guard(n)\n"
        "                    return setmetatable({n=n},{__close=function(self,e) seen[#seen+1]=self.n end})\n"
        "                end\n"
        "                if kind=='extra' or kind=='hidden' then\n"
        "                    local mt={__close=function(self,e) seen[#seen+1]=self.n end}\n"
        "                    if kind=='extra' then\n"
        "                        guard=function(n,...) return setmetatable({n=n},mt) end\n"
        "                    else\n"
        "                        guard=function(n,second,...) return setmetatable({n=n},mt) end\n"
        "                    end\n"
        "                end\n"
        "                local function make(guard,kind)\n"
        "                    local function dive(n)\n"
        "                        local g <close> = guard(n,37)\n"
        "                        if n==0 then\n"
        "                            if kind=='explicit' then error('boom',0) end\n"
        "                            if kind=='meta' or kind=='double' then\n"
        "                                local obj=setmetatable({},{__index=function()\n"
        "                                    local m <close> = guard('meta')\n"
        "                                    if kind=='meta' then error('boom',0) end\n"
        "                                    local t=setmetatable({},{__len=function() assert(false,'boom') end})\n"
        "                                    return #t\n"
        "                                end})\n"
        "                                return obj.x\n"
        "                            end\n"
        "                            if kind=='index' then local x=nil;return x.missing end\n"
        "                            if kind=='arith' then local x={};return x+1 end\n"
        "                            if kind=='length' then local x=false;return #x end\n"
        "                            if kind=='compare' then local x={};return x<2 end\n"
        "                            if kind=='assign' then local x=nil;x.bad=1 end\n"
        "                            if kind=='extra' or kind=='hidden' or kind=='hook' then local x=false;return #x end\n"
        "                            return 1//0\n"
        "                        end\n"
        "                        local x=dive(n-1)\n"
        "                        return x\n"
        "                    end\n"
        "                    return function(n) local outer <close> = guard('top'); local x=dive(n);return x end\n"
        "                end\n"
        "                if mode~='source' then make=assert(load(string.dump(make,mode=='strip'))) end\n"
        "                local leaf=make(guard,kind)\n"
        "                package.searchers={function() return function(name)\n"
        "                    local g <close> = guard(name)\n"
        "                    if name=='inner' then\n"
        "                        local function run() return leaf(depth) end\n"
        "                        if chain then\n"
        "                            loader_call(function()\n"
        "                                local mid <close> = guard('mid')\n"
        "                                loader_call(run,guard('C'))\n"
        "                            end,guard('D'))\n"
        "                        else loader_call(run,guard('C')) end\n"
        "                    end\n"
        "                    if caught then local ok,e=pcall(require,'inner');assert(not ok);return e end\n"
        "                    return require('inner')\n"
        "                end end}\n"
        "                local co=coroutine.create(require)\n"
        "                local before,after\n"
        "                if kind=='hook' then\n"
        "                    debug.sethook(co,function()\n"
        "                        if debug.getinfo(2,'f').func~=guard then return end\n"
        "                        local k,v=debug.getlocal(2,2)\n"
        "                        if type(v)=='table' and v.n==0 then\n"
        "                            before=v\n"
        "                            after=setmetatable({n=0},getmetatable(v))\n"
        "                            assert(debug.setlocal(2,2,after)==k)\n"
        "                        end\n"
        "                    end,'r')\n"
        "                end\n"
        "                local ok,e=coroutine.resume(co,'outer')\n"
        "                local text=({explicit='boom',meta='boom',double='boom',index='index a nil value',division='divide by zero',\n"
        "                    arith='arithmetic',length='length',compare='compare',assign='index a nil value',extra='length',hidden='length',hook='length'})[kind]\n"
        "                assert(ok==caught and e:find(text,1,true))\n"
        "                if kind=='hook' then assert(before and after and before~=after) end\n"
        "                local meta=kind=='meta' or kind=='double'\n"
        "                local expected={}\n"
        "                if caught then\n"
        "                    if meta then expected[1]='meta' end\n"
        "                    for i=0,depth do expected[#expected+1]=i end\n"
        "                    assert(table.concat(seen,',')==table.concat(expected,',')..(chain and ',top,C,mid,D,inner,outer' or ',top,C,inner,outer'))\n"
        "                    assert(coroutine.close(co))\n"
        "                    package.loaded.outer=nil\n"
        "                else\n"
        "                    assert(#seen==0)\n"
        "                    if kind=='arith' or kind=='length' or kind=='compare' or kind=='assign' then\n"
        "                        local _,original=debug.getlocal(co,0,2)\n"
        "                        for slot=4,5 do\n"
        "                            local k,v=debug.getlocal(co,0,slot)\n"
        "                            assert(k=='(temporary)' and rawequal(v,original))\n"
        "                        end\n"
        "                    end\n"
        "                    if kind=='extra' or kind=='hidden' then\n"
        "                        local k,v=debug.getlocal(co,0,4)\n"
        "                        assert(k=='(temporary)' and v==(kind=='extra' and 37 or nil))\n"
        "                        local name,callee=debug.getlocal(co,0,5)\n"
        "                        assert(name=='(temporary)' and callee==guard)\n"
        "                    end\n"
        "                    if kind=='hook' then\n"
        "                        assert(select(2,debug.getlocal(co,0,2))==after)\n"
        "                        assert(select(2,debug.getlocal(co,0,4))==after)\n"
        "                        assert(select(2,debug.getlocal(co,0,5))==before)\n"
        "                    end\n"
        "                    if meta then\n"
        "                        local level=kind=='meta' and 1 or 2\n"
        "                        local key,v=debug.getlocal(co,level,1)\n"
        "                        assert(v.n=='meta')\n"
        "                        expected[1]='changed'\n"
        "                        assert(debug.setlocal(co,level,1,guard('changed'))==key)\n"
        "                    end\n"
        "                    for i=0,depth+2 do\n"
        "                        local level=i+(({explicit=1,meta=2,double=3})[kind] or 0)\n"
        "                        local k,v=debug.getlocal(co,level,2)\n"
        "                        local name=i<=depth and i or i==depth+1 and 'top' or 'C'\n"
        "                        assert(k and v.n==name)\n"
        "                        local value=guard('new'..name)\n"
        "                        expected[#expected+1]=value.n\n"
        "                        assert(debug.setlocal(co,level,2,value)==k)\n"
        "                        collectgarbage()\n"
        "                        assert(select(2,debug.getlocal(co,level,2))==value)\n"
        "                    end\n"
        "                    if chain then\n"
        "                        local level=depth+3+(({explicit=1,double=3})[kind] or 0)\n"
        "                        local key,m=debug.getlocal(co,level,1)\n"
        "                        assert(m.n=='mid')\n"
        "                        assert(debug.setlocal(co,level,1,guard('newmid'))==key)\n"
        "                        local k,d=debug.getlocal(co,level+1,2)\n"
        "                        assert(k and d.n=='D')\n"
        "                        assert(debug.setlocal(co,level+1,2,guard('newD'))==k)\n"
        "                        expected[#expected+1]='newmid'\n"
        "                        expected[#expected+1]='newD'\n"
        "                    end\n"
        "                    collectgarbage()\n"
        "                    local closed,err=coroutine.close(co)\n"
        "                    assert(not closed and err==e)\n"
        "                    assert(table.concat(seen,',')==table.concat(expected,',')..',inner,outer',table.concat(seen,','))\n"
        "                end\n"
        "            end\n"
        "        end\n"
        "    end\n"
        "end\n")==LUA_OK);
    lua_close(L);
}

static void package_loader_callbacks(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "for _,mode in ipairs({'source','debug','strip'}) do\n"
        " local loader=function(name,data) local x=nil; return x.bad end\n"
        " if mode~='source' then loader=assert(load(string.dump(loader,mode=='strip'))) end\n"
        " package.searchers={function()return loader,53 end}\n"
        " local co=coroutine.create(require)\n"
        " local calls,returns=0,0\n"
        " debug.sethook(co,function(event)\n"
        "  local info=debug.getinfo(2,'fuSr')\n"
        "  if info.func==loader then\n"
        "   if event=='call' then\n"
        "    calls=calls+1\n"
        "    assert(info.what=='Lua' and info.nparams==2,mode..' params')\n"
        "    assert(info.ftransfer==1 and info.ntransfer==2,mode..' transfer')\n"
        "    assert(select(2,debug.getlocal(2,1))=='module',mode..' arg1')\n"
        "    assert(select(2,debug.getlocal(2,2))==53,mode..' arg2')\n"
        "    assert(debug.setlocal(2,1,'changed'))\n"
        "    assert(debug.setlocal(2,2,66))\n"
        "   elseif event=='return' then returns=returns+1 end\n"
        "  end\n"
        " end,'cr')\n"
        " local ok,err=coroutine.resume(co,'module')\n"
        " assert(not ok and err:find('attempt to index',1,true),tostring(err))\n"
        " assert(calls==1 and returns==0, mode..' count')\n"
        " assert(debug.getinfo(co,0,'f').func==loader,mode..' owner')\n"
        " assert(select(2,debug.getlocal(co,0,1))=='changed',mode..' slot1')\n"
        " assert(select(2,debug.getlocal(co,0,2))==66,mode..' slot2')\n"
        " assert(select(2,debug.getlocal(co,1,1))=='module',mode..' outer')\n"
        " assert(not coroutine.close(co))\n"
        "end\n"
    )==LUA_OK);
    assert(luaL_dostring(L,
        "local order=''\n"
        "local function loadmod()\n"
        " local a <close> = setmetatable({},{__close=function(_,e) order=order..'a'..e end})\n"
        " local b <close> = setmetatable({},{__close=function(_,e) order=order..'b'..e; error('y',0) end})\n"
        " error('x',0)\n"
        "end\n"
        "local reason=string.rep('!',1400)\n"
        "package.searchers={function() return reason end,function()\n"
        " local _,box=debug.getlocal(2,4)\n"
        " local mt=getmetatable(box)\n"
        " local old=mt.__close\n"
        " mt.__close=function(obj,e) if obj==box then order=order..'c'..e end; return old(obj,e) end\n"
        " return loadmod\n"
        "end}\n"
        "local co=coroutine.create(require)\n"
        "local ok,e=coroutine.resume(co,'module')\n"
        "assert(not ok and e=='x',tostring(e))\n"
        "assert(order=='','early close '..order)\n"
        "collectgarbage()\n"
        "local closed,why=coroutine.close(co)\n"
        "assert(not closed and why=='y',tostring(why))\n"
        "assert(order=='bxaycy',order)\n"
    )==LUA_OK);
    lua_close(L);
}

/* A direct failed Lua searcher or loader exposes its own registers.
 * The diagnostic follows them, including its operand name when present. */
static void package_lua_frame(void) {
    const char *setup[]={
        "package.searchers={function() return function() return 2+nil end end}",
        "local f=assert(load(string.dump(function() return 2+nil end,true))); "
        "package.searchers={function() return f end}",
        "calls=0; package.searchers={function(name) calls=calls+1; local x=nil; return x.foo end}"
    };
    for (int test=0;test<3;test++) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openlibs(L);
        assert(luaL_dostring(L,setup[test])==LUA_OK);
        lua_State *T=lua_newthread(L);
        lua_getglobal(T,"require");
        lua_pushliteral(T,"probe");
        int n=0;
        assert(lua_resume(T,L,1,&n)==LUA_ERRRUN);
        assert(n==(test==2 ? 6 : 4) && n==lua_gettop(T) && lua_rawequal(T,-1,-2));
        assert(lua_isnil(T,2));
        if (test==2) {
            assert(!strcmp(lua_tostring(T,1),"probe") && lua_isnil(T,3));
            assert(!strcmp(lua_tostring(T,4)," (local 'x')"));
            assert(lua_getglobal(L,"calls")==LUA_TNUMBER && lua_tointeger(L,-1)==1);
            lua_pop(L,1);
            lua_Debug ar;
            assert(lua_getstack(T,0,&ar));
            lua_newtable(T);
            assert(!strcmp(lua_setlocal(T,&ar,2),"x"));
            lua_gc(L,LUA_GCCOLLECT);
            assert(lua_istable(T,2));
        } else {
            assert(lua_isnil(T,1));
            assert(strstr(lua_tostring(T,-1),"attempt to perform arithmetic on a nil value"));
            if (test==1) assert(!strncmp(lua_tostring(T,-1),"?:?: ",5));
        }
        lua_Debug ar;
        assert(lua_getstack(T,1,&ar));
        assert(!strcmp(lua_getlocal(T,&ar,1),"(C temporary)"));
        assert(!strcmp(lua_tostring(T,-1),"probe"));
        lua_pop(T,1);
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_close(L);
    }
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "local n=0; package.searchers={function() return function() "
        "local guard <close> = setmetatable({},{__close=function(_,e) "
        "assert(type(e)=='string'); n=n+1 end}); return 2+nil end end}; "
        "assert(not pcall(require,'protected') and n==1); "
        "package.searchers={function() return function() return n+7 end end}; "
        "assert(coroutine.wrap(require)('ok')==8)"
    )==LUA_OK);
    lua_close(L);
}

static void resume_binary_type(void) {
    static const char expected[]="attempt to call a raw\xffname value";
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "direct=setmetatable({},{__name='raw\\255name'}); package.searchers={direct}"
    )==LUA_OK);
    for (int package=0;package<2;package++) {
        lua_State *T=lua_newthread(L);
        lua_getglobal(T,package ? "require" : "direct");
        lua_pushliteral(T,"absent");
        int n=0;
        assert(lua_resume(T,L,1,&n)==LUA_ERRRUN);
        assert(n==(package ? 8 : 4) && n==lua_gettop(T) && lua_rawequal(T,-1,-2));
        size_t size=0;
        const char *body=lua_tolstring(T,-1,&size);
        assert(body && size==sizeof(expected)-1 && !memcmp(body,expected,size));
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_pop(L,1);
    }
    lua_close(L);
}

/* On the sixteenth redirect luaD_precall inserts the new target
 * before the four-bit chain counter rejects it. Keep a distinct terminal
 * so omission cannot be hidden by repeated receivers in a cycle. */
static void resume_call_limit(void) {
    for (int count=15;count<=16;count++) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openlibs(L);
        lua_pushinteger(L,count);
        lua_setglobal(L,"depth");
        assert(luaL_dostring(L,
            "direct=false; if depth==16 then direct=function() error('entered') end end; "
            "for i=depth,1,-1 do direct=setmetatable({i},{__call=direct}) end"
        )==LUA_OK);
        lua_State *T=lua_newthread(L);
        lua_pushinteger(T,37);
        assert(lua_getglobal(T,"direct")==LUA_TTABLE);
        lua_pushliteral(T,"argument");
        int n=0;
        assert(lua_resume(T,L,1,&n)==LUA_ERRRUN);
        assert(n==count+5 && n==lua_gettop(T));
        assert(lua_tointeger(T,1)==37 && lua_rawequal(T,-1,-2));
        assert(!strcmp(lua_tostring(T,-3),"argument"));
        if (count==16) {
            assert(lua_isfunction(T,2));
            assert(!strcmp(lua_tostring(T,-1),"'__call' chain too long"));
        } else {
            assert(lua_isboolean(T,2) && !lua_toboolean(T,2));
            assert(!strcmp(lua_tostring(T,-1),"attempt to call a boolean value"));
        }
        lua_gc(L,LUA_GCCOLLECT);
        for (int i=0;i<count;i++) {
            assert(lua_rawgeti(T,3+i,1)==LUA_TNUMBER);
            assert(lua_tointeger(T,-1)==count-i);
            lua_pop(T,1);
        }
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_close(L);
    }
}

/* A rejected call leaves each attempted receiver below the name.
 * Lua inserts the sixteenth __call before reporting chain exhaustion. */
static void package_bad_searcher(void) {
    const char *setup[]={
        "package.searchers={false}",
        "package.searchers={setmetatable({},{__call=false})}",
        "local t={}; setmetatable(t,{__call=t}); package.searchers={t}",
        "package.searchers={function() return string.rep('!',1400) end,false}"
    };
    for (int test=0;test<4;test++) {
        lua_State *L=luaL_newstate();
        assert(L);
        luaL_openlibs(L);
        assert(luaL_dostring(L,setup[test])==LUA_OK);
        lua_State *T=lua_newthread(L);
        assert(lua_getglobal(T,"require")==LUA_TFUNCTION);
        lua_pushliteral(T,"absent");
        int n=0;
        assert(lua_resume(T,L,1,&n)==LUA_ERRRUN);
        assert(n==(test==2 ? 24 : test==1 ? 9 : 8) && lua_gettop(T)==n);
        lua_gc(L,LUA_GCCOLLECT);
        assert(lua_istable(T,2) && lua_istable(T,3) && lua_rawequal(T,1,-3));
        assert(lua_type(T,4)==(test==3 ? LUA_TUSERDATA : LUA_TLIGHTUSERDATA));
        assert(lua_rawequal(T,-1,-2));
        if (test==2) {
            assert(!strcmp(lua_tostring(T,-1),"'__call' chain too long"));
            for (int i=5;i<=21;i++) assert(lua_istable(T,i) && lua_rawequal(T,5,i));
        } else {
            assert(!strcmp(lua_tostring(T,-1),"attempt to call a boolean value"));
            assert(lua_isboolean(T,5) && !lua_toboolean(T,5));
            if (test==1) assert(lua_istable(T,6));
        }
        assert(lua_closethread(T,L)==LUA_ERRRUN);
        lua_close(L);
    }
}

static void package_failures(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "package.searchers={function() return 'miss' end}; "
        "local co=coroutine.create(require); local ok,err=coroutine.resume(co,'gone'); "
        "assert(not ok and err==[[module 'gone' not found:]]..'\\n\\tmiss'); "
        "collectgarbage(); "
        "local slots={'gone',package.loaded,package.searchers,'\\n\\tmiss',err}; "
        "for i=1,5 do local n,v=debug.getlocal(co,0,i); assert(n=='(C temporary)' and v==slots[i]) end; "
        "assert(debug.getlocal(co,0,6)==nil)"
    )==LUA_OK);
    for (int test=0;test<4;test++) {
        lua_State *T=lua_newthread(L);
        assert(lua_getglobal(T,"require")==LUA_TFUNCTION);
        if (test!=2) lua_pushliteral(T,"gone");
        if (test==1) assert(luaL_dostring(L,"package.searchers=false")==LUA_OK);
        if (test==3) assert(luaL_dostring(L,"debug.getregistry()._LOADED=nil")==LUA_OK);
        int n=0;
        int expected[]={6,5,4,5};
        assert(lua_resume(T,L,test!=2,&n)==LUA_ERRRUN);
        assert(n==expected[test] && lua_gettop(T)==n && lua_rawequal(T,-1,-2));
        if (test==0) {
            assert(lua_istable(T,2) && lua_istable(T,3));
            assert(!strcmp(lua_tostring(T,4),"\n\tmiss"));
        } else if (test==1) {
            assert(lua_istable(T,2) && lua_isboolean(T,3) && !lua_toboolean(T,3));
        } else if (test==2) {
            assert(!strcmp(lua_tostring(T,1),"string expected, got no value"));
            assert(!strcmp(lua_tostring(T,2),"require"));
        } else {
            assert(lua_isnil(T,2) && lua_rawequal(T,1,3));
        }
        lua_pop(L,1);
    }
    lua_close(L);
}

static void package_search_paths(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "local path=os.tmpname() "
        "local f=assert(io.open(path,'w')) "
        "assert(f:write('local =')) "
        "assert(f:close()) "
        "local searchers=package.searchers "
        "package.path,package.cpath=path,path "
        "local source,issue=pcall(searchers[2],'broken') "
        "local name='x\\255.y' "
        "local ok,err=pcall(searchers[3],name) "
        "local direct=assert(load(\"local n=...; local f=package.searchers[3](n)\",\"=direct\")) "
        "local ok2,err2=pcall(direct,name) "
        "local seen=0 "
        "debug.getregistry()._CLIBS=setmetatable({},{__index=function(t,k) "
        "    assert(k==path) "
        "    seen=seen+1 "
        "    collectgarbage() "
        "    if seen<4 then return io.stdout end "
        "end}) "
        "local known,root=pcall(searchers[4],name) "
        "local twice,legacy=pcall(searchers[4],'a-b.c') "
        "local fail,ordinary=pcall(searchers[4],'x.y') "
        "local hit=package.searchpath('missing;'..path,'?','') "
        "local _,why=package.searchpath('a.b','x?y','.',';') "
        "assert(os.remove(path)) "
        "local function header(k) return \"error loading module '\"..k..\"' from file '\"..path..\"':\\n\\t\" end "
        "local msg='dynamic libraries not enabled; check your Lua installation' "
        "assert(not source and issue:sub(1,#header('broken'))==header('broken')) "
        "assert(not ok and err==header(name)..msg) "
        "assert(not ok2 and err2=='direct:1: '..err) "
        "assert(known and root==\"no module '\"..name..\"' in file '\"..path..\"'\") "
        "assert(twice and legacy==\"no module 'a-b.c' in file '\"..path..\"'\") "
        "assert(not fail and ordinary==header('x.y')..msg and seen==4) "
        "assert(hit==path and why==\"no file 'xa'\\n\\tno file 'by'\") "
    )==LUA_OK);
    lua_close(L);
}

static void package_loadlib(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_LOADLIBK|LUA_DBLIBK,0);
    assert(lua_getglobal(L,"package")==LUA_TTABLE);
    assert(lua_getfield(L,1,"loadlib")==LUA_TFUNCTION);
    lua_pushliteral(L,"missing");
    lua_pushliteral(L,"*");
    ledger.reject_tag=LUA_TSTRING;
    assert(lua_pcall(L,2,3,0)==LUA_ERRMEM);
    ledger.reject_tag=0;
    lua_pop(L,2);
    /* Use the generic build. The entries are opaque registration tokens;
     * no dynamic loader receives a pointer or a path. */
    assert(lua_getfield(L,LUA_REGISTRYINDEX,"_CLIBS")==LUA_TTABLE);
    lua_pushlightuserdata(L,NULL);
    lua_setfield(L,1,"null");
    lua_pushlightuserdata(L,&ledger);
    lua_setfield(L,1,"light");
    lua_newuserdatauv(L,8,0);
    lua_setfield(L,1,"full");
    lua_setglobal(L,"catalog");
    assert(luaL_dostring(L,
        "local msg='dynamic libraries not enabled; check your Lua installation'; "
        "for _,path in ipairs{'missing','null','light','full'} do "
        "local known=path=='light' or path=='full'; "
        "local ok,why,kind=package.loadlib(path,'fn'); "
        "assert(ok==nil and why==msg and kind==(known and 'init' or 'absent')); "
        "if known then assert(package.loadlib(path..'\\0tail','*extra')==true) "
        "else assert(package.loadlib(path,'*')==nil) end end; "
        "local calls=0;setmetatable(catalog,{__index=function(t,k) "
        "calls=calls+1; collectgarbage(); return t.full end}); "
        "assert(package.loadlib('fresh','*')==true and calls==1); "
        "local ok,err=pcall(package.loadlib); "
        "assert(not ok and err==[[bad argument #1 to 'package.loadlib' (string expected, got no value)]]); "
        "ok,err=pcall(package.loadlib,'fresh'); "
        "assert(not ok and err==[[bad argument #2 to 'package.loadlib' (string expected, got no value)]]); "
        "assert(calls==1); "
        "local weak=setmetatable({catalog.full},{__mode='v'}); "
        "catalog.full=nil; collectgarbage(); collectgarbage(); assert(weak[1]==nil); "
        "debug.getregistry()._CLIBS=nil; ok,err=pcall(package.loadlib,'x','*'); "
        "assert(not ok and err=='attempt to index a nil value')"
    )==LUA_OK);
    lua_close(L);
    assert(!ledger.live);
}

static void package_closures(void) {
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_LOADLIBK|LUA_DBLIBK,0);
    assert(lua_getglobal(L,"package")==LUA_TTABLE);
    assert(lua_getglobal(L,"require")==LUA_TFUNCTION);
    lua_pushvalue(L,2);
    lua_setglobal(L,"first_require");
    lua_pushcfunction(L,luaopen_package);
    ledger.reject_tag=LUA_TFUNCTION;
    assert(lua_pcall(L,0,1,0)==LUA_ERRMEM);
    ledger.reject_tag=0;
    lua_pop(L,1);
    assert(lua_getglobal(L,"require")==LUA_TFUNCTION && lua_rawequal(L,2,-1));
    lua_pop(L,1);
    assert(luaopen_package(L)==1 && !lua_rawequal(L,1,3));
    assert(lua_getglobal(L,"require")==LUA_TFUNCTION && !lua_rawequal(L,2,4));
    lua_pushvalue(L,3);
    lua_setglobal(L,"second");
    assert(lua_getfield(L,1,"searchers")==LUA_TTABLE);
    assert(lua_getfield(L,3,"searchers")==LUA_TTABLE && !lua_rawequal(L,5,6));
    for (int i=0;i<=4;++i) {
        if (!i) {lua_pushvalue(L,2);lua_pushvalue(L,4);}
        else {lua_rawgeti(L,5,i);lua_rawgeti(L,6,i);}
        lua_CFunction entry=lua_tocfunction(L,7);
        assert(entry && entry==lua_tocfunction(L,8) && !lua_rawequal(L,7,8));
        assert(lua_upvalueid(L,7,1)!=lua_upvalueid(L,8,1));
        assert(!lua_getupvalue(L,7,2));
        const char *name=lua_getupvalue(L,7,1);
        assert(name && !*name && lua_rawequal(L,1,-1));
        lua_pushcclosure(L,entry,1);
        assert(lua_upvalueid(L,7,1)!=lua_upvalueid(L,9,1));
        if (i==0) lua_setglobal(L,"alias_require");
        else if (i==2) lua_setglobal(L,"alias_search");
        else lua_pop(L,1);
        assert(lua_getupvalue(L,8,1) && lua_rawequal(L,3,-1));
        assert(lua_setupvalue(L,7,1));
        lua_pop(L,2);
    }
    lua_settop(L,0);
    lua_gc(L,LUA_GCCOLLECT);
    assert(luaL_dostring(L,
        "package.path='A?Z'; second.path='B?Z'; second.cpath='C?Z'; "
        "local s=package.searchers; assert(s[2]('m')==[[no file 'BmZ']]); "
        "assert(alias_search('m')==[[no file 'AmZ']]); "
        "assert(s[3]('m')==[[no file 'CmZ']]); assert(s[4]('m.n')==[[no file 'CmZ']]); "
        "local registry=debug.getregistry(); local loaded,preload={},{}; "
        "registry._LOADED=loaded; registry._PRELOAD=preload; "
        "preload.x=function(name,data) assert(name=='x' and data==':preload:'); return 23 end; "
        "local value,where=alias_require('x'); assert(value==23 and where==':preload:'); "
        "assert(loaded.x==23 and package.loaded.x==nil and first_require('x')==23); "
        "local function search(k) return function(name,data) return k..name..data end,'!' end; "
        "package.searchers={function() return search('a') end}; "
        "second.searchers={function() return search('b') end}; "
        "assert(first_require('u')=='bu!' and require('v')=='bv!' and alias_require('w')=='aw!'); "
        "local weak=setmetatable({second},{__mode='v'}); "
        "second=nil; first_require=nil; require=nil; s=nil; collectgarbage(); collectgarbage(); "
        "assert(weak[1]==nil and alias_require('x')==23); "
        "package.path='A?\\0B?'; assert(alias_search('m')==[[no file 'Am']]); "
        "package.searchers={function(name) return preload[name] end}; "
        "preload['42']=function(name) return name end; "
        "assert(alias_require(42)=='42' and alias_require('42\\0tail')=='42'); "
        "package.searchers={function() return 43 end,function() return '\\254a\\0b' end}; "
        "local ok,err=pcall(alias_require,'z\\255'); "
        "assert(not ok and err==[[module 'z]]..'\\255'..[[' not found:]]..'\\n\\t43\\n\\t\\254a')"
    )==LUA_OK);
    lua_close(L);
    assert(!ledger.live);
}

/* Lua option errors retain arbitrary bytes. The guest file loaders
 * share io.open's C-string path convention in the virtual workspace. */
static void file_option_bytes(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "local f=assert(io.tmpfile())\n"
        "for _,fn in ipairs{f.seek,f.setvbuf} do\n"
        " local ok,msg=pcall(fn,f,\"\\255(\\0ignored\")\n"
        " assert(not ok and msg:find(\"invalid option '\\255('\",1,true))\n"
        " assert(not msg:find(\"ignored\",1,true))\n"
        "end\n"
        "assert(f:close())\n"
        "local path=\"lx-missing-\\255.lua\"\n"
        "local fn,msg=loadfile(path..\"\\0ignored\")\n"
        "assert(not fn and msg==\"cannot open \"..path..\": No such file or directory\")\n"
        "local ok,reason=pcall(dofile,path..\"\\0ignored\")\n"
        "assert(not ok and reason==msg)\n"
        "local temp=os.tmpname()\n"
        "local writer=assert(io.open(temp,\"w\"))\n"
        "local pos,err,code=writer:seek('set',-1)\n"
        "assert(not pos and err=='Invalid argument' and code==22 and writer:seek()==0)\n"
        "assert(writer:write(\"return 16\") and writer:close())\n"
        "assert(assert(loadfile(temp..\"\\0ignored\"))()==16)\n"
        "assert(dofile(temp..\"\\0ignored\")==16)\n"
        "assert(os.rename(temp..\"\\0suffix\",temp..\"\\0target\"))\n"
        "assert(os.remove(temp..\"\\0ignored\"))\n"
        "local ok,msg,code=os.remove(temp..\"\\0ignored\")\n"
        "assert(not ok and code==2 and msg==temp..\": No such file or directory\")\n"
        "ok,msg,code=os.rename(temp,temp)\n"
        "assert(not ok and code==2 and msg==\"No such file or directory\")\n"
        "ok,msg=pcall(os.rename,temp,false)\n"
        "assert(not ok and msg:find(\"#2 to 'os.rename' (string expected, got boolean)\",1,true))\n"
        "ok,msg=pcall(os.remove)\n"
        "assert(not ok and msg:find(\"#1 to 'os.remove' (string expected, got no value)\",1,true))\n"
    )==LUA_OK);
    lua_close(L);
}

static void file_workspace_seeks(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "local name=os.tmpname()\n"
        "for _,mode in ipairs{\"r\",\"r+\",\"w+\",\"a+\"} do\n"
        "    local seed=assert(io.open(name,\"w\"))\n"
        "    assert(seed:write(\"abc\") and seed:close())\n"
        "    local a=assert(io.open(name,mode))\n"
        "    local b=assert(io.open(name,\"a+\"))\n"
        "    local len=mode==\"w+\" and 0 or 3\n"
        "    assert(a:seek(\"end\")==len)\n"
        "    assert(b:write(\"xyz\") and b:flush())\n"
        "    assert(a:seek(\"end\")==len+3)\n"
        "    assert(a:seek(\"end\",-2)==len+1 and a:read(\"a\")==\"yz\")\n"
        "    assert(b:close())\n"
        "    local c=assert(io.open(name,\"w\"))\n"
        "    assert(c:write(\"A\") and c:close())\n"
        "    assert(a:seek(\"end\")==1 and a:seek(\"set\")==0 and a:read(\"a\")==\"A\")\n"
        "    assert(a:close())\n"
        "end\n"
        "local a=assert(io.open(name,\"a+\"))\n"
        "local b=assert(io.open(name,\"a\"))\n"
        "for _=1,2 do\n"
        "    assert(b:write(\"B\") and b:flush())\n"
        "    assert(a:write(\"A\") and a:flush())\n"
        "end\n"
        "assert(b:close() and a:close())\n"
        "local reader=assert(io.open(name,\"r+\"))\n"
        "local writer=assert(io.open(name,\"a\"))\n"
        "assert(writer:write(\"!\") and writer:close())\n"
        "assert(reader:read(\"a\")==\"ABABA!\" and reader:close())\n"
        "assert(os.remove(name))\n"
        "local buffered=os.tmpname()\n"
        "local output=assert(io.open(buffered,\"w\"))\n"
        "assert(output:setvbuf(\"full\",4096) and output:write(\"private\"))\n"
        "assert(not pcall(output.seek,output,\"invalid\"))\n"
        "assert(not pcall(output.seek,output,\"cur\",false))\n"
        "assert(not pcall(output.setvbuf,output,\"invalid\"))\n"
        "assert(not pcall(output.setvbuf,output,\"line\",false))\n"
        "local check=assert(io.open(buffered,\"r\"))\n"
        "assert(check:read(\"a\")==\"\" and check:close())\n"
        "assert(output:flush() and output:close())\n"
        "check=assert(io.open(buffered,\"r\"))\n"
        "assert(check:read(\"a\")==\"private\" and check:close())\n"
        "assert(os.remove(buffered))\n"
    )==LUA_OK);
    lua_close(L);
}

static void file_workspace_aliases(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    luaL_openlibs(L);
    assert(luaL_dostring(L,
        "local from,to=os.tmpname(),os.tmpname()\n"
        "local function read(f)\n"
        "    assert(f:seek(\"set\")==0)\n"
        "    return f:read(\"a\")\n"
        "end\n"
        "local function put(name,text)\n"
        "    local f=assert(io.open(name,\"w\"))\n"
        "    assert(f:write(text) and f:close())\n"
        "end\n"
        "put(from,\"left\")\n"
        "put(to,\"right\")\n"
        "local src=assert(io.open(from,\"a+\"))\n"
        "local displaced=assert(io.open(to,\"a+\"))\n"
        "local alias=assert(io.open(to,\"a+\"))\n"
        "assert(os.rename(from,from))\n"
        "assert(os.rename(from,to))\n"
        "put(from,\"new\")\n"
        "assert(src:write(\"!\") and src:flush())\n"
        "assert(displaced:write(\"?\") and displaced:flush())\n"
        "assert(read(alias)==\"right?\")\n"
        "assert(alias:write(\".\") and alias:flush())\n"
        "assert(read(displaced)==\"right?.\")\n"
        "assert(read(src)==\"left!\")\n"
        "local r=assert(io.open(from,\"r\"))\n"
        "assert(read(r)==\"new\" and r:close())\n"
        "local target=assert(io.open(to,\"r\"))\n"
        "assert(read(target)==\"left!\" and target:close())\n"
        "assert(os.remove(to))\n"
        "assert(src:write(\"#\") and src:flush())\n"
        "assert(not io.open(to,\"r\"))\n"
        "put(to,\"fresh\")\n"
        "assert(read(src)==\"left!#\")\n"
        "assert(src:close() and displaced:close() and alias:close())\n"
        "r=assert(io.open(to,\"r\"))\n"
        "assert(read(r)==\"fresh\" and r:close())\n"
        "assert(os.remove(from) and os.remove(to))\n"
        "local p=os.tmpname()\n"
        "local w=assert(io.open(p,\"w\"))\n"
        "assert(w:write(\"abc\") and w:close())\n"
        "local old=assert(io.open(p,\"r\"))\n"
        "do\n"
        " local a=assert(io.open(p,\"a\"))\n"
        " assert(a:setvbuf(\"full\",4096))\n"
        " assert(a:write(\"!\"))\n"
        " assert(os.remove(p))\n"
        "end\n"
        "local fresh=assert(io.open(p,\"w\"))\n"
        "assert(fresh:write(\"new\") and fresh:close())\n"
        "collectgarbage(\"collect\")\n"
        "collectgarbage(\"collect\")\n"
        "assert(old:seek(\"set\")==0)\n"
        "assert(old:read(\"a\")==\"abc!\")\n"
        "local f=assert(io.open(p,\"r\"))\n"
        "assert(f:read(\"a\")==\"new\")\n"
        "assert(f:close() and old:close() and os.remove(p))\n"
    )==LUA_OK);
    lua_close(L);
}

/* Length queries share the array hint. A __len result changes neither
 * the table nor the preferred raw border. */
static int hinted_length_method(lua_State *L) {
    assert(lua_gettop(L)==2 && lua_rawequal(L,1,2));
    lua_pushstring(L,"73");
    return 1;
}

static void hinted_table_lengths(void) {
    lua_State *L=luaL_newstate();
    assert(L);
    lua_createtable(L,16,4);
    for (int i=1; i<=15; i+=7) {
        lua_pushboolean(L,1);
        lua_rawseti(L,1,i);
    }
    assert(lua_rawlen(L,1)==8);
    lua_pushnil(L);
    lua_rawseti(L,1,8);
    lua_pushboolean(L,0);
    lua_rawseti(L,1,7);
    lua_len(L,1);
    assert(lua_isinteger(L,-1) && lua_tointeger(L,-1)==7);
    lua_pop(L,1);
    assert(luaL_len(L,1)==7 && lua_gettop(L)==1);
    lua_createtable(L,0,1);
    lua_pushcfunction(L,hinted_length_method);
    lua_setfield(L,2,"__len");
    lua_setmetatable(L,1);
    lua_len(L,1);
    assert(lua_type(L,-1)==LUA_TSTRING && lua_tointeger(L,-1)==73);
    lua_pop(L,1);
    assert(luaL_len(L,1)==73 && lua_rawlen(L,1)==7 && lua_gettop(L)==1);
    lua_pop(L,1);

    /* A contiguous tail has just one border after the array, even
     * though there is another before the first occupied slot. */
    lua_createtable(L,8,16);
    for (int i=4; i<=13; ++i) {
        lua_pushinteger(L,i);
        lua_rawseti(L,1,i);
    }
    assert(lua_rawlen(L,1)==13 && luaL_len(L,1)==13);
    lua_pushnil(L);
    lua_rawseti(L,1,13);
    assert(lua_rawlen(L,1)==12 && lua_gettop(L)==1);
    lua_close(L);
}

static void fresh_library_quotas(void) {
    hinted_table_lengths();
    file_workspace_seeks();
    file_workspace_aliases();
    file_option_bytes();
    closure_quotas();
    package_reentry();
    package_frames();
    package_arguments();
    package_failures();
    package_nested_failure();
    package_buffer_failure();
    native_comparison_failure();
    edited_comparison_failure();
    format_callback_slots();
    partial_format_close();
    partial_substitution_close();
    live_substitution_close();
    format_changed_arguments();
    inline_substitution_slots();
    partial_pack_close();
    substitution_box_slots();
    substitution_box_close();
    number_payloads();
    comparison_boundaries();
    comparison_status();
    math_comparison_slots();
    math_comparison_gc();
    package_peer_failure();
    package_loader_callbacks();
    package_nested_closers();
    package_nested_peer();
    package_nested_reentry();
    package_lua_frame();
    resume_binary_type();
    resume_call_limit();
    package_bad_searcher();
    package_search_paths();
    package_loadlib();
    package_closures();
    metatable_capacity();
    io_quotas();
    lua_State *ordinary=luaL_newstate();
    assert(ordinary);
    lua_gc(ordinary,LUA_GCCOLLECT);
    stack_counts(ordinary,NULL);
    lua_close(ordinary);
    random_quotas();
    library_metatables();
    Ledger ledger={0};
    lua_State *L=lua_newstate(tracked_alloc,&ledger,1);
    assert(L);
    lua_gc(L,LUA_GCCOLLECT);
    stack_counts(L,&ledger);
    userdata_counts(L,&ledger);
    external_keys(L);
    short_aliases(L,&ledger);
    prototype_aliases(L,&ledger);
    exported_counts(L);
    lua_pushliteral(L,"fresh");
    assert(!lua_getmetatable(L,-1));
    lua_pop(L,1);
    lua_pushcfunction(L,open_math_selected);
    ledger.reject=1;
    assert(lua_pcall(L,0,0,0)==LUA_ERRMEM);
    assert(!strcmp(lua_tostring(L,-1),"not enough memory"));
    ledger.reject=0;
    lua_pop(L,1);
    assert(lua_getglobal(L,"math")==LUA_TNIL);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE)==LUA_TNIL);
    lua_pop(L,2);
    luaL_openselectedlibs(L,0,0);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_PRELOAD_TABLE)==LUA_TTABLE);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE)==LUA_TNIL);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,"_IO_output")==LUA_TNIL);
    lua_pop(L,3);
    lua_pushcfunction(L,luaopen_math);
    ledger.reject=1;
    assert(lua_pcall(L,0,1,0)==LUA_ERRMEM);
    ledger.reject=0;
    lua_pop(L,1);
    luaL_openselectedlibs(L,LUA_MATHLIBK,0);
    assert(lua_getglobal(L,"math")==LUA_TTABLE);
    ledger.reject=1;
    const void *module=lua_topointer(L,1);
    assert(module);
    ledger.reject=0;
    lua_pushnil(L);
    lua_setfield(L,1,"abs");
    assert(luaopen_math(L)==1 && !lua_rawequal(L,1,2));
    assert(lua_getfield(L,2,"abs")==LUA_TFUNCTION);
    lua_pop(L,2);
    luaL_openselectedlibs(L,LUA_MATHLIBK,0);
    assert(lua_getglobal(L,"math")==LUA_TTABLE && lua_topointer(L,-1)==module);
    assert(lua_getfield(L,-1,"abs")==LUA_TNIL);
    lua_settop(L,0);
    assert(luaopen_string(L)==1);
    lua_pushliteral(L,"text");
    assert(lua_getmetatable(L,-1));
    assert(lua_getfield(L,-1,"__index")==LUA_TTABLE && lua_rawequal(L,1,-1));
    lua_pop(L,1);
    assert(luaopen_string(L)==1 && !lua_rawequal(L,1,4));
    assert(lua_getmetatable(L,2) && !lua_rawequal(L,3,-1));
    assert(lua_getfield(L,-1,"__index")==LUA_TTABLE && lua_rawequal(L,4,-1));
    lua_settop(L,0);
    lua_newtable(L);
    lua_pushvalue(L,1);
    lua_rawseti(L,LUA_REGISTRYINDEX,LUA_RIDX_GLOBALS);
    /* The cached module still needs a slot in the new globals.
     * Refusing its first hash node must leave the module reusable. */
    if (sizeof(void *)==8) {
        lua_pushcfunction(L,open_math_selected);
        ledger.deny_part=24;
        assert(lua_pcall(L,0,0,0)==LUA_ERRMEM);
        ledger.deny_part=0;
        assert(ledger.denied==24);
        lua_pop(L,1);
        assert(lua_getglobal(L,"math")==LUA_TNIL);
        lua_pop(L,1);
        luaL_openselectedlibs(L,LUA_MATHLIBK,0);
        assert(lua_getglobal(L,"math")==LUA_TTABLE && lua_topointer(L,-1)==module);
        lua_pop(L,1);
    }
    luaL_openselectedlibs(L,LUA_GLIBK|LUA_LOADLIBK,0);
    assert(lua_getglobal(L,"_G")==LUA_TTABLE && lua_rawequal(L,1,-1));
    assert(lua_getglobal(L,"require")==LUA_TFUNCTION);
    assert(lua_getglobal(L,"package")==LUA_TTABLE);
    assert(lua_getfield(L,-1,"loaded")==LUA_TTABLE);
    assert(lua_getfield(L,LUA_REGISTRYINDEX,LUA_LOADED_TABLE)==LUA_TTABLE);
    assert(lua_rawequal(L,-1,-2));
    lua_close(L);
    assert(!ledger.live);
}
