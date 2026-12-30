/* A Linux cookie stream exposes the VM cursor without copying the file
 * or granting access to paths outside the virtual workspace. Only the
 * calling host thread may use a stream, while its userdata is rooted. */
typedef struct VirtualFile {
    struct VirtualFile *next;
    lua_State *main;
    int64_t id;
    luaL_Stream *view;
    FILE *file;
    int detaching,temporary;
} VirtualFile;

/* The VM handles these operations before normal request dispatch. Under
 * a stdio lock there must be no Lua errors, callbacks or GC. */
static int64_t file_exchange(VirtualFile *f,const char *op,int64_t arg,
                             const char *input,size_t len,char *output) {
    if (f->detaching) { errno=EBADF; return -1; }
    unsigned char header[40]={0};
    int fd=f->main->fd;
    int64_t words[]={f->id,arg,(int64_t)len};
    memcpy(header,op,strlen(op));
    memcpy(header+16,words,sizeof(words));
    if (!transfer(fd,header,sizeof(header),1) ||
        !transfer(fd,(void *)input,len,1) ||
        !transfer(fd,words,sizeof(words),0)) abort();
    int64_t result=words[1], size=words[2];
    if (words[0] || !file_reply_fits(output!=NULL,arg,result,size)) abort();
    if (size && !transfer(fd,output,(size_t)size,0)) abort();
    if (result>=0) return result;
    errno=result>=-4095 ? (int)-result : EIO;
    return -1;
}

static ssize_t file_read(void *cookie,char *buf,size_t len) {
    if (!len) return 0;
    return (ssize_t)file_exchange(cookie,"vread",(int64_t)file_chunk(len),
                                  NULL,0,buf);
}

static ssize_t file_write(void *cookie,const char *buf,size_t len) {
    size_t used=0;
    while (used<len) {
        size_t chunk=file_chunk(len-used);
        int64_t n=file_exchange(cookie,"vwrite",0,buf+used,chunk,NULL);
        if (n<0) break;
        if ((size_t)n!=chunk) abort();
        used+=chunk;
    }
    return (ssize_t)used;
}

static int file_seek(void *cookie,off64_t *offset,int whence) {
    char origin=(char)whence;
    int64_t pos=file_exchange(cookie,"vseek",*offset,&origin,1,NULL);
    if (pos<0) return -1;
    *offset=pos;
    return 0;
}

static int file_close(void *cookie) {
    VirtualFile *f=cookie;
    f->view->f=NULL;
    f->view->closef=NULL;
    f->file=NULL;
    return f->detaching ? 0 : (int)file_exchange(f,"vclose",0,NULL,0,NULL);
}

static int file_closef(lua_State *L) {
    luaL_Stream *view=luaL_checkudata(L,1,LUA_FILEHANDLE);
    if (!view->f) return luaL_error(L,"attempt to use a closed file");
    for (VirtualFile *f=shared(L)->virtual_files; f; f=f->next) {
        if (f->view==view && f->temporary) {
            int result=fclose(f->file), error=errno;
            f->file=NULL;
            view->f=NULL;
            view->closef=NULL;
            if (file_exchange(f,"vclose",0,NULL,0,NULL)<0)
                return luaL_fileresult(L,0,NULL);
            errno=error;
            return luaL_fileresult(L,result==0,NULL);
        }
    }
    return luaL_fileresult(L,fclose(view->f)==0,NULL);
}

/* A detach can happen while the worker is awaiting an acknowledgement,
 * or after its transport has closed. Never start a request here. */
static void detach_file(lua_State *L,int64_t id) {
    VirtualFile **slot=&shared(L)->virtual_files;
    while (*slot && (*slot)->id!=id) slot=&(*slot)->next;
    if (!*slot) return;
    VirtualFile *f=*slot;
    *slot=f->next;
    f->detaching=1;
    if (f->file) fclose(f->file);
    f->view->f=NULL;
    f->view->closef=NULL;
    client_resize(L,f,sizeof(*f),0);
}

static int attach_file(lua_State *L,int64_t id,luaL_Stream *view,int temporary) {
    VirtualFile *f=constructor_alloc(L,0,sizeof(*f));
    if (!f) return 0;
    lua_State *main=owner(L);
    *f=(VirtualFile){shared(main)->virtual_files,main,id,view,NULL,0,temporary};
    shared(main)->virtual_files=f;
    if (temporary) {
        /* A pathless, state-local descriptor. Using stdio directly lets
         * unchanged plugins mix Lua calls with fileno, read and lseek. */
        int fd=memfd_create("lunox",MFD_CLOEXEC);
        if (fd>=0) f->file=fdopen(fd,"w+b");
        if (!f->file) {
            int error=errno ? errno : EIO;
            if (fd>=0) close(fd);
            detach_file(L,id);
            return -error;
        }
    } else {
        cookie_io_functions_t io={file_read,file_write,file_seek,file_close};
        f->file=fopencookie(f,"r+",io);
    }
    if (!f->file || (!temporary && setvbuf(f->file,NULL,_IONBF,0))) {
        detach_file(L,id);
        return 0;
    }
    *view=(luaL_Stream){f->file,file_closef};
    return 1;
}

/* Only a host-created userdata explicitly assigned the file metatable
 * through the C API can reach this path. The host owns its stream. */
static luaL_Stream *foreign_view(lua_State *L,int64_t id) {
    HostObject *obj=*object_slot(L,id);
    if (!stream_payload_fits(obj->bytes,obj->offset)) abort();
    return (luaL_Stream *)((unsigned char *)obj+obj->offset);
}

static void foreign_reply(lua_State *L,int64_t id) {
    luaL_Stream *view=foreign_view(L,id);
    int64_t active=view->closef && view->f;
    /* A caller wrapper may borrow a VM file. The foreign session can
     * service its restricted vread/vwrite/vseek requests synchronously. */
    unsigned char reply[40]="foreign";
    memcpy(reply+16,&active,8);
    if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
}

static int foreign_close(lua_State *L,int64_t id) {
    luaL_Stream *view=foreign_view(L,id);
    lua_CFunction closef=view->closef;
    view->closef=NULL;
    return closef ? closef(L) : 0;
}

/* Never dispatch a nested operation on a cookie while Rust is waiting. */
static FILE *temporary_stream(lua_State *L,int64_t id) {
    if (id<0 && id!=INT64_MIN) {
        luaL_Stream *view=foreign_view(L,-id);
        if (!view->f || !view->closef) abort();
        return view->f;
    }
    for (VirtualFile *f=shared(L)->virtual_files; f; f=f->next) {
        if (f->id==id && f->temporary && f->file) return f->file;
    }
    abort();
}

static const char *published_bytes(lua_State *L,int64_t wire,size_t *size) {
    StringId id=string_id(wire);
    switch (id.kind) {
    case STRING_COPY: {
        Buffer *copy=*copy_slot(L,id.handle);
        if (!copy) abort();
        *size=copy->len;
        return copy->bytes+copy_prefix(copy->len);
    }
    case STRING_EXTERNAL: {
        External *ext=*external_slot(L,id.handle);
        *size=ext->len;
        return ext->data;
    }
    case STRING_EMPTY: *size=0; return "";
    case STRING_OOM: return memory_error_text(L,size);
    case STRING_MISSING: abort();
    }
    abort();
}

/* A stdio callback may issue balanced API requests. Consume the whole
 * binding first. The VM roots the converted value through both writes. */
static void print_reply(lua_State *L,int64_t wire,size_t len) {
    if (wire) {
        int64_t binding[2];
        if (len!=sizeof(binding) || !transfer(L->fd,binding,len,0)) abort();
        const char *text=published_bytes(L,wire,&len);
        if (!print_binding_valid(wire,binding[0],binding[1],len)) abort();
        if (binding[1]) fwrite("\t",1,1,stdout);
        fwrite(text,1,len,stdout);
    } else {
        if (len) abort();
        fwrite("\n",1,1,stdout);
        fflush(stdout);
    }
    unsigned char reply[40]="temporary";
    if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
}

static int write_string(lua_State *L,FILE *file,size_t len,int64_t *written) {
    int64_t binding[2];
    if (len!=sizeof(binding) || !transfer(L->fd,binding,len,0)) abort();
    const char *data=published_bytes(L,binding[0],&len);
    if (!write_binding_valid(binding[0],binding[1],len)) abort();
    errno=0;
    size_t count=fwrite(data,1,len,file);
    if (count>len) abort();
    *written=(int64_t)count;
    return count<len ? stream_error(errno) : 0;
}

static void temporary_reply(lua_State *L,int64_t id,int64_t status,size_t len) {
    FILE *file=id ? temporary_stream(L,id) : NULL;
    int64_t result=0,written=0;
    errno=0;
    if (status==LX_WRITE_STRING) {
        if (!file) abort();
        result=-write_string(L,file,len,&written);
    } else if (status==LX_WRITE_FILE) {
        if (!file) abort();
        result=-drain_counted(L,len,file,&written);
    } else {
        int64_t op[2];
        if (len!=sizeof(op) || !transfer(L->fd,op,len,0)) abort();
        if (!id) {
            FILE *streams[]={stdin,stdout,stderr};
            int role=standard_operation(op[0],&op[0]);
            if (role<0) abort();
            file=streams[role];
        }
        errno=0;
        if (op[0]>=0 && op[0]<=2) {
            int modes[]={SEEK_SET,SEEK_CUR,SEEK_END};
            if (fseeko(file,(off_t)op[1],modes[op[0]])) result=-1;
            else result=ftello(file);
        } else if (op[0]==3) result=fflush(file) ? -1 : 0;
        else if (op[0]==4) result=id<0 ? 0 : ftello(file);
        else if (op[0]==5 && id<0) result=0;
        else if (op[0]==5) {
            struct stat info;
            result=fstat(fileno(file),&info) ? -1 : info.st_size;
        } else if (op[0]>=6 && op[0]<=8) {
            int modes[]={_IONBF,_IOFBF,_IOLBF};
            result=setvbuf(file,NULL,modes[op[0]-6],(size_t)op[1]) ? -1 : 0;
        } else abort();
        if (result<0) result=-stream_error(errno);
    }
    unsigned char reply[40]="temporary";
    memcpy(reply+16,&result,8);
    memcpy(reply+24,&written,8);
    if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
}
