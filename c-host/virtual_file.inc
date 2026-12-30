/* A Linux cookie stream exposes the VM cursor without copying the file
 * or granting access to paths outside the virtual workspace. Only the
 * calling host thread may use a stream, while its userdata is rooted. */
typedef struct VirtualFile {
    struct VirtualFile *next;
    lua_State *main;
    int64_t id;
    luaL_Stream *view;
    FILE *file;
    int detaching;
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
    return luaL_fileresult(L,fclose(view->f)==0,NULL);
}

/* A detach can happen while the worker is awaiting an acknowledgement,
 * or after its transport has closed. Never start a request here. */
static void detach_file(lua_State *L,int64_t id) {
    VirtualFile **slot=&owner(L)->virtual_files;
    while (*slot && (*slot)->id!=id) slot=&(*slot)->next;
    if (!*slot) return;
    VirtualFile *f=*slot;
    *slot=f->next;
    f->detaching=1;
    if (f->file) fclose(f->file);
    client_resize(L,f,sizeof(*f),0);
}

static int attach_file(lua_State *L,int64_t id,luaL_Stream *view) {
    VirtualFile *f=constructor_alloc(L,0,sizeof(*f));
    if (!f) return 0;
    lua_State *main=owner(L);
    *f=(VirtualFile){main->virtual_files,main,id,view,NULL,0};
    main->virtual_files=f;
    cookie_io_functions_t io={file_read,file_write,file_seek,file_close};
    f->file=fopencookie(f,"r+",io);
    if (!f->file || setvbuf(f->file,NULL,_IONBF,0)) {
        detach_file(L,id);
        return 0;
    }
    *view=(luaL_Stream){f->file,file_closef};
    return 1;
}
