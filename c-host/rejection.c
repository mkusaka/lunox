/* Inject a host-protocol rejection after C has acquired a resource.
 * This tests the adapter's unwind path independently of the Rust VM. */
#define LUNOX_ENTRY "rejecting_peer"
#include "client.c"
#include <assert.h>
#include <stddef.h>

typedef union { size_t bytes; max_align_t alignment; } Prefix;
static size_t live, disposals, deny, attempts, fail_step;

static void *tracked(void *ud, void *p, size_t old, size_t bytes) {
    (void)ud;
    Prefix *block=p ? (Prefix *)p-1 : NULL;
    if (block) assert(block->bytes==old);
    if (!bytes) {
        if (block) --live;
        free(block);
        return NULL;
    }
    if (++attempts==fail_step || bytes==deny) return NULL;
    if (!block) ++live;
    block=realloc(block,sizeof(*block)+bytes);
    assert(block);
    block->bytes=bytes;
    return block+1;
}

static void *dispose(void *ud, void *p, size_t old, size_t bytes) {
    (void)ud;
    assert(p && !bytes && old==6);
    free(p);
    ++disposals;
    return NULL;
}

/* A diagnostic larger than the drain buffer exercises multiple reads.
 * Each subsequent request also checks that the stream stayed framed. */
void run_vm(void (*ready)(uintptr_t,int), uintptr_t token,
            int (*pending)(uintptr_t), uintptr_t state, uintptr_t low, uintptr_t high) {
    uintptr_t here=(uintptr_t)&token;
    assert((!low && !high) || (low<here && here<high && high-low>=(8u<<20)));
    if (!state) {
        /* A real fallback pthread must publish its measured interval.
         * libc may reuse an even larger cached stack. */
        assert(low && high-low>=(8u<<20));
        return;
    }
    (void)pending;
    (void)state;
    int pair[2];
    assert(!socketpair(AF_UNIX,SOCK_STREAM,0,pair));
    ready(token,pair[0]);
    int fd=pair[1];
    int64_t next=GLOBALS_ID+1, child=0, retries=0;
    char error[8193];
    memset(error,'!',sizeof(error));
    for (;;) {
        char op[16];
        int64_t words[3];
        assert(transfer(fd,op,sizeof(op),0) && transfer(fd,words,sizeof(words),0));
        if (!strcmp(op,"finish")) {
            assert(child==2 && retries==2);
            break;
        }
        if (!strcmp(op,"newthread") || !strcmp(op,"emergency")) {
            int64_t result=0;
            if (!strcmp(op,"newthread")) {
                assert(child==retries);
                result=++child;
            } else {
                assert(++retries==child);
            }
            int64_t reply[]={0,result,0};
            assert(transfer(fd,reply,sizeof(reply),1));
            continue;
        }
        if (!strcmp(op,"context")) {
            assert(!words[0] && words[1]==1 && !words[2]);
            continue;
        }
        if (!strcmp(op,"display")) {
            int64_t id=words[0];
            unsigned char tag=LUA_TTABLE;
            int64_t plan[]={LX_DISPLAY,id,1};
            assert(transfer(fd,plan,sizeof(plan),1) && transfer(fd,&tag,1,1));
            assert(transfer(fd,op,sizeof(op),0) && transfer(fd,words,sizeof(words),0));
            assert(!strcmp(op,"pointertext") && words[0]==id && !words[1]);
            assert(words[2]>=0 && words[2]<64);
            int64_t done[]={0,0,words[2]};
            char text[64];
            assert(transfer(fd,text,(size_t)words[2],0));
            assert(transfer(fd,done,sizeof(done),1) && transfer(fd,text,(size_t)words[2],1));
            continue;
        }
        if (!strcmp(op,"literal")) {
            int64_t plan[]={LX_FIXED_LITERAL,11,8,42};
            assert(transfer(fd,plan,sizeof(plan),1));
            assert(transfer(fd,op,sizeof(op),0) && transfer(fd,words,sizeof(words),0));
            assert(!strcmp(op,"literalready") && !words[1] && !words[2]);
            int64_t done[]={0,words[0],0};
            assert(transfer(fd,done,sizeof(done),1));
            continue;
        }
        if (!strcmp(op,"cursor")) {
            int64_t plan[]={LX_NEW_PATTERN,576,0};
            assert(transfer(fd,plan,sizeof(plan),1));
            assert(transfer(fd,op,sizeof(op),0) && transfer(fd,words,sizeof(words),0));
            assert(!strcmp(op,"matchready") && !words[1] && !words[2]);
            int64_t done[]={0,words[0],0};
            assert(transfer(fd,done,sizeof(done),1));
            continue;
        }
        if (!strcmp(op,"produce")) {
            int64_t id=words[0];
            int64_t plan[]={LX_STRING_COPY,id,sizeof(error)};
            assert(transfer(fd,plan,sizeof(plan),1));
            assert(transfer(fd,error,sizeof(error),1));
            assert(transfer(fd,op,sizeof(op),0) && transfer(fd,words,sizeof(words),0));
            assert(!strcmp(op,"objectready") && !words[1] && !words[2]);
            assert(!words[0] || words[0]==id);
            int64_t done[]={0,words[0],0};
            assert(transfer(fd,done,sizeof(done),1));
            continue;
        }
        if (!strcmp(op,"rehash")) {
            int64_t id=words[0], commit=words[1];
            int64_t plan[]={LX_BEGIN_RESIZE,id,16,96,40};
            assert(transfer(fd,plan,sizeof(plan),1));
            assert(transfer(fd,op,sizeof(op),0) && transfer(fd,words,sizeof(words),0));
            assert(!strcmp(op,"objectready") && !words[1] && !words[2]);
            if (words[0]) {
                assert(words[0]==id);
                int64_t result[]={LX_END_RESIZE,commit ? id : -id,0};
                assert(transfer(fd,result,sizeof(result),1));
            }
            int64_t done[]={0,words[0],0};
            assert(transfer(fd,done,sizeof(done),1));
            continue;
        }
        if (!strcmp(op,"tablelayout")) {
            int64_t reply[]={0,next,16,64,128};
            assert(transfer(fd,reply,sizeof(reply),1));
            continue;
        }
        if (!strcmp(op,"closure")) {
            assert(words[0]>0 && words[1]==1 && !words[2]);
            int64_t response[]={LX_ERROR,LUA_ERRMEM,sizeof(error)};
            assert(transfer(fd,response,sizeof(response),1));
            assert(transfer(fd,error,sizeof(error),1));
            continue;
        }
        int64_t id=0;
        assert(words[2]>0 && words[2]<=8 && transfer(fd,&id,(size_t)words[2],0));
        if (!strcmp(op,"tablecommit")) assert(id==next++);
        else if (!strcmp(op,"external")) assert(words[2]==5);
        else assert((!strcmp(op,"ud") || !strcmp(op,"readud")) && words[2]==8 && id>0);
        int64_t response[]={-1,0,sizeof(error)};
        assert(transfer(fd,response,sizeof(response),1));
        assert(transfer(fd,error,sizeof(error),1));
    }
    int64_t ack[3]={0};
    assert(transfer(fd,ack,sizeof(ack),1));
    close(fd);
}

static int noop_callback(lua_State *L) { (void)L; return 0; }

static void rejected(lua_State *L, int tag) {
    size_t before=live;
    jmp_buf scope;
    L->handler=&scope;
    if (!setjmp(scope)) {
        if (tag==LUA_TSTRING) lua_pushexternalstring(L,strdup("hello"),5,dispose,NULL);
        else if (tag==LUA_TUSERDATA) lua_newuserdatauv(L,16384,7);
        else if (tag==LUA_TFUNCTION) lua_pushcclosure(L,noop_callback,1);
        else lua_createtable(L,64,128);
        abort();
    }
    L->handler=NULL;
    assert(live==before);
}

static void rehash(lua_State *L) {
    size_t before=live;
    uint64_t layout[]={48,22};
    int64_t id=256;
    assert(register_constructor(L,id,0,layout,NULL));
    ObjectAddress *address=(ObjectAddress *)*identity_slot(L,id);
    assert(address && live==before+3);
    void *hash=address->capacity[0].data,*array=address->capacity[1].data;
    /* Reject each reservation in turn, then simulate VM rollback. */
    size_t failures[]={96,40,0};
    for (size_t i=0; i<3; ++i) {
        deny=failures[i];
        assert(request(L,"rehash",id,0,NULL,0)==(deny ? 0 : id));
        assert(live==before+3);
        assert(address->capacity[0].data==hash && address->capacity[1].data==array);
    }
    assert(request(L,"rehash",id,1,NULL,0)==id);
    assert(address->capacity[0].bytes==96 && address->capacity[1].bytes==40);
    array=address->capacity[1].data;
    deny=40;
    assert(request(L,"rehash",id,1,NULL,0)==id);
    assert(address->capacity[1].data==array);
    deny=0;
    release_identity(L,identity_slot(L,id));
    assert(live==before);
}

/* A reused VM slot receives a new wire ID before old releases arrive.
 * Make every ID collide and exercise both signs of the newest node. */
static void delayed_identity_release(lua_State *L, int function) {
    size_t before=live;
    uint64_t layout[]={8,16},closure[]={8,1};
    int64_t fresh=INT64_MAX, missing=fresh-HOST_BUCKETS;
    int64_t older=missing-HOST_BUCKETS, first=older-HOST_BUCKETS;
    assert(register_constructor(L,first,0,layout,NULL));
    /* The second table capacity is not a valid closure kind. */
    assert(!register_constructor(L,older,1,layout,NULL));
    assert(!*identity_slot(L,older));
    assert(register_constructor(L,older,1,closure,NULL));
    deny=sizeof(ObjectAddress);
    assert(!register_constructor(L,missing,0,layout,NULL));
    deny=0;
    assert(register_constructor(L,fresh,function,function ? closure : layout,NULL));
    Identity *saved=*identity_slot(L,fresh);
    assert(saved && saved->id==(function ? -fresh : fresh));
    release_identity(L,identity_slot(L,older));
    release_identity(L,identity_slot(L,missing));
    release_identity(L,identity_slot(L,first));
    release_identity(L,identity_slot(L,older));
    assert(*identity_slot(L,fresh)==saved);
    release_identity(L,identity_slot(L,fresh));
    assert(live==before);
}

/* Fail light-userdata catalog growth before crossing into libc. The
 * worker must receive one complete reply and the stream stays untouched. */
static void reject_marker(lua_State *L) {
    static unsigned char keys[INITIAL_HANDLES];
    size_t before=live,n=shared(L)->npointers;
    assert(shared(L)->pointer_capacity==INITIAL_HANDLES);
    for (size_t i=n;i<INITIAL_HANDLES;i++) assert(try_pointer_handle(L,&keys[i])<0);
    int pair[2];
    assert(!socketpair(AF_UNIX,SOCK_STREAM,0,pair));
    lua_State view={.main=L,.fd=pair[0]};
    char text[]="abc";
    FILE *f=fmemopen(text,3,"r");
    assert(f);
    deny=2*INITIAL_HANDLES*sizeof(uintptr_t);
    input_reply(&view,1,f,1,NULL,NULL);
    deny=0;
    char name[16];
    int64_t result[3];
    assert(transfer(pair[1],name,sizeof(name),0));
    assert(transfer(pair[1],result,sizeof(result),0));
    assert(!strcmp(name,"stdin") && result[0]==-1 && !result[1] && !result[2]);
    assert(ftell(f)==0 && getc(f)=='a');
    assert(!fclose(f) && !close(pair[0]) && !close(pair[1]));
    assert(shared(L)->npointers==INITIAL_HANDLES && live==before);
    shared(L)->npointers=n;
}

static void reject_callbacks(lua_State *L) {
    lua_State view={.main=L};
    /* Use the local stubs only as distinct function addresses. */
    assert(2*INITIAL_HANDLES<sizeof(natives)/sizeof(*natives));
    assert(!shared(L)->count && callback_storage(&view)==L->stack.data);
    assert(!((uintptr_t)callback_storage(L)%_Alignof(lua_CFunction)));
    for (size_t n=INITIAL_HANDLES; n<=2*INITIAL_HANDLES; n*=2) {
        for (size_t i=0;i<n;++i)
            assert(try_callback_handle(&view,natives[i])==(int64_t)i+1);
        size_t before=live;
        unsigned char *storage=callback_storage(L);
        deny=2*n*sizeof(lua_CFunction);
        assert(!try_callback_handle(L,natives[n]));
        assert(live==before && callback_storage(&view)==storage);
        assert(shared(L)->count==n && shared(L)->callback_capacity==n);
        for (size_t i=0;i<n;++i)
            assert(callback_address(&view,(int64_t)i+1)==natives[i]);
        deny=0;
        assert(try_callback_handle(&view,natives[n])==(int64_t)n+1);
        assert(shared(L)->callback_capacity==2*n);
        assert(callback_storage(L)!=L->stack.data);
    }
}

static void reject_read_box(lua_State *L) {
    size_t before=live;
    ReadBox *box=NULL;
    assert(begin_read(L,&box,2048)==1 && live==before+2);
    assert(!expose_read(L,box) && !box->header.id && !L->handler);
    drop_read(L,box);
    assert(live==before);
    box=NULL;
    assert(begin_read(L,&box,2048)==1);
    int64_t id=publish_userdata(L,&box->header,sizeof(*box),sizeof(HostObject));
    size_t old=box->buffer.bytes;
    deny=aux_capacity(2048,LUAL_BUFFERSIZE,old,INT64_MAX);
    assert(deny>old && grow_read(L,&box,2048)==-1);
    deny=0;
    assert(!box && live==before+1);
    HostObject *saved=*object_slot(L,id);
    Capacity *payload=(Capacity *)(saved+1);
    assert(!saved->offset && !payload->data && !payload->bytes);
    dispose_handle(L,id);
    assert(live==before);
}

static int worker_attempts, worker_refusals;

static int refuse_worker(pthread_t *thread, const pthread_attr_t *attr,
                         void *(*entry)(void *), void *arg) {
    size_t size;
    assert(thread && entry==vm_entry && arg);
    assert(!pthread_attr_getstacksize(attr,&size));
    assert(worker_attempts<3 && size==((32u<<20)>>worker_attempts));
    return ++worker_attempts<=worker_refusals ? EAGAIN : 0;
}

static int fallback_worker(pthread_t *thread, const pthread_attr_t *attr,
                           void *(*entry)(void *), void *arg) {
    int err=refuse_worker(thread,attr,entry,arg);
    return err ? err : pthread_create(thread,attr,entry,arg);
}

static void worker_retries(void) {
    pthread_attr_t attr;
    pthread_t thread;
    Startup startup;
    assert(!pthread_attr_init(&attr));
    for (worker_refusals=0;worker_refusals<=3;++worker_refusals) {
        worker_attempts=0;
        int err=create_worker(&thread,&attr,&startup,refuse_worker);
        assert(err==(worker_refusals==3 ? EAGAIN : 0));
        assert(worker_attempts==(worker_refusals==3 ? 3 : worker_refusals+1));
    }
    startup.state=NULL;
    for (worker_refusals=1;worker_refusals<=2;++worker_refusals) {
        worker_attempts=0;
        assert(!create_worker(&thread,&attr,&startup,fallback_worker));
        assert(worker_attempts==worker_refusals+1);
        assert(!pthread_join(thread,NULL));
    }
    pthread_attr_destroy(&attr);
}

int main(void) {
    worker_retries();
    for (uintptr_t size=8u<<20;size<=32u<<20;size*=2) {
        uintptr_t base=UINTPTR_MAX-size;
        assert(worker_interval(base,size,UINTPTR_MAX-1));
        assert(!worker_interval(base,size,UINTPTR_MAX));
        assert(!worker_interval(base+1,size,UINTPTR_MAX-1));
        assert(!worker_interval(base,size,base+size/2));
        assert(worker_interval(base,size,base+size/2+1));
    }
    assert(!worker_interval(0,8u<<20,7000000));
    assert(!worker_interval(1,(8u<<20)-1,7000000));
    assert(reply_frame_fits(LX_RESERVE_FINALIZERS,1000000,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_RESERVE_FINALIZERS,-1000000,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESERVE_FINALIZERS,0,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESERVE_FINALIZERS,INT64_MIN,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESERVE_FINALIZERS,-1000001,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESERVE_FINALIZERS,1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_UPVALUES,3,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_UPVALUES,0,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_UPVALUES,3,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_UPVALUES,3,2,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_UPVALUE_CELL,1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_UPVALUE_CELL,0,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_UPVALUE_CELL,1,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_READ_TEXT,2,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_READ_TEXT,3,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_READ_TEXT,2,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_CHILD,3,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CHILD,1,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CHILD,3,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_FINISH,1,2,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_FINISH,3,2,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_FINISH,0,2,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_FINISH,2,2,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_FINISH,1,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_CODE,3,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_CODE,1,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CODE,0,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CODE,2,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CODE,3,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CODE,3,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_LEXER,1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_LEXER,3,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_LEXER,0,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_LEXER,2,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_LEXER,3,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_CACHE,3,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CACHE,2,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_CACHE,3,1,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_PARSER_RESIZE,3,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_RESIZE,2,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_PARSER_RESIZE,3,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_RESERVE_FRAMES,1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESERVE_FRAMES,0,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESERVE_FRAMES,1000001,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_CALL,1,24,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_CALL,1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_OPEN_FORMAT,1025,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_OPEN_FORMAT,1024,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_OPEN_FORMAT,1025,7,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_GROW_FORMAT,1537,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_GROW_FORMAT,INT64_MAX,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_GROW_FORMAT,1537,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_END_FORMAT,1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_END_FORMAT,1,1536,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_END_FORMAT,0,1536,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_END_FORMAT,1,40,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_END_FORMAT,1,1536,1,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_CANCEL_FRAME,1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_CANCEL_FRAME,INT64_MAX,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_CANCEL_FRAME,0,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_CANCEL_FRAME,-1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_CANCEL_FRAME,1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_CANCEL_FRAME,1,8,1,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_RESET_FRAMES,0,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_RESET_FRAMES,INT64_MAX,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESET_FRAMES,-1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESET_FRAMES,1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RESET_FRAMES,1,0,1,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_RETAIN_FRAME,0,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_RELEASE_FRAME,1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RETAIN_FRAME,-1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RELEASE_FRAME,-1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RETAIN_FRAME,1025,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_RELEASE_FRAME,1025,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_SCRATCH_RESULT,1025,1025,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_SCRATCH_RESULT,1025,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_SCRATCH_RESULT,1025,1024,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_SCRATCH_RESULT,1024,1024,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_SCRATCH_RESULT,1025,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_SCRATCH_RESULT,INT64_MAX,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_BEGIN_RESULT,1025,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_BEGIN_RESULT,1024,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_BEGIN_RESULT,1025,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_BEGIN_RESULT,INT64_MAX,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_STRING_COPY,1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_FIXED_LITERAL,0,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_FIXED_LITERAL,0,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_BUFFERED_INPUT,-1,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_BUFFERED_INPUT,1024,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_BUFFERED_INPUT,0,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_BUFFERED_INPUT,1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_WRITE_STRING,-1,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_WRITE_STRING,-1,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_WRITE_STRING,1,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(write_binding_valid(-1,2051,2051) && write_binding_valid(2,2051,2051));
    assert(!write_binding_valid(1,2051,2051) && !write_binding_valid(-1,2051,2050));
    assert(reply_frame_fits(LX_FILE_OPERATION,0,16,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_FILE_OPERATION,0,8,0,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_DONE,0,0,1,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(LX_END_RESIZE,1,0,0,LUNOX_PAYLOAD_LIMIT));
    assert(reply_frame_fits(LX_END_RESIZE,-1,0,1,LUNOX_PAYLOAD_LIMIT));
    assert(!reply_frame_fits(INT64_MAX,0,0,0,LUNOX_PAYLOAD_LIMIT));
    /* Fail each successive startup reservation once. Retrying before
     * initialization finished would incorrectly publish a new state. */
    for (fail_step=1; fail_step<=56; ++fail_step) {
        attempts=0;
        assert(!lua_newstate(tracked,NULL,1) && !live && attempts==fail_step);
    }
    fail_step=0;
    lua_State *L=lua_newstate(tracked,NULL,1);
    assert(L);
    reject_marker(L);
    reject_callbacks(L);
    reject_read_box(L);
    for (int i=1; i<=2; ++i) {
        size_t initial=live;
        fail_step=attempts+i;
        lua_State *child=lua_newthread(L);
        fail_step=0;
        assert(child && child->tid==i && live==initial+2);
        release_thread(L,i);
        assert(live==initial);
    }
    Identity *roots[HOST_BUCKETS];
    memcpy(roots,shared(L)->identities,sizeof(roots));
    delayed_identity_release(L,0);
    delayed_identity_release(L,1);
    rehash(L);
    size_t before=live;
    static const char payload[]="xxabcdefghijklmnopqrstuvwxyz0123456789ABCDEF";
    FixedInput part={NULL,payload,9,sizeof(payload)};
    FixedInput tail={&part,"",9+sizeof(payload),1};
    assert(request(L,"literal",0,0,NULL,0)==-1);
    deny=sizeof(External);
    assert(!exchange(L,"literal",0,0,NULL,0,NULL,NULL,&tail));
    assert(live==before);
    deny=0;
    int64_t literal=exchange(L,"literal",0,0,NULL,0,NULL,NULL,&tail);
    assert(literal>0 && live==before+1);
    External *entry=*external_slot(L,literal);
    assert(entry->data==payload+2 && entry->len==42);
    dispose_handle(L,-literal);
    assert(live==before && !disposals);
    deny=sizeof(ObjectAddress);
    request(L,"display",17,0,NULL,0);
    assert(!L->length && live==before && !*identity_slot(L,17));
    deny=0;
    request(L,"display",17,0,NULL,0);
    char text[64];
    snprintf(text,sizeof(text),"%p",(void *)identity(L,17,LUA_TTABLE));
    assert(L->length && !strcmp(text,L->data));
    release_identity(L,identity_slot(L,17));
    before=live;
    deny=userdata_bytes(0,_Alignof(HostAlign),576);
    assert(!request(L,"cursor",0,0,NULL,0) && live==before);
    deny=0;
    int64_t cursor=request(L,"cursor",0,0,NULL,0);
    assert(cursor>0 && live==before+1);
    HostObject *state=*object_slot(L,cursor);
    assert(state && state->bytes==state->offset+576);
    dispose_handle(L,cursor);
    assert(live==before);
    deny=string_allocation(8193);
    assert(!request(L,"produce",130,0,NULL,0) && live==before && !*copy_slot(L,130));
    deny=0;
    assert(request(L,"produce",258,0,NULL,0)==258 && live==before+1);
    Buffer *copy=*copy_slot(L,258);
    assert(copy && copy->len==8193);
    const char *bytes=copy->bytes+copy_prefix(copy->len);
    assert(bytes[0]=='!' && bytes[8192]=='!' && !bytes[8193]);
    size_t stored=0;
    assert(published_bytes(L,258,&stored)==bytes && stored==8193);
    assert(copy->len>40 && bytes==copy->bytes+8);
    release_copy(L,copy_slot(L,258));
    assert(live==before && (*copy_slot(L,2))->id==2);
    /* Force bucket reuse even for monotonically increasing handles. */
    for (size_t i=1; i<=300; ++i) {
        rejected(L,LUA_TSTRING);
        rejected(L,LUA_TUSERDATA);
        rejected(L,LUA_TTABLE);
        rejected(L,LUA_TFUNCTION);
        assert(disposals==i);
        for (size_t j=0; j<HOST_BUCKETS; ++j)
            assert(!shared(L)->objects[j] && !shared(L)->external[j] && shared(L)->identities[j]==roots[j]);
    }
    lua_close(L);
    assert(!live);
    puts("host rejection rollback passed");
}
