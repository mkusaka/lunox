// Native levels at the entry points that only a C client reaches: a callee
// under lua_pcallk, lua_callk and lua_pcall, yielding and closing behind
// each, up to the level limit. Compared with the reference by c-host.sh.
#include <assert.h>
#include <stdio.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

static int kdone(lua_State *L,int status,lua_KContext ctx) {
    lua_pushinteger(L,status);
    lua_insert(L,(int)ctx+1);
    return lua_gettop(L)-(int)ctx;
}
static int pk(lua_State *L) {
    int n=lua_gettop(L);
    int status=lua_pcallk(L,n-1,LUA_MULTRET,0,0,kdone);
    return kdone(L,status,0);
}
static int xk(lua_State *L) { /* handler, f, args */
    int n=lua_gettop(L);
    int status=lua_pcallk(L,n-2,LUA_MULTRET,1,1,kdone);
    return kdone(L,status,1);
}
static int cdone(lua_State *L,int status,lua_KContext ctx) {
    (void)status;(void)ctx;
    return lua_gettop(L);
}
static int ck(lua_State *L) {
    int n=lua_gettop(L);
    lua_callk(L,n-1,LUA_MULTRET,0,cdone);
    return lua_gettop(L);
}
static int pc(lua_State *L) {
    int n=lua_gettop(L);
    int status=lua_pcall(L,n-1,LUA_MULTRET,0);
    lua_pushinteger(L,status);
    lua_insert(L,1);
    return lua_gettop(L);
}
static int shut(lua_State *L) {
    lua_State *co=lua_tothread(L,1);
    lua_pushinteger(L,lua_closethread(co,L));
    return 1;
}
/* Mark every argument to be closed, then return or raise. The list runs
 * once each, newest first, also when a method raises or closes its thread. */
static int lists(lua_State *L) {
    int raise=lua_toboolean(L,1), n=lua_gettop(L);
    for(int i=2;i<=n;i++) lua_toclose(L,i);
    if(raise) { lua_pushliteral(L,"raised"); return lua_error(L); }
    return 0;
}
/* Park with a close list, by a yield or behind lua_callk. A reset of the
 * thread runs the list one native level up, as it does for a Lua frame. */
static int parkdone(lua_State *L,int status,lua_KContext ctx) { (void)L;(void)status;(void)ctx; return 0; }
static int park(lua_State *L) {
    int called=lua_isfunction(L,1), n=lua_gettop(L);
    for(int i=called?2:1;i<=n;i++) lua_toclose(L,i);
    if(called) { lua_pushvalue(L,1); lua_callk(L,0,0,0,parkdone); return 0; }
    return lua_yieldk(L,0,0,parkdone);
}
/* Suspend directly from a C metamethod, then raise the resumed object. */
static int add_error(lua_State *L,int status,lua_KContext ctx) {
    assert(status==LUA_YIELD && ctx==53);
    assert(lua_gettop(L)==3);
    return lua_error(L);
}
static int add_pause(lua_State *L) {
    assert(lua_gettop(L)==2 && lua_istable(L,1) && lua_tointeger(L,2)==7);
    lua_pushliteral(L,"metamethod pause");
    return lua_yieldk(L,1,53,add_error);
}
static const char *chunk =
"local function d() local n=0 local t=setmetatable({}, {__index=function(t,k) n=n+1 return t[k] end}) pcall(function() return t.x end) return n end\n"
"local function short(e) return (tostring(e):gsub('\\n.*',''):gsub('^.-:%d+: ','')) end\n"
"local function body(y)\n"
"  print('c', d())\n"
"  local t=setmetatable({}, {__add=function() y(1) return d() end})\n"
"  local r=t+1 print('add', r, d())\n"
"  for k in pairs(setmetatable({}, {__pairs=function() y(2) print('in-pairs', d()) return next,{1},nil end})) do y(3) print('iter', d()) end\n"
"  print('inner', pcall(function() y(4) return d() end))\n"
"  print('inner-err', pcall(function() local a<close> =setmetatable({}, {__close=function() y(5) print('close', d()) end}) y(6) error('boom',0) end))\n"
"  print('after', d())\n"
"  return 'ok', d()\n"
"end\n"
"local function drive(name, f)\n"
"  local co=coroutine.create(f) local i=0\n"
"  while coroutine.status(co)=='suspended' do i=i+1 print(name, i, coroutine.resume(co)) end\n"
"end\n"
"local function y(v) coroutine.yield(v) end\n"
"print('plain', d())\n"
"drive('pk', function() print('a', d()) print('b', pk(body, y)) print('g', d()) return d() end)\n"
"drive('ck', function() print('a', d()) print('b', ck(body, y)) print('g', d()) return d() end)\n"
"drive('xk', function() print('a', d()) print('b', xk(function(m) print('h', d()) return m end, body, y)) print('g', d()) print('x', xk(function(m) print('h', short(m), d()) return 'H' end, function() y(1) y(d()) error('late') end)) return d() end)\n"
"drive('pkerr', function() print(pk(function() y(1) print(d()) error('e1',0) end)) print(d()) print(pk(function() print(pk(function() y(2) error('e2',0) end)) y(3) print(d()) error('e3',0) end)) return d() end)\n"
"drive('ckerr', function() print(pcall(function() ck(function() y(1) print(d()) error('e4',0) end) end)) return d() end)\n"
"drive('pc', function() print(pc(function() return d() end)) print(pc(function() print(pcall(y,1)) print(d()) error('e5',0) end)) return d() end)\n"
"print('pc-main', pc(function() print(d()) error('m') end)) print(d())\n"
/* A protected C continuation catches a resumed C metamethod failure.
 * The message handler performs another protected reentry while the
 * failing operation and its close list are still live. */
"for _, strip in ipairs{false,true} do\n"
"  local trace, token, replacement = {}, {}, {}\n"
"  local function body(t, close) local resource <close> = close; return t + 7 end\n"
"  if strip then body=assert(load(string.dump(body,true))) end\n"
"  local t=setmetatable({}, {__add=add_pause})\n"
"  local resource=setmetatable({}, {__close=function(_, e)\n"
"    assert(e==replacement); trace[#trace+1]='close'\n"
"  end})\n"
"  local co=coroutine.create(function()\n"
"    return xk(function(e)\n"
"      assert(e==token); trace[#trace+1]='handler'\n"
"      local before=d()\n"
"      local status, value, inside=pc(function() return replacement, d() end)\n"
"      assert(status==0 and value==replacement and d()==before)\n"
"      print('protected reentry', before, inside)\n"
"      local failed, failure=pc(function() error(token,0) end)\n"
"      assert(failed==2 and failure==token and d()==before)\n"
"      return value\n"
"    end, body, t, resource)\n"
"  end)\n"
"  local ok, pause=coroutine.resume(co)\n"
"  assert(ok and pause=='metamethod pause' and #trace==0)\n"
"  collectgarbage('collect')\n"
"  local before=d()\n"
"  local resumed, status, value=coroutine.resume(co,token)\n"
"  assert(resumed and status==2 and value==replacement, tostring(resumed)..':'..tostring(status))\n"
"  assert(table.concat(trace,',')=='handler,close' and d()==before)\n"
"end\n"
"-- close a thread suspended behind each boundary\n"
"for _, f in ipairs{pk, ck} do\n"
"  local co=coroutine.create(function() local o<close> =setmetatable({}, {__close=function() print('outer close', d()) end}) f(function() local a<close> =setmetatable({}, {__close=function() print('inner close', d()) end}) pcall(function() local b<close> =setmetatable({}, {__close=function() print('deep close', d()) end}) y(1) end) end) end)\n"
"  print(coroutine.resume(co)) print(coroutine.close(co)) print(d())\n"
"end\n"
"local co=coroutine.create(function() local a <close> = setmetatable({}, {__close=function() print('closethread', d()) end}) y(1) end)\n"
"print(coroutine.resume(co)) print(pcall(pcall, shut, co)) print(d())\n"
"local function tbc(tag, f) return setmetatable({}, {__close=function(_,e) print('ran', tag, short(e)) if f then f() end end}) end\n"
"local bad=function() error('bad',0) end\n"
"print(pcall(lists, false, tbc(1), tbc(2), tbc(3)))\n"
"print(pcall(lists, true, tbc(1), tbc(2), tbc(3)))\n"
"print(pcall(lists, false, tbc(1), tbc(2, bad), tbc(3)))\n"
"for _, raise in ipairs{false, true} do\n"
"  local co=coroutine.create(function() local o <close> = tbc('outer') lists(raise, tbc(1), tbc(2, function() coroutine.close() end), tbc(3)) end)\n"
"  print(coroutine.resume(co)) print(coroutine.status(co))\n"
"end\n"
"-- recursion through each boundary to the C level limit\n"
"for _, e in ipairs{{'pk',pk}, {'ck',ck}, {'pc',pc}} do\n"
"  local name,f=e[1],e[2]\n"
"  local n=0\n"
"  local function r() n=n+1 local res={f(r)} if f==pk then if res[1]~=0 then error(res[2],0) end elseif f==pc then if res[1]~=0 then error(res[2],0) end end end\n"
"  local ok,e=pcall(r) print('limit', name, n, ok, short(e)) print(d())\n"
"  n=0\n"
"  local co=coroutine.create(r) local ok,e=coroutine.resume(co) print('colimit', name, n, ok, short(e)) print(d()) print(coroutine.close(co))\n"
"  -- near the limit, yield behind the boundary and resume from a shallow level\n"
"  for _, k in ipairs{150, 190, 196} do\n"
"    local m=0\n"
"    local function q() m=m+1 if m<k then local res={f(q)} return table.unpack(res) end y(m) print('deep', d()) return m end\n"
"    local co=coroutine.create(q)\n"
"    local res={coroutine.resume(co)} print('near', name, k, m, res[1], short(res[2]))\n"
"    res={coroutine.resume(co)} print('near2', name, k, res[1], short(res[2]), res[3]~=nil) print(d())\n"
"  end\n"
"end\n"
"-- nested resume through a boundary\n"
"n=0 local function r2() n=n+1 local res={pk(function() local co=coroutine.create(r2) local ok,e=coroutine.resume(co) if not ok then error(e,0) end end)} if res[1]~=0 then error(res[2],0) end end\n"
"local ok,e=pcall(r2) print('resume-pk-limit', n, short(e)) print(d())\n"
"-- close lists owned by a parked C function, reset near the level limit\n"
"local function nest(k, f) if k==0 then return f() end local res={pcall(nest,k-1,f)} if not res[1] then error(res[2],0) end return table.unpack(res,2) end\n"
"local function owner(mode, tag) local co=coroutine.create(function() local o <close> = tbc(tag..' outer') local a, b = tbc(tag..' 1'), tbc(tag..' 2', function() print('in', d()) end) if mode=='yield' then park(a, b) else park(function() y(1) end, a, b) end end) coroutine.resume(co) return co end\n"
"for _, mode in ipairs{'yield', 'call'} do for _, k in ipairs{0, 150, 193, 194, 195, 196, 197, 198} do\n"
"  local co=owner(mode, mode..' '..k) local res={pcall(nest, k, function() return coroutine.close(co) end)} print('parked', mode, k, res[1], res[2], short(res[3]), coroutine.status(co))\n"
"  co=owner(mode, mode..' shut '..k) res={pcall(nest, k, function() return shut(co) end)} print('parked-shut', mode, k, res[1], short(res[2]), coroutine.status(co))\n"
"end end\n"
;
int main(void) {
    setvbuf(stdout,NULL,_IONBF,0);
    lua_State *L=luaL_newstate();
    luaL_openlibs(L);
    lua_register(L,"pk",pk); lua_register(L,"ck",ck); lua_register(L,"pc",pc); lua_register(L,"xk",xk);
    lua_register(L,"shut",shut);
    lua_register(L,"lists",lists);
    lua_register(L,"park",park);
    lua_register(L,"add_pause",add_pause);
    if(luaL_dostring(L,chunk)) { printf("error %s\n",lua_tostring(L,-1)); return 1; }
    lua_close(L);
    return 0;
}
