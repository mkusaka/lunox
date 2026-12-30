local function check()
    -- Stripping removes lexical names, but leaves field constants intact.
    local stripped = debug.getinfo(1, "S").source == "=?"
    local alias = table.move
    local m = {alias, copy = alias, ['prefix\0suffix'] = alias}
    local t = setmetatable({}, {__index=table})
    local function fails(call,name,n)
        local ok,why = pcall(call)
        if stripped and (name == "alias" or name == "forwarded") then name = "?" end
        local what = "bad argument #"..n.." to '"..name.."' (number expected, got boolean)"
        assert(not ok and why:find(what,1,true), tostring(why))
    end
    fails(function() table.move({},false,1,2) end, 'move', 2)
    fails(function() alias({},false,1,2) end, 'alias', 2)
    fails(function() m.copy({},false,1,2) end, 'copy', 2)
    fails(function() m[1]({},false,1,2) end, 'integer index', 2)
    local key = 'copy'
    fails(function() m[key]({},false,1,2) end, '?', 2)
    fails(function() return m[1]({},false,1,2) end, 'integer index', 2)
    fails(function() return m[key]({},false,1,2) end, '?', 2)
    fails(function() m['prefix\0suffix']({},false,1,2) end, 'prefix', 2)
    fails(function() t:move(false,1,2) end, 'move', 1)
    fails(function() return table.move({},false,1,2) end, 'move', 2)
    fails(function() return alias({},false,1,2) end, 'alias', 2)
    fails(function() return m.copy({},false,1,2) end, 'copy', 2)
    fails(function() return t:move(false,1,2) end, 'move', 1)

    -- A branch evaluating an argument does not hide a previous read.
    -- A branch selecting the callee has no single lexical field name.
    local flag = false
    fails(function() m.copy({},flag and 1 or false,1,2) end, 'copy', 2)
    fails(function() return m.copy({},flag and 1 or false,1,2) end, 'copy', 2)
    fails(function() (flag and m.copy or table.move)({},false,1,2) end, 'table.move', 2)

    local forwarded = setmetatable({}, {__call=alias})
    local methods = {copy=forwarded}
    fails(function() forwarded(false,1,2) end, 'forwarded', 1)
    fails(function() return forwarded(false,1,2) end, 'forwarded', 1)
    fails(function() return methods.copy(false,1,2) end, 'copy', 1)
    local nested = setmetatable({}, {__call=forwarded})
    local function reason(call,expected)
        local ok,why = pcall(call)
        assert(not ok and why:find(expected,1,true), tostring(why))
    end
    reason(function() return methods:copy(false,1,2) end,
           "calling 'copy' on bad self (number expected, got table)")
    reason(function() return nested(false,1,2) end,
           "bad extra argument #2 to '"..(stripped and "?" or "nested").."' (number expected, got table)")

    -- Native tail calls retain the same protection and resumption path.
    local function pause()
        return coroutine.yield('paused')
    end
    local co = coroutine.create(pause)
    local ok, tag = coroutine.resume(co)
    assert(ok and tag=='paused')
    local resumed, a, b = coroutine.resume(co,17,19)
    assert(resumed and a==17 and b==19 and coroutine.status(co)=='dead')

    local function traceback_site(f, expected)
        local ok, message = xpcall(f, debug.traceback)
        assert(not ok and message:match('\n\t([^\n]+)') == "[C]: in "..expected, message)
    end
    local alias_move = table.move
    local method = {copy=alias_move}
    traceback_site(function() return table.move({},false) end, "field 'move'")
    traceback_site(function() return alias_move({},false) end, stripped and "upvalue '?'" or "upvalue 'alias_move'")
    traceback_site(function() return method:copy(false) end, "method 'copy'")
    traceback_site(function() return type() end, stripped and "field 'type'" or "global 'type'")
    method.abcdefghijklmnopqrstuvwxyz0123456789abcdef = alias_move
    traceback_site(function() return method:abcdefghijklmnopqrstuvwxyz0123456789abcdef(false) end,
                   "field 'abcdefghijklmnopqrstuvwxyz0123456789abcdef'")

    method["co\0py"] = alias_move
    traceback_site(function() return method["co\0py"]({},false) end, "field 'co'")
    method["ab\0cd"] = function()
        local info=debug.getinfo(1,"n")
        assert(info.name=="ab" and info.namewhat=="field")
    end
    method["ab\0cd"]()
    method["\255xx"] = function()
        local info=debug.getinfo(1,"n")
        assert(info.name=="\255xx" and info.namewhat=="field")
        assert(debug.traceback():find("in field '\255xx'",1,true))
    end
    method["\255xx"]()

    traceback_site(table.move, "function 'table.move'")
    local function guest() error("failure",0) end
    local function unnamed(label)
        local ok,msg=xpcall(guest,debug.traceback)
        assert(not ok and msg:find(": in function '"..label.."'",1,true),msg)
    end
    _G.test_frame=guest
    unnamed("test_frame")
    _G.test_frame=nil
    package.loaded.test_module={run=guest}
    unnamed("test_module.run")
    package.loaded.test_module=guest
    unnamed("test_module")
    package.loaded.test_module=nil
    local registry=debug.getregistry()
    local saved=registry._LOADED
    registry._LOADED={test_override={renamed=guest}}
    unnamed("test_override.renamed")
    registry._LOADED=saved

    -- getinfo exposes lexical names only. A traceback may subsequently
    -- find an unlabelled callback through the loaded module registry.
    local events={}
    debug.sethook(function(event)
        local info=debug.getinfo(2,"nf")
        if info.func==table.move then
            events[#events+1]=event..":"..tostring(info.name)..":"..info.namewhat
        end
    end,"cr")
    assert(pcall(table.move,{},1,0,1))
    local m=table.move
    m({},1,0,1)
    local function body() return m({},1,0,1) end
    body()
    debug.sethook()
    local seen=table.concat(events,",")
    local names = stripped
        and "call:move:field,return:move:field,call:?:upvalue,return:?:upvalue"
        or "call:m:local,return:m:local,call:m:upvalue,return:m:upvalue"
    assert(seen=="call:nil:,return:nil:,"..names,seen)

    local redirected=setmetatable({},{__call=table.move})
    traceback_site(function() return redirected(false) end,
                   stripped and "upvalue '?'" or "upvalue 'redirected'")
    local calls={}
    debug.sethook(function(event)
        local info=debug.getinfo(2,"nftr")
        if info.func==table.move then
            calls[#calls+1]=event..":"..tostring(info.name)..":"..info.namewhat..
                ":"..info.extraargs..":"..info.ntransfer
        end
    end,"cr")
    redirected(1,0,1)
    local function forward() return redirected(1,0,1) end
    forward()
    debug.sethook()
    local trace=table.concat(calls,",")
    local expected = stripped
        and "call:nil::1:4,return:nil::1:1,call:?:upvalue:1:4,return:?:upvalue:1:1"
        or "call:redirected:local:1:4,return:redirected:local:1:1,"..
            "call:redirected:upvalue:1:4,return:redirected:upvalue:1:1"
    assert(trace==expected,trace)

    local pause=setmetatable({},{__call=coroutine.yield})
    local task=coroutine.create(function() return pause(11) end)
    local ok,receiver,n=coroutine.resume(task)
    assert(ok and receiver==pause and n==11)
    local done,left,right=coroutine.resume(task,31,41)
    assert(done and left==31 and right==41 and coroutine.status(task)=="dead")

    local cursor=setmetatable({},{__call=pairs,__pairs=function(self)
        assert(coroutine.yield(self)==55)
        return next,self,nil
    end})
    task=coroutine.create(function() return cursor() end)
    ok,receiver=coroutine.resume(task)
    assert(ok and receiver==cursor)
    local finished,iterator,owner=coroutine.resume(task,55)
    assert(finished and iterator==next and owner==cursor and coroutine.status(task)=="dead")

    local factory={make=function() return table.move end}
    fails(function() factory:make()({},false,1,2) end, 'table.move', 2)
    fails(function() return factory:make()({},false,1,2) end, 'table.move', 2)
    fails(function() return (factory:make())({},false,1,2) end, 'table.move', 2)
    fails(function() for _ in table.move,{},false do end end, 'for iterator', 2)

    local odd={["\255xx"]=table.move}
    fails(function() odd["\255xx"]({},false,1,2) end, "\255xx", 2)
    fails(function() return odd["\255xx"]({},false,1,2) end, "\255xx", 2)
    local redirected_read=setmetatable({},{__index=table.move})
    fails(function() return redirected_read[false] end, "index", 2)

    local function anonymous_error(name)
        local ok,msg=pcall(table.move,{},false,1,2)
        assert(not ok and msg:find("bad argument #2 to '"..name.."'",1,true),msg)
    end
    local previous_table=package.loaded.table
    package.loaded.table=nil
    anonymous_error("?")
    package.loaded.moved_module={alias=table.move}
    anonymous_error("moved_module.alias")
    package.loaded.moved_module={["\255alias"]=table.move}
    anonymous_error("moved_module.\255alias")
    package.loaded.moved_module=nil
    package.loaded.table=previous_table
    anonymous_error("table.move")

    local function split(n)
        if n==0 then return table.move({},false,1,2) end
        return split(n-1)
    end
    fails(function() return split(1000) end, 'move', 2)
    local function recurse() return table.sort({2,1}, recurse) end
    local success, message = pcall(recurse)
    assert(not success and message:find('stack overflow',1,true))
    assert(pcall(table.sort,{2,1}))
    local ok2, why = pcall(table.move,{},false,1,2)
    assert(not ok2 and why:find("to 'table.move'",1,true))
end
check()
assert(load(string.dump(check)))()
-- The first occurrence of a short key in this specific function's
-- pool selects SELF at index 255, GETTABLE at 256. An earlier occurrence
-- in the same pool stays usable even after the pool grows.
local function wide(n, seed, index, kind)
    local parts = {}
    for i=1,n do parts[i]=string.format("'s%d'",i) end
    if seed then parts[1]="'copy'" end
    local source="local outer='copy'; return function(t) local pad={"..
        table.concat(parts,",").."}; return t:copy(false) end"
    local f=assert(load(source,"=wide"))()
    for _,g in ipairs({f,assert(load(string.dump(f))),assert(load(string.dump(f,true)))}) do
        local ok,msg=xpcall(g,debug.traceback,{copy=table.move})
        assert(not ok and msg:find("bad argument #"..index.." to 'copy'",1,true),msg)
        assert(msg:match("\n\t([^\n]+)")=="[C]: in "..kind.." 'copy'",msg)
    end
end
wide(255,false,1,"method")
wide(256,false,2,"field")
wide(300,true,1,"method")

-- Only the binding named _ENV gives a global call site. Stripped
-- bytecode retains the field constants but loses the binding names.
local function environment(stripped)
    local function inspect(f,label)
        local ok,msg=xpcall(f,debug.traceback)
        assert(not ok and msg:match("\n\t([^\n]+)")=="[C]: in "..label,msg)
    end
    _ENV.test_environment=type
    local kind=stripped and "field" or "global"
    inspect(function() return _ENV.test_environment() end,kind.." 'test_environment'")
    inspect(function()
        local _ENV=_ENV
        return _ENV.test_environment()
    end,kind.." 'test_environment'")
    local env=_ENV
    inspect(function() return env.test_environment() end,"field 'test_environment'")
    local key="test_environment"
    inspect(function() return _ENV[key]() end,kind.." '?'")
    local g=type
    inspect(function() return g() end,stripped and "upvalue '?'" or "upvalue 'g'")
    _ENV.test_environment=nil
end
local outer_stripped=debug.getinfo(1,"S").source=="=?"
environment(outer_stripped)
assert(load(string.dump(environment)))(outer_stripped)
assert(load(string.dump(environment,true)))(true)

local function operands()
    local function raises(f,name)
        local ok,msg=pcall(f)
        local suffix=" ("..name..")"
        assert(not ok and msg:sub(-#suffix)==suffix,msg)
    end
    local t={}
    raises(function() return ("plain")() end,"constant 'plain'")
    raises(function() return ("b\0n")() end,"constant 'b'")
    raises(function() return ("a\255b")() end,"constant 'a\255b'")
    raises(function() return t["b\0n"]() end,"field 'b'")
    raises(function() return t["a\255b"]() end,"field 'a\255b'")
    raises(function() return t["b\0n"].x end,"field 'b'")
    raises(function() return t["a\255b"].x end,"field 'a\255b'")
    raises(function() t["b\0n"].x=1 end,"field 'b'")
    raises(function() t["a\255b"].x=1 end,"field 'a\255b'")
end
operands()
assert(load(string.dump(operands)))()
assert(load(string.dump(operands,true)))()

local function arithmetic(stripped)
    local function raises(f,suffix)
        local ok,msg=pcall(f)
        assert(not ok and msg:sub(-#suffix)==suffix,msg)
    end
    local t={}
    local fraction,integer=1.5,2
    local left="nil value (field 'left')"
    local right="nil value (field 'right')"
    local field="number (upvalue '"..(stripped and "?" or "fraction").."') has no integer representation"
    raises(function() return t.left+t.right end,left)
    raises(function() return t.left-1 end,left)
    raises(function() return 1+t.right end,right)
    raises(function() return 1<<t.right end,right)
    raises(function() return integer+t.right end,right)
    raises(function() return t.left>>2 end,left)
    raises(function() return fraction&t.right end,right)
    raises(function() return fraction&integer end,field)
    raises(function() return integer&fraction end,field)
    raises(function() return 2|fraction end,field)
    raises(function() return fraction|2 end,field)
    raises(function() return "a"&2 end,"string value (constant 'a')")
    raises(function() return t["a\255b"]+2 end,"nil value (field 'a\255b')")
end
arithmetic(outer_stripped)
assert(load(string.dump(arithmetic)))(outer_stripped)
assert(load(string.dump(arithmetic,true)))(true)

-- All three names render identically after lossy UTF-8 conversion.
-- The active frame owns the raw bytes even when a handler calls Lua.
local function aliases()
    local t={["a\255"]=table.move,["a\254"]=table.move,["a\239\191\189"]=table.move}
    local function first() return t["a\255"]({},false) end
    local function second() return t["a\254"]({},false) end
    local function valid() return t["a\239\191\189"]({},false) end
    local function label(ok,msg)
        assert(not ok and type(msg)=="string",msg)
        return msg:match("bad argument #2 to 'a(.-)'")
    end
    local function handler(msg)
        assert(label(pcall(second))=="\254")
        return msg
    end
    for suffix,f in pairs({["\255"]=first,["\254"]=second,["\239\191\189"]=valid}) do
        assert(label(pcall(f))==suffix)
        assert(label(xpcall(f,handler))==suffix)
        assert(label(coroutine.resume(coroutine.create(f)))==suffix)
    end
    local hook
    debug.sethook(function()
        if not hook then hook=label(pcall(first)) end
    end,"c")
    local actual=label(pcall(valid))
    debug.sethook()
    assert(hook=="\255" and actual=="\239\191\189")
    local closed
    local function withclose()
        local obj <close> = setmetatable({},{__close=function(_,err)
            closed=label(false,err)
            assert(label(pcall(second))=="\254")
        end})
        first()
    end
    assert(label(pcall(withclose))=="\255" and closed=="\255")
end
aliases()
assert(load(string.dump(aliases)))()

-- A location and its alias can contain different invalid bytes.
local function located(code,reason)
    local f=assert(load(code,"=chunk\254"))
    for _,call in ipairs({f,assert(load(string.dump(f)))}) do
        local ok,msg=pcall(call)
        assert(not ok and msg=="chunk\254:1: "..reason,msg)
    end
end
located([[local t={["a\255"]=table.move} return t["a\255"]({},false)]],
    "bad argument #2 to 'a\255' (number expected, got boolean)")
located([[local t={["a\255"]=io.open} return t["a\255"]("unused","?")]],
    "bad argument #2 to 'a\255' (invalid mode)")
located([[local t={} return t["a\255"]()]],"attempt to call a nil value (field 'a\255')")
located([[local t={} return t["a\255"].x]],"attempt to index a nil value (field 'a\255')")
located([[local t={} return t["a\255"]+1]],"attempt to perform arithmetic on a nil value (field 'a\255')")
print('table sites ok')
