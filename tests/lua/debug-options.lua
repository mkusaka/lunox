-- Lua checks the options type and a leading '>' before looking up the
-- level. Unknown options in the rest of the string require a live frame.
local function check()
    local co=coroutine.create(function() end)
    local function fails(index,detail,...)
        local ok,msg=pcall(debug.getinfo,...)
        local expected="bad argument #"..index.." to 'debug.getinfo' ("..detail..")"
        assert(not ok and msg==expected,msg)
    end
    fails(1,"number expected, got no value")
    fails(1,"number expected, got nil",nil)
    fails(1,"number expected, got table",{})
    fails(1,"number has no integer representation",1.5)
    fails(2,"number expected, got table",co,{})
    fails(3,"string expected, got table",co,nil,{})
    fails(3,"string expected, got table",co,999,{})
    fails(2,"invalid option '>'",999,">")
    fails(2,"invalid option '>'",{},">")
    fails(2,"invalid option '>'",print,">f")
    fails(2,"invalid option",1,7)
    fails(2,"invalid option",print,7)
    fails(2,"invalid option",print,"?")
    fails(2,"invalid option",print,"f>")
    assert(debug.getinfo(999,"?")==nil)
    assert(debug.getinfo(co,999,"?")==nil)
    assert(debug.getinfo(999,7)==nil)
    assert(debug.getinfo(print,"f\0>").func==print)
    assert(debug.getinfo(0,nil).func==debug.getinfo)
    assert(debug.getinfo(-1)==nil)
    assert(debug.getinfo(2^32,"S").what=="C")
end
check()
assert(load(string.dump(check)))()
assert(load(string.dump(check,true)))()

local probe=assert(load([[local t={["a\255"]=debug.getinfo} return t["a\255"]({})]],"=chunk\254"))
for _,f in ipairs({probe,assert(load(string.dump(probe)))}) do
    local ok,msg=pcall(f)
    assert(not ok and msg=="chunk\254:1: bad argument #1 to 'a\255' (number expected, got table)",msg)
end

-- luaL_typeerror reads __name as a C string even when both the type
-- and the selected function label contain non-UTF-8 bytes.
local function custom()
    local t=setmetatable({},{__name="x\255y\0z"})
    local m={["a\254"]=table.move}
    local function fails(detail,f,...)
        local ok,msg=pcall(f,...)
        assert(not ok and msg:sub(-#detail)==detail,msg)
    end
    fails("bad argument #2 to 'table.move' (number expected, got x\255y)",table.move,{},t)
    fails("bad argument #2 to 'a\254' (number expected, got x\255y)",function() return m["a\254"]({},t) end)
    fails("bad argument #1 to 'debug.getinfo' (number expected, got x\255y)",debug.getinfo,t)
    fails("bad argument #1 to 'io.open' (string expected, got x\255y)",io.open,t)
end
custom()
assert(load(string.dump(custom)))()
assert(load(string.dump(custom,true)))()

-- The optional integer is checked before the target. Missing values,
-- explicit nil and absent uservalue slots have distinct results.
local function uservalues()
    local function fails(f,name,n,detail,...)
        local ok,msg=pcall(f,...)
        assert(not ok and msg=="bad argument #"..n.." to 'debug."..name.."' ("..detail..")",msg)
    end
    local get,set=debug.getuservalue,debug.setuservalue
    assert(get()==nil and get(io.stdout,nil)==nil)
    assert(select('#',get(io.stdout,0))==1 and select('#',set(io.stdout,nil,0))==1)
    fails(get,"getuservalue",2,"number expected, got boolean",{},false)
    fails(get,"getuservalue",2,"number has no integer representation",nil,1.5)
    fails(get,"getuservalue",2,"number expected, got table",io.stdout,{})
    fails(set,"setuservalue",1,"userdata expected, got no value")
    fails(set,"setuservalue",3,"number expected, got boolean",{},nil,false)
    fails(set,"setuservalue",1,"userdata expected, got boolean",false)
    fails(set,"setuservalue",2,"value expected",io.stdout)
    fails(debug.getmetatable,"getmetatable",1,"value expected")
    fails(debug.setmetatable,"setmetatable",2,"nil or table expected, got no value")
    fails(debug.setmetatable,"setmetatable",2,"nil or table expected, got boolean",{},true)
    fails(debug.setmetatable,"setmetatable",2,"nil or table expected, got number",{},1)
end
uservalues()
assert(load(string.dump(uservalues)))()
assert(load(string.dump(uservalues,true)))()

-- Error locations belong to the Lua caller even across a native tail
-- call. A thread argument shifts the level checked by traceback.
local function at(name,params,n,detail)
    local probe=assert(load("return debug."..name.."("..params..")","=hook"))
    local expected="hook:1: bad argument #"..n.." to '"..name.."' ("..detail..")"
    for _,f in ipairs({probe,assert(load(string.dump(probe)))}) do
        local ok,msg=pcall(f)
        assert(not ok and msg==expected,msg)
    end
end
at("traceback","nil,false",2,"number expected, got boolean")
at("traceback","coroutine.running(),nil,1.5",3,"number has no integer representation")
at("getlocal","false,1",1,"number expected, got boolean")
at("setlocal","999,2,3",1,"level out of range")
at("upvalueid","false,1",1,"function expected, got boolean")
at("upvaluejoin","false,1",1,"function expected, got boolean")
at("getupvalue","false,1",1,"function expected, got boolean")
at("setupvalue","false,1",3,"value expected")
at("sethook","false,false",2,"string expected, got boolean")
at("sethook","print,'',false",3,"number expected, got boolean")
at("sethook","false,'c'",1,"function expected, got boolean")
at("sethook","print",2,"string expected, got no value")
local object={}
assert(debug.traceback(object,false)==object)

-- A suspended stack has no implicit command-line host frame. Its
-- newest C function sits immediately above all recursive Lua frames.
local function trace_levels()
    local function nest(n)
        if n==0 then coroutine.yield() return 0 end
        return nest(n-1)+1
    end
    for _,depth in ipairs({20,21,22,23,24,32}) do
        local co=coroutine.create(nest)
        assert(coroutine.resume(co,depth-2))
        assert(debug.getinfo(co,0,"f").func==coroutine.yield)
        assert(debug.getinfo(co,depth-1,"f").func==nest)
        assert(debug.getinfo(co,depth,"f")==nil)
        for _,level in ipairs({0,1,depth-22,depth,depth+1,-1}) do
            local msg=debug.traceback(co,nil,level)
            local count=level<0 and 0 or math.max(0,depth-level)
            local _,rows=msg:gsub("\n\t","")
            assert(rows==math.min(count,22),msg)
            local skipped=tonumber(msg:match("skipping (%d+) levels") or "0")
            assert(skipped==math.max(0,count-22),msg)
            if skipped>0 then
                local head,tail=msg:match("^(.-)\n\t%.%.%.\t%b()(.*)$")
                assert(head and select(2,head:gsub("\n\t",""))==10,msg)
                assert(select(2,tail:gsub("\n\t",""))==11,msg)
            end
        end
        assert(coroutine.resume(co))
    end
end
trace_levels()
assert(load(string.dump(trace_levels)))()
assert(load(string.dump(trace_levels,true)))()

-- The handler runs above failed frames, which belong between the
-- handler and xpcall. A separate thread excludes the command-line host.
local function failed_levels()
    local function fail(n)
        if n==0 then error("at bottom") end
        return fail(n-1)+1
    end
    local function handler() return debug.traceback(nil,0) end
    local function collect(n)
        local ok,msg=xpcall(fail,handler,n)
        assert(not ok and type(msg)=="string",msg)
        return msg
    end
    for _,count in ipairs({7,22,23,32}) do
        local msg=collect(count-7)
        local _,rows=msg:gsub("\n\t","")
        assert(rows==math.min(count,22),msg)
        local skipped=tonumber(msg:match("skipping (%d+) levels") or "0")
        assert(skipped==math.max(0,count-22),msg)
        local top=assert(msg:find("'traceback'",1,true),msg)
        local origin=assert(msg:find("'error'",1,true),msg)
        local boundary=assert(msg:find("'xpcall'",1,true),msg)
        assert(top<origin and origin<boundary,msg)
    end
end
for _,f in ipairs({failed_levels,assert(load(string.dump(failed_levels))),
    assert(load(string.dump(failed_levels,true)))}) do
    assert(coroutine.resume(coroutine.create(f)))
end

-- The main thread unwinds through host calls, not suspended activations.
local function inspect_failures(depth)
    local function fail(n)
        local marker={n}
        if n==0 then error("boom",0) end
        return fail(n-1)+marker[1]
    end
    local function handler(msg)
        if msg~="boom" then return "unexpected nested error" end
        collectgarbage()
        if debug.getinfo(2,"f").func~=error then return "throwing callback" end
        for n=0,depth do
            local info=debug.getinfo(3+n,"f")
            if not info or info.func~=fail then return "failed frame" end
            local _,value=debug.getlocal(3+n,2)
            if type(value)~="table" or value[1]~=n then return "original local" end
        end
        if debug.getinfo(4+depth,"f").func~=xpcall then return "boundary" end
        if not debug.setlocal(3,2,{99}) then return "missing local" end
        collectgarbage()
        local _,updated=debug.getlocal(3,2)
        if updated[1]~=99 then return "updated local" end
        local trace=debug.traceback()
        local _,count=trace:gsub("'error'","")
        if count~=1 then return "duplicate trace" end
        return "seen"
    end
    local ok,reason=xpcall(fail,handler,depth)
    assert(not ok and reason=="seen",reason)
    assert(debug.getinfo(1,"f").func~=fail)
end
for _,check_failed in ipairs({inspect_failures,assert(load(string.dump(inspect_failures))),
    assert(load(string.dump(inspect_failures,true)))}) do
    check_failed(2)
    -- Cross the boundary from ordinary calls to heap activations.
    check_failed(36)
end
-- A warning from a finalizer must leave the enclosing xpcall intact.
local function isolated_finalizer()
    local touched, calls = false, 0
    local function drop()
        setmetatable({}, {__gc = function()
            local x <close> = setmetatable({}, {__close = function() end})
            touched = true
            error("hidden", 0)
        end})
    end
    local ok, msg = xpcall(function()
        drop()
        collectgarbage("collect")
        error("visible", 0)
    end, function(err)
        calls = calls + 1
        return debug.traceback(err)
    end)
    assert(touched and not ok and calls == 1 and msg:find("visible", 1, true) == 1)
    local _, count = msg:gsub("'error'", "")
    assert(count == 1 and not msg:find("__gc", 1, true), msg)
end
isolated_finalizer()
assert(load(string.dump(isolated_finalizer)))()
assert(load(string.dump(isolated_finalizer, true)))()
-- Retrying the same handler preserves the thrower of each attempt.
local function retry_frames()
    local function body()
        error("first", 0)
    end
    local function handler(msg)
        if msg == "first" then error("second", 0) end
        if msg ~= "second" then return "unexpected retry" end
        collectgarbage("collect")
        local expected = {handler, error, handler, error, body, xpcall}
        for i, f in ipairs(expected) do
            local info = debug.getinfo(i, "f")
            if not info or info.func ~= f then return "wrong frame " .. i end
        end
        local _, count = debug.traceback():gsub("'error'", "")
        if count ~= 2 then return "wrong traceback" end
        return "seen"
    end
    local ok, reason = xpcall(body, handler)
    assert(not ok and reason == "seen", reason)
end
retry_frames()
assert(load(string.dump(retry_frames)))()
assert(load(string.dump(retry_frames, true)))()
assert(coroutine.resume(coroutine.create(retry_frames)))
print("debug options ok")
