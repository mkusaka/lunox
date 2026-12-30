local function check()
    local alias = table.move
    local m = {alias, copy = alias, ['prefix\0suffix'] = alias}
    local t = setmetatable({}, {__index=table})
    local function fails(call,name,n)
        local ok,why = pcall(call)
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
           "bad extra argument #2 to 'nested' (number expected, got table)")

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
    traceback_site(function() return alias_move({},false) end, "upvalue 'alias_move'")
    traceback_site(function() return method:copy(false) end, "method 'copy'")
    traceback_site(function() return type() end, "global 'type'")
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
    assert(seen=="call:nil:,return:nil:,call:m:local,return:m:local,"..
        "call:m:upvalue,return:m:upvalue",seen)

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
print('table sites ok')
