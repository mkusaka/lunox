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
print('table sites ok')
