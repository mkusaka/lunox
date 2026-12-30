local function check()
    local function fails(expected, fn, ...)
        local ok, why = pcall(fn, ...)
        assert(not ok and why == expected, tostring(why))
    end
    local t = {retained = 42}
    for name, fn in pairs({next=next, rawget=rawget, rawset=rawset, setmetatable=setmetatable}) do
        fails("bad argument #1 to '"..name.."' (table expected, got no value)", fn)
        fails("bad argument #1 to '"..name.."' (table expected, got nil)", fn, nil)
        fails("bad argument #1 to '"..name.."' (table expected, got boolean)", fn, false)
    end
    fails("bad argument #2 to 'rawget' (value expected)", rawget, t)
    fails("bad argument #2 to 'rawset' (value expected)", rawset, t)
    fails("bad argument #3 to 'rawset' (value expected)", rawset, t, 'retained')
    fails("bad argument #3 to 'rawset' (value expected)", rawset, t, nil)
    assert(t.retained == 42 and rawget(t, nil) == nil)
    assert(rawset(t, 'retained', nil) == t and next(t) == nil)
    fails("bad argument #1 to 'rawequal' (value expected)", rawequal)
    fails("bad argument #2 to 'rawequal' (value expected)", rawequal, nil)
    assert(rawequal(nil,nil))
    fails("bad argument #1 to 'rawlen' (table or string expected, got no value)", rawlen)
    fails("bad argument #1 to 'getmetatable' (value expected)", getmetatable)
    local p = setmetatable({}, {__metatable=false})
    fails("bad argument #2 to 'setmetatable' (nil or table expected, got no value)", setmetatable, p)
    fails("bad argument #2 to 'setmetatable' (nil or table expected, got boolean)", setmetatable, p, true)
    fails('cannot change a protected metatable', setmetatable, p, nil)
    local old = debug.getmetatable(1)
    debug.setmetatable(1, {__name='Count'})
    for _, number in ipairs({1,1.5}) do
        fails("bad argument #1 to 'table.unpack' (table expected, got Count)",
              table.unpack,number,1,0)
    end
    local ok, why = pcall(next, 3)
    debug.setmetatable(1, old)
    assert(not ok and why == "bad argument #1 to 'next' (table expected, got Count)")
end
check()
assert(load(string.dump(check)))()
print('table arguments ok')
