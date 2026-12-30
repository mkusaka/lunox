local function check()
    local function wrap(target)
        return setmetatable({}, {__index=target,__newindex=target})
    end
    local sink = table.create(4, 8)
    sink.key, sink[1] = 11, 12
    local under = sink
    for _=1,1999 do under=wrap(under) end
    local full = wrap(under)
    local over = wrap(full)
    local function read(t,k) return t[k] end
    local function write(t,k,v) t[k] = v end
    local function limited(method, ...)
        local ok, why = pcall(...)
        assert(not ok and why:find("'"..method.."' chain too long; possible loop",1,true))
    end
    assert(full.key == 11 and full[1] == 12)
    full.key, full[1.0] = 21, 22
    assert(sink.key == 21 and sink[1] == 22)
    limited('__index', read, over, 'key')
    limited('__newindex', write, over, 'key', 23)
    limited('__index', read, full, 'absent')
    limited('__newindex', write, full, 100, 24)
    limited('__newindex', write, full, nil, 25)
    assert(under.absent == nil and sink.key == 21)
    full[2] = 27
    assert(sink[2] == 27)
    full.absent = nil
    setmetatable(sink, {})
    full[3] = 30
    assert(sink[3] == 30)
    rawset(sink, 3, nil)
    local calls = 0
    setmetatable(sink, {
        __index = function() calls = calls + 1 return 31 end,
        __newindex = function() calls = calls + 1 end,
    })
    limited('__index', read, full, 'absent')
    limited('__newindex', write, full, 3, 26)
    assert(calls == 0 and under.absent == 31)
    under[3] = 29
    assert(calls == 2 and rawget(sink,3) == nil)
end
check()
assert(load(string.dump(check)))()
print('chain limit ok')
