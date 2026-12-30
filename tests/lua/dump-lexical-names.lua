-- Register reuse and hidden loop controls must not displace lexical names.
local function inspect()
    local names = {}
    for i = 1, 16 do
        local name = debug.getlocal(2, i)
        if name and name:sub(1, 1) ~= "(" then names[#names+1] = name end
    end
    return table.concat(names, "/")
end
local run = assert(load([=[
return function(probe)
    local outer = 1
    for number = 1, 1 do
        local first, first = 1, 2
        assert(probe() == "probe/outer/number/first/first")
    end
    for key, value in pairs({4}) do
        local second = value
        assert(probe() == "probe/outer/key/value/second")
    end
    repeat
        local third = outer
        assert(probe() == "probe/outer/third")
    until third == 1
    return function() return outer, probe end
end
]=], "=lexical"))()
local dumped = string.dump(run)
for _, fn in ipairs{run, assert(load(dumped))} do
    local closure = fn(inspect)
    assert(debug.getupvalue(closure, 1) == "outer")
    assert(debug.getupvalue(closure, 2) == "probe")
    local fresh = assert(load(string.dump(closure)))
    assert(debug.getupvalue(fresh, 1) == "outer")
    assert(debug.getupvalue(fresh, 2) == "probe")
end
