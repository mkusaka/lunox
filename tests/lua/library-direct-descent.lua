local function dive(depth)
    if depth == 0 then
        return pcall(coroutine.yield, "escaped")
    end
    local yielded, message = dive(depth - 1)
    return yielded, message
end

local function check(call)
    local comparisons = 0
    local thread = coroutine.create(function()
        coroutine.yield("ready")
        return call(function()
            local yielded, message = dive(100)
            assert(not yielded)
            assert(message:find("attempt to yield across a C-call boundary", 1, true))
            comparisons = comparisons + 1
            return false
        end)
    end)
    local ok, value = coroutine.resume(thread)
    assert(ok and value == "ready")
    ok, value = coroutine.resume(thread)
    assert(ok, value)
    assert(value == "done" and comparisons > 0)
    assert(coroutine.status(thread) == "dead")
end

check(function(compare)
    local values = {1, 2}
    table.sort(values, compare)
    assert(values[1] == 1 and values[2] == 2)
    return "done"
end)

check(function(compare)
    local mt = {__lt = compare}
    local left, right = setmetatable({}, mt), setmetatable({}, mt)
    assert(math.min(left, right) == left)
    return "done"
end)
