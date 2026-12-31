local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local function dive(depth)
    if depth == 0 then
        return pcall(coroutine.yield, "escaped")
    end
    local ok, message = dive(depth - 1)
    return ok, message
end

for _, target in ipairs{math.min, math.max} do
    local callback_depth, handler_depth
    local operands = {__lt = function()
        callback_depth = probe()
        error("sentinel", 0)
    end}
    local left, right = setmetatable({}, operands), setmetatable({}, operands)
    local thread = coroutine.create(function()
        coroutine.yield()
        local ok, message = xpcall(target, function(err)
            handler_depth = probe()
            return err
        end, left, right)
        assert(not ok and message == "sentinel")
    end)
    assert(coroutine.resume(thread))
    assert(coroutine.resume(thread))
    assert(callback_depth == 194)
    assert(handler_depth == 193)
end

local operands = {__lt = function()
    local descended, yielded, message = pcall(dive, 100)
    assert(descended and not yielded)
    assert(message:find("attempt to yield across a C-call boundary", 1, true))
    return false
end}
local left, right = setmetatable({}, operands), setmetatable({}, operands)
local thread = coroutine.create(function()
    coroutine.yield("ready")
    return math.min(left, right)
end)
local ok, value = coroutine.resume(thread)
assert(ok and value == "ready")
ok, value = coroutine.resume(thread)
assert(ok and value == left)
assert(coroutine.status(thread) == "dead")
