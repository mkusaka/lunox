local weak = setmetatable({}, {__mode = "v"})
local function check()
    collectgarbage()
    assert(weak[1] == nil)
    return {tag = 42}
end
local function fixed(x)
    weak[1] = x
    x = nil
    local t = check()
    return t
end
local function packed(...args)
    weak[1] = args[1]
    args[1] = nil
    local t = check()
    return t
end
local function hidden(...)
    weak[1] = ...
    assert(debug.setlocal(1, -1, nil))
    local t = check()
    return t
end
local function verify(prefix, value)
    collectgarbage()
    assert(prefix.tag == 99 and value.tag == 42 and prefix ~= value)
end
verify({tag = 99}, fixed({}))
verify({tag = 99}, packed({}))
verify({tag = 99}, hidden({}))
local keep = {}
local function alias(x)
    weak[1] = x
    x = nil
    collectgarbage()
    assert(weak[1] == keep)
end
alias(keep)
do
    local closed = false
    do
        local guard <close> = setmetatable({}, {__close = function() closed = true end})
        verify({tag = 99}, fixed({}))
    end
    assert(closed)
end

local function suspended(x)
    weak[1] = x
    x = nil
    coroutine.yield()
    assert(weak[1] == nil)
end
local co = coroutine.create(function() suspended({}) end)
assert(coroutine.resume(co))
collectgarbage()
assert(weak[1] == nil)
assert(coroutine.resume(co))
