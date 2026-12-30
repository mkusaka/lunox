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

local function protected()
    local ok, value = pcall(fixed, {})
    assert(ok and value.tag == 42)
    ok, value = xpcall(fixed, tostring, {})
    assert(ok and value.tag == 42)
    assert(pcall(alias, keep))
    local handled, message = xpcall(function(x)
        weak[1] = x
        x = nil
        check()
        error("handled", 0)
    end, function(err) return err .. "!" end, {})
    assert(not handled and message == "handled!")
end
protected()
assert(coroutine.resume(coroutine.create(protected)))

local function resumed(x)
    weak[1] = x
    x = nil
    collectgarbage()
    assert(weak[1] == nil)
    local v = coroutine.yield(42)
    weak[1] = v
    v = nil
    collectgarbage()
    assert(weak[1] == nil)
    return 99
end
local function enter()
    local co = coroutine.create(resumed)
    local ok, a = coroutine.resume(co, {})
    assert(ok and a == 42, a)
    ok, a = coroutine.resume(co, {})
    assert(ok and a == 99, a)
    local wrap = coroutine.wrap(resumed)
    assert(wrap({}) == 42)
    assert(wrap({}) == 99)
end
enter()
assert(coroutine.resume(coroutine.create(enter)))

local function make()
    local x = {tag=31}
    weak[1] = x
    return x
end
local function read(x)
    assert(x.tag==31)
    x = nil
    collectgarbage()
    assert(weak[1]==nil)
    local y = coroutine.yield()
    assert(y.tag==31)
    y = nil
    collectgarbage()
    assert(weak[1]==nil)
end
local hooked = coroutine.create(read)
debug.sethook(hooked, function() collectgarbage() end, "cr")
assert(coroutine.resume(hooked,make()))
assert(coroutine.resume(hooked,make()))
