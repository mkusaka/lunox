-- A suspended pcall remains a recovery point. Its native call returned
-- at yield, so it cannot consume a level on the next lua_resume.
local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local function parked(n, fail)
    if n == 0 then
        coroutine.yield("ready")
        local depth = probe()
        coroutine.yield(depth)
        if fail then error("caught", 0) end
        return probe()
    end
    local ok, result = pcall(parked, n - 1, fail)
    if not ok then
        assert(n == 1 and result == "caught")
        return probe()
    end
    return result
end

for _, n in ipairs{1, 16, 99, 190} do
    for _, fail in ipairs{false, true} do
        local co = coroutine.create(function()
            local depth = parked(n, fail)
            return depth, probe()
        end)
        local ok, value = coroutine.resume(co)
        assert(ok and value == "ready")
        ok, value = coroutine.resume(co)
        assert(ok and value == 196)
        local done, depth, after = coroutine.resume(co)
        assert(done and depth == value and after == value)
        assert(coroutine.status(co) == "dead")
    end
end

-- Only the resumer's active native calls reduce the available depth.
local function parent(co, n)
    if n == 0 then return coroutine.resume(co) end
    local ok, resumed, depth = pcall(parent, co, n - 1)
    assert(ok)
    return resumed, depth
end
local co = coroutine.create(function() return parked(99, false) end)
assert(select(2, coroutine.resume(co)) == "ready")
local ok, depth = parent(co, 80)
assert(ok and depth == 116)
ok, depth = parent(co, 1)
assert(ok and depth == 195)

-- The message handler runs before recovery unwinds the native calls.
-- The following __close enters from the restored resume depth.
local handler_depth, close_depth
local function observe(e)
    handler_depth = probe()
    return e
end
local function recover(n, pause)
    if n > 0 then
        local ok, result = xpcall(recover, observe, n - 1, pause)
        if not ok then
            assert(result == "stop")
            return probe()
        end
        return result
    end
    local guard <close> = setmetatable({}, {__close = function()
        close_depth = probe()
    end})
    if pause then coroutine.yield() end
    error("stop", 0)
end
for _, n in ipairs{1, 2, 20, 100} do
    for _, pause in ipairs{false, true} do
        handler_depth, close_depth = nil, nil
        local thread = coroutine.create(recover)
        local done, after = coroutine.resume(thread, n, pause)
        if pause then
            assert(done and after == nil)
            done, after = coroutine.resume(thread)
        end
        assert(done and after == 196 and close_depth == 195)
        assert(handler_depth == (pause and 195 or 195 - n))
    end
end
-- VM-driven calls enter one native level. A yield removes it even
-- while the interrupted caller is still awaiting the result.
for _, event in ipairs{"__index", "__add", "__len", "__call", "iterator", "direct"} do
    local before, after
    local function observe()
        before = probe()
        coroutine.yield()
        after = probe()
    end
    local thread = coroutine.create(function()
        local t = setmetatable({}, {[event] = observe})
        if event == "__index" then local v = t.x
        elseif event == "__add" then local v = t + t
        elseif event == "__len" then local v = #t
        elseif event == "__call" then t()
        elseif event == "iterator" then for v in observe do end
        else observe() end
        return probe()
    end)
    assert(coroutine.resume(thread))
    local regular = event == "__call" or event == "direct"
    assert(before == (regular and 196 or 195))
    local done, depth = coroutine.resume(thread)
    assert(done and after == 196 and depth == 196)
end
for _, fail in ipairs{false, true} do
    local function scope()
        local guard <close> = setmetatable({}, {__close = function()
            coroutine.yield(probe())
            coroutine.yield(probe())
        end})
        if fail then error("stop", 0) end
    end
    local thread = coroutine.create(function()
        local ok = pcall(scope)
        assert(ok ~= fail)
        return probe()
    end)
    for _, expected in ipairs{fail and 195 or 194, 196, 196} do
        local ok, depth = coroutine.resume(thread)
        assert(ok and depth == expected)
    end
end

-- The failing VM instruction reports its source site. A __call
-- redirect has no such depth charge and can go beyond this limit.
for _, event in ipairs{"__index", "__add", "iterator", "__close", "__call"} do
    local count, t = 0
    local function recurse()
        count = count + 1
        if count > 220 then return end
        if event == "__index" then local v = t.x
        elseif event == "__add" then local v = t + t
        elseif event == "iterator" then for v in recurse do end
        elseif event == "__close" then local guard <close> = t
        else t() end
    end
    t = setmetatable({}, {[event] = recurse})
    local thread = coroutine.create(recurse)
    local ok, reason = coroutine.resume(thread)
    if event == "__call" then
        assert(ok and count == 221)
    else
        assert(not ok and count == 197)
        assert(reason:match(": C stack overflow$"), reason)
    end
end
print("resumed protection ok")
