local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth == "C stack overflow")
    return 0
end

for _, paused in ipairs{false, true} do
    for _, recover in ipairs{false, true} do
        local t = setmetatable({}, {__pairs = function()
            if recover then assert(probe() == 194) end
            error("sentinel", 0)
        end})
        local co = coroutine.create(function()
            if paused then coroutine.yield("ready") end
            local ok, result = xpcall(pairs, function(message)
                assert(message == "sentinel")
                return probe()
            end, t)
            assert(not ok and result == (recover and 195 or 193), result)
        end)
        if paused then
            local ok, value = coroutine.resume(co)
            assert(ok and value == "ready")
        end
        local ok, reason = coroutine.resume(co)
        assert(ok, reason)
    end
end

local function probe_reserve()
    local ok, count, reason = pcall(probe_reserve)
    if ok then return count + 1, reason end
    return 0, count
end

for _, resumed in ipairs{false, true} do
    local entries = 0
    local t
    t = setmetatable({}, {__pairs = function()
        entries = entries + 1
        return pairs(t)
    end})
    local function run()
        local count, exhausted
        local ok, reason = xpcall(pairs, function(message)
            count, exhausted = probe_reserve()
            return message
        end, t)
        assert(not ok and reason == "C stack overflow", reason)
        assert(entries == (resumed and 195 or 196), entries)
        assert(count == 18 and exhausted == "error in error handling", count)
    end
    if resumed then
        local ok, reason = coroutine.resume(coroutine.create(run))
        assert(ok, reason)
    else
        run()
    end
end
