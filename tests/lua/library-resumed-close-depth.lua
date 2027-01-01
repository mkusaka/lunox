local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local function pairs_callback(f)
    return pairs(setmetatable({}, {__pairs = f}))
end

local iter = ipairs({})
local calls = {
    function(f) return f() end,
    pairs_callback,
    function(f) return iter(setmetatable({}, {__index = f}), 0) end,
    function(f) return string.gsub("a", ".", f) end,
    function(f) return table.sort({2, 1}, f) end,
    function(f) return table.concat(setmetatable({}, {__index = f}), "", 1, 1) end,
    function(f)
        local v = setmetatable({}, {__lt = f})
        return math.min(v, v)
    end,
}

local function check(n, adjustment, pause, inspect, extra, in_pairs)
    local invoke = calls[n]
    local initial_depth = (n == 1 and 194 or 193) + adjustment
    local original, replacement, last = {}, {}, {}
    local closed, handled = 0, 0
    local live = setmetatable({}, {__mode = "v"})
    local available = 195 - extra
    local function resource(index)
        local target = setmetatable({}, {__close = function(self, err)
            assert(closed == index - 1 and live[index] == self)
            assert(err == (index == 1 and original or replacement))
            closed = index
            if inspect then
                assert(probe() == available)
            end
            if pause == "closer" and index == 1 then
                coroutine.yield("closer")
            end
            error(index == 1 and replacement or last, 0)
        end})
        live[index] = target
        return target
    end
    local function body()
        if pause == "pairs" then coroutine.yield("pairs") end
        local ok, err = xpcall(function()
            if pause == "protected" then coroutine.yield("protected") end
            local outer <close> = resource(2)
            invoke(function()
                local inner <close> = resource(1)
                error(original, 0)
            end)
        end, function(err)
            assert(handled == closed)
            handled = handled + 1
            collectgarbage()
            if closed == 0 then assert(live[1] and live[2]) end
            if closed == 1 then assert(live[2]) end
            if closed == 0 then
                assert(err == original)
                assert(probe() == initial_depth - extra)
            else
                assert(err == (closed == 1 and replacement or last))
                local reset = inspect or (pause == "closer" and closed == 1)
                assert(probe() == available - (reset and 0 or 1))
            end
            return err
        end)
        assert(not ok and err == last)
        assert(closed == 2 and handled == 3)
        if n > 2 then
            collectgarbage()
            assert(live[1] == nil)
        end
        return "done"
    end
    local co = coroutine.create(in_pairs and function() pairs_callback(body); return "done" end or body)
    local function resume(expected)
        local ok, value
        if extra == 1 then
            local protected
            protected, ok, value = pcall(coroutine.resume, co)
            assert(protected)
        else
            ok, value = coroutine.resume(co)
        end
        assert(ok, value)
        if expected then assert(value == expected) end
    end
    if pause ~= "none" then
        resume(pause)
        collectgarbage()
    end
    resume("done")
    assert(coroutine.status(co) == "dead")
    collectgarbage()
    assert(next(live) == nil)
end

for n = 1, #calls do
    check(n, 0, "pairs", true, 0, true)
    check(n, 0, "pairs", false, 0, true)
    check(n, 0, "pairs", true, 1, true)
    check(n, 0, "pairs", true, 0, false)
    check(n, -1, "none", true, 0, true)
    check(n, 1, "protected", true, 0, true)
    check(n, -1, "closer", false, 0, true)
end
print("resumed library close depth OK")
