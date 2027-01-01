local function measure_depth()
    local ok, depth = pcall(measure_depth)
    if ok then return depth + 1 end
    assert(depth == "C stack overflow")
    return 0
end

local function check(resumed)
    local iterator = ipairs({})
    local weak = setmetatable({}, {__mode = "v"})
    local callback_depth, handler_depth

    local function tracked(slot)
        local value = {}
        weak[slot] = value
        return value
    end

    local sequence = setmetatable({}, {__index = function()
        callback_depth = measure_depth()
        -- Receiver, control value, extra argument and next index.
        for slot = 1, 4 do
            assert(debug.setlocal(2, slot, tracked(slot)) == "(C temporary)")
        end
        assert(debug.getinfo(4, "f").func == pairs)
        for slot = 1, 2 do
            assert(debug.setlocal(4, slot, tracked(slot + 4)) == "(C temporary)")
        end
        error("sentinel", 0)
    end})
    local receiver = setmetatable({}, {__pairs = function()
        local key = iterator(sequence, 0, tracked(7))
        return key
    end})

    local ok, message = xpcall(pairs, function(err)
        if err ~= "sentinel" then return err end
        handler_depth = measure_depth()
        collectgarbage("collect")
        assert(weak[7] == nil and weak[8] == nil)
        assert(debug.getinfo(4, "f").func == iterator)
        assert(debug.getinfo(6, "f").func == pairs)
        for slot = 1, 4 do
            local name, value = debug.getlocal(4, slot)
            assert(name == "(C temporary)" and value and value == weak[slot])
        end
        for slot = 1, 2 do
            local name, value = debug.getlocal(6, slot)
            assert(name == "(C temporary)" and value and value == weak[slot + 4])
        end
        return "caught"
    end, receiver, tracked(8))
    assert(not ok and message == "caught", message)
    assert(callback_depth == (resumed and 193 or 194), callback_depth)
    assert(handler_depth == callback_depth - 1, handler_depth)
    collectgarbage("collect")
    assert(next(weak) == nil)
end

check(false)
local thread = coroutine.create(function()
    coroutine.yield()
    check(true)
end)
assert(coroutine.resume(thread))
assert(coroutine.resume(thread))
