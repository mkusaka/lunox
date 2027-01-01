-- The pairs frame's editable argument is the only strong reference to
-- its replacement once the coroutine is running again.
local function check(raise)
    local weak = setmetatable({}, {__mode = "v"})
    local function child()
        local object = setmetatable({}, {__pairs = function()
            coroutine.yield("pause")
            collectgarbage("collect")
            local _, value = debug.getlocal(2, 1)
            assert(value ~= nil and value == weak[1] and value.marker == "replacement")
            if raise then error("from pairs", 0) end
            return next, nil, nil
        end})
        local ok, value = xpcall(function()
            local iterator = pairs(object)
            return iterator
        end, function(err)
            collectgarbage("collect")
            assert(err == "from pairs", err)
            return "handled"
        end)
        if raise then
            assert(not ok and value == "handled")
        else
            assert(ok and value == next)
        end
        collectgarbage("collect")
        assert(weak[1] == nil)
    end
    local thread = coroutine.create(child)
    local ok, status = coroutine.resume(thread)
    assert(ok and status == "pause", status)
    local level = 1
    while debug.getinfo(thread, level, "f").func ~= pairs do
        level = level + 1
    end
    weak[1] = {marker = "replacement"}
    assert(debug.setlocal(thread, level, 1, weak[1]))
    ok, status = coroutine.resume(thread)
    assert(ok, status)
    assert(coroutine.status(thread) == "dead")
end
check(false)
check(true)
print("resumed activation roots OK")
