local function check(target, event)
    local calls, live = 0, 0
    local weak = setmetatable({}, {__mode = "v"})
    local mt = {}
    mt[event] = function()
        for slot = 1, 2 do
            local replacement = {}
            weak[slot] = replacement
            assert(debug.setlocal(2, slot, replacement))
        end
        error("sentinel", 0)
    end
    local x, y = setmetatable({}, mt), setmetatable({}, mt)
    local thread = coroutine.create(function()
        coroutine.yield()
        local ok, message = xpcall(target, function(err)
            calls = calls + 1
            if err ~= "sentinel" then return err end
            local level = 2
            local frame = debug.getinfo(level, "f")
            while frame and frame.func ~= target do
                level = level + 1
                frame = debug.getinfo(level, "f")
            end
            if not frame then return "missing target" end
            collectgarbage("collect")
            for slot = 1, 2 do
                local name, value = debug.getlocal(level, slot)
                if name == "(C temporary)" and value ~= nil and value == weak[slot] then
                    live = live + 1
                end
            end
            return "caught"
        end, x, y)
        assert(not ok and message == "caught")
        assert(calls == 1 and live == 2)
        collectgarbage("collect")
        assert(next(weak) == nil)
    end)
    assert(coroutine.resume(thread))
    assert(coroutine.resume(thread))
end
check(math.min, "__lt")
check(math.max, "__lt")
check(tostring, "__tostring")
