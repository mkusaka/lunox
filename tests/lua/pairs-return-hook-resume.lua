local function exercise(suspend, extra_results)
    local weak = setmetatable({}, {__mode = "v"})
    local function tracked(key)
        local value = {}
        weak[key] = value
        return value
    end

    local returns = 0
    local function hook()
        local info = debug.getinfo(2, "fr")
        if info.func ~= pairs then return end
        returns = returns + 1
        assert(info.ftransfer == 3 and info.ntransfer == 4)
        local name, value = debug.getlocal(2, 1)
        assert(name == "(C temporary)" and value == weak.receiver and value)
        name, value = debug.getlocal(2, 2)
        local key = suspend and "parked" or "callback"
        assert(name == "(C temporary)" and value == weak[key] and value)
        collectgarbage("collect")
        assert(weak.original == nil and weak.discarded == nil)
        assert(debug.setlocal(2, info.ftransfer + 1, "edited result") == "(C temporary)")
    end

    local receiver = setmetatable({}, {__pairs = function()
        assert(debug.setlocal(2, 1, tracked("receiver")) == "(C temporary)")
        assert(debug.setlocal(2, 2, tracked("callback")) == "(C temporary)")
        if suspend then
            local first, second = coroutine.yield("ready", 17)
            assert(first == nil and second == 23)
            local name, value = debug.getlocal(2, 2)
            assert(name == "(C temporary)" and value == weak.parked and value)
        end
        debug.sethook(hook, "r")
        if extra_results then
            return "generator", 5, nil, false, tracked("discarded")
        end
    end})

    local function run()
        local result = table.pack(pairs(receiver, tracked("original")))
        debug.sethook()
        assert(returns == 1 and result.n == 4 and result[2] == "edited result")
        assert(result[3] == nil)
        if extra_results then
            assert(result[1] == "generator" and result[4] == false)
        else
            assert(result[1] == nil and result[4] == nil)
        end
    end

    if suspend then
        local thread = coroutine.create(run)
        local ok, first, second = coroutine.resume(thread)
        assert(ok and first == "ready" and second == 17)
        assert(debug.getinfo(thread, 2, "f").func == pairs)
        assert(debug.setlocal(thread, 2, 2, tracked("parked")) == "(C temporary)")
        collectgarbage("collect")
        assert(weak.original == nil and weak.callback == nil)
        assert(weak.receiver and weak.parked)
        assert(coroutine.resume(thread, nil, 23))
    else
        run()
    end

    collectgarbage("collect")
    assert(next(weak) == nil)
end

for _, suspend in ipairs{false, true} do
    exercise(suspend, false)
    exercise(suspend, true)
end

-- With no Lua method frame, resume replies go straight to the pairs row.
local receiver = setmetatable({}, {__pairs = coroutine.yield})
local thread = coroutine.create(function()
    local reply = table.pack(pairs(receiver))
    assert(reply.n == 4 and reply[1] == nil and reply[2] == "state")
    assert(reply[3] == false and reply[4] == 42)
end)
local ok, value = coroutine.resume(thread)
assert(ok and value == receiver)
assert(coroutine.resume(thread, nil, "state", false, 42, "discarded"))

print("pairs callback return hook OK")
