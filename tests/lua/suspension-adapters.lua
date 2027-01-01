local function check()
    -- The heap frame must consult the closure's current upvalues on resume.
    local x, y = 7, 9
    local function body()
        coroutine.yield()
        return x
    end
    local function replacement() return y end
    local co = coroutine.create(body)
    assert(coroutine.resume(co))
    debug.upvaluejoin(body, 2, replacement, 1)
    local ok, value = coroutine.resume(co)
    assert(ok and value == 9, value)

    local wrapped = coroutine.wrap(function() coroutine.yield(6); return 7 end)
    assert(wrapped() == 6 and wrapped() == 7)

    -- The protected reserve admits the handler but must refuse to resume its child.
    co = coroutine.create(function() coroutine.yield(); return 21 end)
    assert(coroutine.resume(co))
    local observed
    local function handler(why)
        local resumed, reason = coroutine.resume(co)
        observed = why == "C stack overflow" and not resumed and reason == why
    end
    local function descend() local _ = xpcall(descend, handler) end
    assert(coroutine.resume(coroutine.create(descend)))
    assert(observed and coroutine.status(co) == "suspended")

    -- A reader must not run after the native-depth check rejects it.
    local called, refused
    local function read()
        called = true
    end
    local function pad(n)
        if n > 0 then return pcall(pad, n - 1) end
        local chunk, reason = load(read)
        refused = chunk == nil and reason:find("C stack overflow", 1, true)
    end
    pad(197)
    assert(refused and not called)

    -- Even a temporary resume argument survives collection in the return hook.
    local weak = setmetatable({}, {__mode = "v"})
    local retained
    debug.sethook(function(event)
        if event == "return" and debug.getinfo(2, "f").func == coroutine.resume then
            debug.sethook()
            collectgarbage("collect")
            retained = weak[1] ~= nil
        end
    end, "r")
    assert(coroutine.resume(coroutine.create(function()
        weak[1] = coroutine.running()
        coroutine.yield()
    end)))
    assert(retained)
end

check()
assert(load(string.dump(check)))()
