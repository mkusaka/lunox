local function run(protect, position, use_hook)
    local marker = {}
    local weak = setmetatable({}, {__mode="v"})
    local function worker(value)
        local name, success = debug.getlocal(2, position)
        assert(name == "(C temporary)" and success == true)
        assert(debug.getlocal(2, position + 1) == nil)
        if position == 3 then
            assert(select(2, debug.getlocal(2, 1)) == worker)
            assert(select(2, debug.getlocal(2, 2)) == tostring)
        end
        weak[1] = {v=value}
        assert(debug.setlocal(2, position, weak[1]) == name)
        collectgarbage("collect")
        assert(weak[1].v == value)
        if value == 0 then error(marker, 0) end
        if value == 1 then debug.setlocal(2, position, false) end
        return value
    end
    local event, expected = 0
    local function monitor()
        local info = debug.getinfo(2, "fr")
        if info.func ~= protect then return end
        event = event + 1
        if expected == 0 then
            assert(info.ftransfer == position + 2)
            assert(select(2, debug.getlocal(2, position)) == weak[1])
        else
            assert(info.ftransfer == position)
        end
    end
    for i=0,2 do
        expected = i
        if use_hook then debug.sethook(monitor, "r") end
        local state, value
        if position == 3 then
            state, value = protect(worker, tostring, i)
        else
            state, value = protect(worker, i)
        end
        debug.sethook()
        if i == 0 then
            assert(state == false and (value == marker or value == tostring(marker)))
        elseif i == 1 then
            assert(state == false and value == 1)
        else
            assert(state == weak[1] and state.v == 2 and value == 2)
        end
    end
    assert(event == (use_hook and 3 or 0))
    collectgarbage("collect")
    assert(weak[1] == nil)
end
for _, enabled in ipairs({false,true}) do
    run(pcall, 1, enabled)
    run(xpcall, 3, enabled)
end
local function suspended(protect, position)
    local function task()
        coroutine.yield("ready")
        return 65
    end
    local co = coroutine.create(function()
        return protect(task, tostring)
    end)
    local ok, event = coroutine.resume(co)
    assert(ok and event == "ready")
    local n,v = debug.getlocal(co, 2, position)
    assert(n == "(C temporary)" and v == true)
    assert(debug.setlocal(co, 2, position, {42}) == n)
    collectgarbage("collect")
    local success, state, value = coroutine.resume(co)
    assert(success and state[1] == 42 and value == 65)
end
suspended(pcall, 1)
suspended(xpcall, 3)
-- The error function is an editable xpcall slot. A suspended replacement
-- installed from the caller must survive even without another strong root.
local function old_handler() return false end
local function edited()
    assert(debug.setlocal(2, 2, function(e) return e + 1 end) == "(C temporary)")
    collectgarbage("collect")
    error(8, 0)
end
local ok, value = xpcall(edited, old_handler)
assert(not ok and value == 9)
local function paused()
    coroutine.yield()
    error(6, 0)
end
local parked = coroutine.create(function() return xpcall(paused, old_handler) end)
assert(coroutine.resume(parked))
assert(debug.setlocal(parked, 2, 2, function(e) return e * 2 end) == "(C temporary)")
collectgarbage("collect")
local resumed, status, result = coroutine.resume(parked)
assert(resumed and not status and result == 12)
-- Recursive handler failures re-read the original xpcall slot on each
-- attempt, even when a nested xpcall also ran on the same thread.
local function check_retries(in_thread)
    local log = {}
    local function slot()
        for level = 2, 16 do
            local info = debug.getinfo(level, "f")
            if info and info.func == xpcall then return level - 1 end
        end
        error("missing protected caller")
    end
    local function final(e)
        log[#log + 1] = "final"
        return e + 3
    end
    local function middle(e)
        log[#log + 1] = "middle"
        assert(select(2, debug.getlocal(slot(), 2)) == middle)
        assert(debug.setlocal(slot(), 2, final))
        collectgarbage("collect")
        error(e + 2, 0)
    end
    local function initial(e)
        log[#log + 1] = "initial"
        if #log > 1 then return "stale" end
        assert(select(2, debug.getlocal(slot(), 2)) == initial)
        local ok, value = xpcall(function() error(1, 0) end, function(n) return n + 1 end)
        assert(not ok and value == 2)
        assert(debug.setlocal(slot(), 2, middle))
        collectgarbage("collect")
        error(e + 1, 0)
    end
    local function target()
        if in_thread then coroutine.yield() end
        error(7, 0)
    end
    local function main()
        local success, result = xpcall(target, initial)
        assert(not success and result == 13 and table.concat(log, ",") == "initial,middle,final")
    end
    if not in_thread then
        main()
    else
        local thread = coroutine.create(main)
        assert(coroutine.resume(thread))
        collectgarbage("collect")
        assert(coroutine.resume(thread))
        assert(coroutine.status(thread) == "dead")
    end
end
check_retries(false)
check_retries(true)
