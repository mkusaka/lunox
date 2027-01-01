local iter = ipairs({})

local function overflow(first)
    local count, receiver = 0
    local function descend()
        count = count + 1
        if first == "ipairs" or (count % 2 == 1) == (first == "gsub") then
            return iter(receiver, 0)
        end
        return string.gsub("a", ".", descend)
    end
    receiver = setmetatable({}, {__index = descend})
    local ok, reason
    if first == "gsub" then
        ok, reason = pcall(string.gsub, "a", ".", descend)
    else
        ok, reason = pcall(iter, receiver, 0)
    end
    assert(not ok and reason == "C stack overflow", reason)
    return count
end

for _, first in ipairs{"ipairs", "gsub", "alternate"} do
    assert(overflow(first) == 196)
    local thread = coroutine.create(function()
        coroutine.yield()
        return overflow(first)
    end)
    assert(coroutine.resume(thread))
    local ok, count = coroutine.resume(thread)
    assert(ok and count == 195, count)
end

local function check_return(present)
    local result = {}
    local weak = setmetatable({}, {__mode = "v"})
    local receiver, indexer, calls, returns = nil, nil, 0, 0
    indexer = function(t, key)
        assert(t == receiver and key == 1)
        assert(debug.setlocal(2, 3, result) == "(C temporary)")
        weak[1] = {}
        assert(debug.setlocal(2, 1, weak[1]) == "(C temporary)")
        collectgarbage("collect")
        assert(weak[1])
        if present then return false, "discarded" end
    end
    receiver = setmetatable({}, {__index = indexer})

    local function hook(event)
        local info = debug.getinfo(2, "fn")
        if event == "call" and info.func == indexer then
            assert(info.name == nil and info.namewhat == "", info.name)
            calls = calls + 1
        elseif event == "return" and info.func == iter then
            returns = returns + 1
            local _, index = debug.getlocal(2, 3)
            assert(index == result)
            if present then
                local _, value = debug.getlocal(2, 4)
                assert(value == false)
                assert(debug.setlocal(2, 4, "edited"))
            else
                local _, value = debug.getlocal(2, 4)
                assert(value == nil)
            end
        end
    end

    local function check()
        local a, b = iter(receiver, 0)
        if present then
            assert(a == result and b == "edited")
        else
            assert(a == nil and b == nil)
        end
        return "b"
    end
    debug.sethook(hook, "cr")
    assert(string.gsub("a", ".", check) == "b")
    assert(check() == "b")
    debug.sethook()
    assert(calls == 2 and returns == 2)
    collectgarbage("collect")
    assert(weak[1] == nil)
end

check_return(false)
check_return(true)

local function callable_overflow()
    local count, receiver = 0
    receiver = setmetatable({}, {
        __call = iter,
        __index = function(state, index)
            assert(state == receiver and index == 1)
            count = count + 1
            return receiver(0)
        end,
    })
    local ok, reason = pcall(receiver, 0)
    assert(not ok and reason == "C stack overflow", reason)
    return count
end

assert(callable_overflow() == 196)
local thread = coroutine.create(function()
    coroutine.yield()
    return callable_overflow()
end)
assert(coroutine.resume(thread))
local ok, count = coroutine.resume(thread)
assert(ok and count == 195, count)

local function lookup() return "value" end
local receiver = setmetatable({}, {__call = iter, __index = lookup})
local calls, returns, lookups = 0, 0, 0
debug.sethook(function(event)
    local info = debug.getinfo(2, "frt")
    if event == "call" and info.func == iter then
        assert(info.extraargs == 1 and info.ftransfer == 1 and info.ntransfer == 2)
        local _, state = debug.getlocal(2, 1)
        assert(state == receiver)
        calls = calls + 1
    elseif event == "call" and info.func == lookup then
        assert(info.extraargs == 0)
        lookups = lookups + 1
    elseif event == "return" and info.func == iter then
        assert(info.extraargs == 1 and info.ftransfer == 3 and info.ntransfer == 2)
        assert(debug.setlocal(2, 4, "edited"))
        returns = returns + 1
    end
end, "cr")
local index, value = receiver(0)
debug.sethook()
assert(index == 1 and value == "edited")
assert(calls == 1 and returns == 1 and lookups == 1)

for _, replies in ipairs{table.pack(), table.pack(nil, "ignored"), table.pack(false, "ignored")} do
    local edited_index = {}
    local callback_count, return_count = 0, 0
    local state
    local function callback(t, key)
        assert(t == state and key == 1)
        assert(debug.setlocal(2, 3, edited_index) == "(C temporary)")
        callback_count = callback_count + 1
        return table.unpack(replies, 1, replies.n)
    end
    state = setmetatable({}, {__call = iter, __index = callback})
    debug.sethook(function(event)
        if event == "return" and debug.getinfo(2, "f").func == iter then
            assert(select(2, debug.getlocal(2, 3)) == edited_index)
            assert(select(2, debug.getlocal(2, 4)) == replies[1])
            return_count = return_count + 1
        end
    end, "r")
    local result = table.pack(pcall(state, 0))
    debug.sethook()
    assert(result[1] and callback_count == 1 and return_count == 1, result[2])
    if replies[1] == nil then
        assert(result.n == 2 and result[2] == nil)
    else
        assert(result.n == 3 and result[2] == edited_index and result[3] == false)
    end
end

print("ipairs callback depth and return OK")
