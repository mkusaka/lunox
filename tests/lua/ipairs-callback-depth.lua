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
print("ipairs callback depth and return OK")
