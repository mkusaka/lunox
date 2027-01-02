local iter = ipairs({})

-- A hook installed by the lookup itself sees the argument window that
-- was already live during the callback, including its editable extra slot.
collectgarbage("stop")
local function memory()
    collectgarbage("collect")
    return collectgarbage("count") * 1024
end

local function late_hook(nested, reply, check)
    local returns = 0
    local function lookup()
        assert(debug.setlocal(2, 1, false))
        assert(debug.setlocal(2, 2, "edited"))
        assert(debug.setlocal(2, 3, string.rep("z", 257)))
        assert(debug.setlocal(2, 4, "index"))
        debug.sethook(function()
            local info = debug.getinfo(2, "fr")
            if info.func ~= iter then return end
            returns = returns + 1
            if check then
                assert(info.ftransfer == (reply == nil and 5 or 4))
                assert(info.ntransfer == (reply == nil and 1 or 2))
                assert(select(2, debug.getlocal(2, 1)) == false)
                assert(select(2, debug.getlocal(2, 2)) == "edited")
                assert(#select(2, debug.getlocal(2, 3)) == 257)
                assert(select(2, debug.getlocal(2, 4)) == "index")
                assert(select(2, debug.getlocal(2, 5)) == reply)
            end
            local live = memory()
            assert(debug.setlocal(2, 3, false))
            local dead = memory()
            if check then assert(live - dead == 290) end
            if check and reply ~= nil then assert(debug.setlocal(2, 5, "result")) end
        end, "r")
        return reply, "ignored"
    end
    local proxy = setmetatable({}, {__index = lookup})
    local function run()
        local index, value = iter(proxy, 0, "original")
        debug.sethook()
        assert(returns == 1)
        if reply == nil then
            assert(index == nil and value == nil)
        else
            local expected = check and "result" or reply
            assert(index == "index" and value == expected)
        end
        return "done"
    end
    if nested then assert(string.gsub("a", ".", run) == "done") else run() end
end

for _, nested in ipairs{false, true} do
    late_hook(nested, nil, false)
    late_hook(nested, nil, true)
    late_hook(nested, false, false)
    late_hook(nested, false, true)
end

print("ipairs late return hook OK")
