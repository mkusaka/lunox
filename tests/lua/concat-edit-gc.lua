local function check(edit_in_length, protected)
    local weak = setmetatable({}, {__mode = "v"})
    local function extra()
        local value = {}
        weak.old = value
        return value
    end
    local function edit()
        local replacement = {}
        weak.new = replacement
        assert(debug.setlocal(3, 5, replacement) == "(C temporary)")
        replacement = nil
        collectgarbage("collect")
        assert(weak.old == nil and weak.new ~= nil)
    end
    local sequence = setmetatable({}, {
        __len = edit_in_length and function()
            edit()
            return 2
        end or nil,
        __index = function(_, key)
            if key == 1 and not edit_in_length then edit() end
            collectgarbage("collect")
            assert(weak.old == nil and weak.new ~= nil)
            return key
        end,
    })
    local joined
    if protected then
        local ok
        ok, joined = xpcall(table.concat, function(err) return err end, sequence, ",", 1, 2, extra())
        assert(ok, joined)
    else
        joined = table.concat(sequence, ",", 1, 2, extra())
    end
    assert(joined == "1,2")
    collectgarbage("collect")
    assert(next(weak) == nil)
end
check(false)
check(true)
local co = coroutine.create(function()
    coroutine.yield()
    check(false)
    check(true)
    check(false, true)
    check(true, true)
end)
assert(coroutine.resume(co))
assert(coroutine.resume(co))
