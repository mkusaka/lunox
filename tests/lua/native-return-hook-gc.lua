local finalized = 0
local function value()
    return setmetatable({}, {__gc = function() finalized = finalized + 1 end})
end

local target, edit_index, expected
debug.sethook(function(event)
    if event ~= "return" or debug.getinfo(2, "f").func ~= target then return end
    if target == next then
        local _, state = debug.getlocal(2, 1)
        state.key = nil
    end
    assert(debug.setlocal(2, edit_index, "edited"))
    collectgarbage("collect")
    assert(finalized == expected)
end, "r")

target, edit_index, expected = next, 3, 1
local key, result = next({key = value()})
assert(key == "key" and result == "edited")
target, edit_index, expected = pcall, 2, 2
local ok
ok, result = pcall(value)
assert(ok and result == "edited")
target, edit_index, expected = xpcall, 4, 3
ok, result = xpcall(value, function(err) return err end)
assert(ok and result == "edited")

debug.sethook()
print("native return hook GC OK")
