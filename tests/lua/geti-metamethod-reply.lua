local function read(table_value)
    return table_value[4]
end

local marker = {}
local calls = 0
local receiver = {[4] = false}
setmetatable(receiver, {
    __index = function(t, key)
        assert(t == receiver and key == 4)
        calls = calls + 1
        return marker, "extra"
    end,
})

assert(read(receiver) == false and calls == 0)
receiver[4] = nil
local result, extra = read(receiver)
assert(result == marker and extra == nil and calls == 1)

getmetatable(receiver).__index = function(t, key)
    assert(t == receiver and key == 4)
end
assert(read(receiver) == nil)
assert(read({}) == nil)

getmetatable(receiver).__index = type
assert(read(receiver) == "table")

local function read_with_edit(t)
    local state = "before"
    getmetatable(t).__index = function()
        state = "after"
        return marker
    end
    local value = t[4]
    return state, value
end
local state, value = read_with_edit(receiver)
assert(state == "after" and value == marker)

getmetatable(receiver).__index = function(t, key)
    calls = calls + 1
    rawset(t, key, marker)
    error(marker, 0)
end
local destination = "unchanged"
local ok, caught = pcall(function()
    destination = receiver[4]
end)
assert(not ok and caught == marker and destination == "unchanged")
assert(read(receiver) == marker and calls == 2)

receiver[4] = nil
getmetatable(receiver).__index = error
ok, caught = pcall(read, receiver)
assert(not ok and caught == receiver)
assert(not pcall(read, false))

getmetatable(receiver).__index = false
destination = "unchanged"
ok, caught = pcall(function()
    destination = read(receiver)
end)
assert(not ok and caught:find("attempt to index a boolean value", 1, true))
assert(destination == "unchanged" and rawget(receiver, 4) == nil)
local terminal_metatable = {__index = getmetatable}
local native_target = setmetatable({}, terminal_metatable)
getmetatable(receiver).__index = native_target
assert(read(receiver) == terminal_metatable)
terminal_metatable.__index = error
ok, caught = pcall(read, receiver)
assert(not ok and caught == native_target)
print("GETI metamethod reply")
