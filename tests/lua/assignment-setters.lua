-- The right-hand setter can edit a pending earlier store. Register
-- cells keep the replacement alive while a weak old value disappears.
local weak = setmetatable({}, {__mode = "v"})
local calls = 0
local receiver = setmetatable({}, {__newindex = function(_, k, v)
    calls = calls + 1
    if k == "first" then
        assert(v == weak[2] and v.changed)
        return
    end
    assert(k == "last" and v == 13)
    local edits = 0
    for i = 1, 12 do
        local label, old = debug.getlocal(2, i)
        if not label then break end
        if label == "(temporary)" and old == weak[1] then
            local replacement = {changed = true}
            weak[2] = replacement
            assert(debug.setlocal(2, i, replacement) == label)
            edits = edits + 1
        end
    end
    assert(edits == 1)
    collectgarbage()
    assert(weak[1] == nil and weak[2] ~= nil)
end})
local function pair()
    local value = {}
    weak[1] = value
    return value, 13
end
local function write()
    receiver.first, receiver.last = pair()
end
write()
assert(calls == 2)

local sparse = setmetatable({}, {__newindex = function(_, key, value)
    if key == "last" then
        assert(value == nil)
        assert(debug.setlocal(2, 1, 42) == "(temporary)")
    else
        assert(key == "first" and value == 42)
    end
end})
local function none() end
local function fill()
    sparse.first, sparse.last = none()
end
fill()
