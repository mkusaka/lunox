collectgarbage("stop")
local iterator = ipairs({})
local finalized = {}

local function finalize(object)
    finalized[#finalized + 1] = object.id
end

local function index(self, key)
    assert(self.id == "state" and key == 9)
    assert(select(2, debug.getlocal(2, 1)) == self)
    assert(select(2, debug.getlocal(2, 2)) == 8)
    assert(select(2, debug.getlocal(2, 3)).id == "extra")
    assert(select(2, debug.getlocal(2, 4)) == key)

    -- The fourth slot holds the pending index above the three arguments.
    assert(debug.setlocal(2, 1, "edited state"))
    assert(debug.setlocal(2, 2, 53))
    assert(debug.setlocal(2, 3, {id = "edited extra"}))
    assert(debug.setlocal(2, 4, 79))
    collectgarbage("collect")
    assert(#finalized == 1 and finalized[1] == "extra")
    assert(self.id == "state" and key == 9)
    assert(select(2, debug.getlocal(2, 1)) == "edited state")
    assert(select(2, debug.getlocal(2, 2)) == 53)
    assert(select(2, debug.getlocal(2, 4)) == 79)

    self = nil
    collectgarbage("collect")
    assert(#finalized == 2 and finalized[2] == "state")
    assert(select(2, debug.getlocal(2, 3)).id == "edited extra")
    return "value"
end

local key, value = iterator(
    setmetatable({id = "state"}, {__index = index, __gc = finalize}),
    8,
    setmetatable({id = "extra"}, {__gc = finalize})
)
assert(key == 79 and value == "value")
print(key, value, table.concat(finalized, ","))
