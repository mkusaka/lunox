local function edit(index, value)
    assert(debug.setlocal(3, index, value) == "(C temporary)")
end

local unpack_source = setmetatable({}, {
    __len = function()
        edit(2, 2)
        edit(3, 4)
        return 4
    end,
    __index = function(_, index)
        if index == 3 then
            edit(1, {[4] = "next"})
            edit(4, {tag = "edited result"})
            collectgarbage("collect")
        end
        return index
    end,
})
local a, b, c = table.unpack(unpack_source, 1, 3)
assert(a.tag == "edited result" and b == 3 and c == "next")

local moved = {}
local source = setmetatable({}, {
    __index = function(_, index)
        assert(index == 1)
        edit(5, setmetatable({}, {
            __newindex = function(_, key, value)
                local name, copy = debug.getlocal(2, 6)
                assert(name == "(C temporary)" and copy == value)
                assert(key == 1 and value == "first")
                edit(1, {false, "second", "third"})
                edit(5, moved)
                collectgarbage("collect")
            end,
        }))
        return "first"
    end,
})
assert(table.move(source, 1, 3, 1, {}) == moved)
assert(moved[1] == nil and moved[2] == "second" and moved[3] == "third")

local order, into = {}, {}
local comparison = {
    __eq = function()
        edit(1, setmetatable({}, {
            __index = function(_, index)
                order[#order + 1] = index
                return index * 10
            end,
        }))
        edit(3, 0)
        edit(5, into)
        return true
    end,
}
assert(table.move(setmetatable({}, comparison), 1, 3, 2, setmetatable({}, comparison)) == into)
assert(table.concat(order, ",") == "3,2,1")
assert(into[2] == 10 and into[3] == 20 and into[4] == 30)

local inserted = {}
local insert_source = setmetatable({}, {
    __len = function()
        edit(2, 2)
        edit(3, "after length")
        return 3
    end,
    __index = function(_, index)
        assert(index == 3)
        edit(1, inserted)
        edit(2, 99)
        edit(3, "after index")
        inserted[2] = "read again"
        return "moved"
    end,
})
table.insert(insert_source, 1, "original")
assert(inserted[2] == "after index" and inserted[3] == "read again" and inserted[4] == "moved")

local shortened = {}
local remove_source = setmetatable({}, {
    __len = function()
        edit(2, 2)
        return 3
    end,
    __index = function(_, index)
        if index == 3 then
            edit(1, shortened)
            edit(3, "edited result")
        end
        return "field" .. index
    end,
})
assert(table.remove(remove_source, 1) == "edited result")
assert(shortened[1] == nil and shortened[2] == "field3" and shortened[3] == nil)

local tail = setmetatable({}, {
    __index = function() return "original" end,
    __newindex = function(_, index, value)
        assert(index == 0 and value == nil)
        local name, removed = debug.getlocal(2, 2)
        assert(name == "(C temporary)" and removed == "original")
        edit(2, "last result")
    end,
})
assert(table.remove(tail) == "last result")

local changed_length = setmetatable({}, {
    __len = function()
        edit(1, {false, 2.5})
        edit(2, 2)
        return 2
    end,
    __index = function() error("old unpack target") end,
})
assert(table.unpack(changed_length, 1) == 2.5)

local bad_position = setmetatable({}, {
    __len = function() edit(2, {}); return 1 end,
})
local ok, err = pcall(table.insert, bad_position, 1, "x")
assert(not ok and err == "bad argument #2 to 'table.insert' (number expected, got table)", err)

local reclaimed = 0
local function old_value()
    return setmetatable({}, {__gc = function() reclaimed = reclaimed + 1 end})
end

local collectible_unpack = setmetatable({}, {
    __len = function() return 2 end,
    __index = function(_, index)
        if index == 1 then return old_value() end
        edit(2, {tag = "new unpack result"})
        collectgarbage("collect")
        assert(reclaimed == 1)
        return 99
    end,
})
local first, second = table.unpack(collectible_unpack)
assert(first.tag == "new unpack result" and second == 99)

local collectible_remove = setmetatable({old_value()}, {
    __len = function() return 2 end,
    __index = function(t, index)
        assert(index == 2)
        rawset(t, 1, nil)
        edit(3, {tag = "new removed result"})
        collectgarbage("collect")
        assert(reclaimed == 2)
        return 37
    end,
})
assert(table.remove(collectible_remove, 1).tag == "new removed result")
assert(collectible_remove[1] == 37)

local hooked = setmetatable({}, {
    __len = function() return 2 end,
    __index = function(_, index) return index end,
    __newindex = function() end,
})
local return_slot
debug.sethook(function()
    local frame = debug.getinfo(2, "f")
    if frame and frame.func == table.insert then
        local _, value = debug.getlocal(2, 3)
        return_slot = value
    end
end, "r")
table.insert(hooked, 1, "consumed")
debug.sethook()
assert(type(return_slot) == "table")

local in_place_target = {false, "second"}
local in_place = setmetatable({}, {
    __index = function(_, index)
        assert(index == 1)
        edit(1, in_place_target)
        return "first"
    end,
})
assert(table.move(in_place, 1, 2, 7) == in_place_target)
assert(in_place_target[7] == "first" and in_place_target[8] == "second")

local append_target = {}
local append_source = setmetatable({}, {
    __len = function()
        edit(1, append_target)
        edit(2, "edited append")
        return 1
    end,
})
table.insert(append_source, "initial")
assert(append_target[1] == nil and append_target[2] == "edited append")
