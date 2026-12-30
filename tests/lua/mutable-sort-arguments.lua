local function edit(index, value)
    assert(debug.setlocal(3, index, value) == "(C temporary)")
end

local length_target = {3, 2, 1}
local length_source = setmetatable({}, {
    __len = function()
        edit(1, length_target)
        edit(2, function(a, b) return a < b end)
        return 3
    end,
})
table.sort(length_source, false)
assert(table.concat(length_target) == "123")

local pair = {2, 1}
table.sort(pair, function(a, b)
    edit(3, 7)
    edit(4, 8)
    return a < b
end)
assert(table.concat(pair, ",") == "8,7")

local direct, next_target = {2, 1}, {}
table.sort(direct, function(a, b)
    edit(1, next_target)
    return a < b
end)
assert(table.concat(direct) == "21" and table.concat(next_target) == "12")

local writes = {}
local proxy = setmetatable({}, {
    __len = function() return 2 end,
    __index = function(_, index) return 3 - index end,
    __newindex = function(_, index, value)
        assert(index == 1 and value == 1)
        edit(1, writes)
        edit(3, 42)
    end,
})
table.sort(proxy)
assert(writes[1] == nil and writes[2] == 42)

local calls, switched = 0, {5, 2, 4, 3, 1}
table.sort(switched, function(a, b)
    calls = calls + 1
    edit(2, function(x, y) return x < y end)
    return a < b
end)
assert(calls == 1 and table.concat(switched) == "12345")

local reclaimed = 0
local function watched()
    return setmetatable({}, {__gc = function() reclaimed = reclaimed + 1 end})
end
local root = {watched(), {value = 1}}
table.sort(root, function(a, b)
    root[1] = nil
    edit(3, {value = 77})
    b = nil
    collectgarbage("collect")
    assert(reclaimed == 1 and a.value == 1)
    return true
end)
assert(root[1].value == 1 and root[2].value == 77)

local retained = {}
local watch_proxy = setmetatable({}, {
    __len = function() return 2 end,
    __index = function(_, index)
        if index == 1 then return watched() end
        edit(3, {value = 55})
        collectgarbage("collect")
        assert(reclaimed == 2)
        return {value = 3}
    end,
    __newindex = function(_, index, value) retained[index] = value end,
})
table.sort(watch_proxy, function(a, b) return a.value < b.value end)
assert(retained[1].value == 3 and retained[2].value == 55)

local ranked = {{n = 4}, {n = 2}, {n = 5}, {n = 1}, {n = 3}}
local compared = 0
table.sort(ranked, function(a, b)
    compared = compared + 1
    if compared == 4 then
        local name, pivot = debug.getlocal(2, 3)
        assert(name == "(C temporary)" and pivot == b and pivot.n == 4)
        edit(3, {n = 4, edited = true})
        collectgarbage("collect")
    end
    return a.n < b.n
end)
for index, entry in ipairs(ranked) do assert(entry.n == index) end
assert(ranked[4].edited)

local default_order
local ordered_meta = {
    __lt = function(a, b)
        default_order[1] = nil
        edit(3, {n = 7})
        b = nil
        collectgarbage("collect")
        assert(reclaimed == 3 and a.n == 1)
        return true
    end,
    __gc = function() reclaimed = reclaimed + 1 end,
}
default_order = {setmetatable({n = 2}, ordered_meta), setmetatable({n = 1}, ordered_meta)}
table.sort(default_order)
assert(default_order[1].n == 1 and default_order[2].n == 7)
