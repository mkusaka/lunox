local previous
previous = setmetatable({}, {__index = function(_, key)
    assert(key == "a")
    local name, args = debug.getlocal(2, 3)
    assert(name == "(C temporary)" and args == previous)
    assert(debug.setlocal(2, 3, {b = 1.25, c = "%0"}))
    collectgarbage("collect")
    return 7, "unused"
end})
local output, count = string.gsub("abc", "(%a)", previous)
assert(output == "71.25%0" and count == 3)

local function replace(key)
    assert(key == "a")
    assert(debug.setlocal(2, 3, function(next_key)
        return next_key == "b" and -0.0 or false
    end))
    collectgarbage("collect")
    return "%1"
end
output, count = string.gsub("abc", "(%a)", replace)
assert(output == "%1-0.0c" and count == 3)

local new_subject, seen = {}, {}
output, count = string.gsub("abc", ".", function(letter)
    seen[#seen + 1] = letter
    assert(debug.setlocal(2, 1, new_subject))
    collectgarbage("collect")
    return false
end)
assert(output == new_subject and count == 3 and table.concat(seen) == "abc")

local source
source = setmetatable({}, {
    __len = function() return 3 end,
    __index = function(_, index)
        assert(index == 1)
        local name, args = debug.getlocal(2, 1)
        assert(name == "(C temporary)" and args == source)
        assert(debug.setlocal(2, 1, {false, "after", 33.0}))
        assert(debug.setlocal(2, 2, "unused"))
        assert(debug.setlocal(2, 3, 99))
        collectgarbage("collect")
        return "before", "unused"
    end,
})
assert(table.concat(source, "/", 1) == "before/after/33.0")

local sequence = setmetatable({}, {
    __len = function()
        assert(debug.setlocal(2, 1, {false, 2.5, "last"}))
        assert(debug.setlocal(2, 2, "\0"))
        assert(debug.setlocal(2, 3, 2))
        collectgarbage("collect")
        return "3"
    end,
    __index = function() error("old target") end,
})
assert(table.concat(sequence, "/", 1) == "2.5\0last")

local bad = setmetatable({}, {
    __name = "custom",
    __tostring = function() error("unexpected tostring") end,
    __concat = function() error("unexpected concat") end,
    __call = function() error("unexpected call") end,
})
local ok, err = pcall(string.gsub, "a", ".", function() return bad end)
assert(not ok and err == "invalid replacement value (a table)", err)
ok, err = pcall(table.concat, {"a", bad}, "|")
assert(not ok and err == "invalid value (table) at index 2 in table for 'concat'", err)
