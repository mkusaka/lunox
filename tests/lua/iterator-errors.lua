-- A rejected iterator reports the line of its call and its role.
local suffix = " value (for iterator 'for iterator')"
local function rejected(source, expected)
    local text = assert(load(source, "=loop"))
    for _, f in ipairs{text, assert(load(string.dump(text)))} do
        local ok, message = pcall(f)
        assert(not ok and message == expected .. suffix, message)
    end
end
rejected("\n local a\n for k,v in 3\n do\n print(k)\n end", "loop:3: attempt to call a number")
rejected("\n\n for k,v in\n 3\n do\n print(k)\n end", "loop:4: attempt to call a number")
rejected("for _ in setmetatable({}, {__name='Box'}) do end", "loop:1: attempt to call a Box")
rejected("for _ in setmetatable({}, {__call=1}) do end", "loop:1: attempt to call a number")
local sum = 0
for i in setmetatable({}, {__call = function(_, _, i) i = (i or 0) + 1 return i < 4 and i or nil end}) do
    sum = sum + i
end
assert(sum == 6)
