local function fixed(x, y)
    return x, y, false
end
local function open(...)
    return "head", ...
end
local function closing(resource, ...)
    local owned <close> = resource
    return ...
end

local a, b, c = fixed(nil, 8)
assert(a == nil and b == 8 and c == false)
local head, x, y, z = open(nil, 21, 34)
assert(head == "head" and x == nil and y == 21 and z == 34)
local saved, count = {}, 0
local function close(ok)
    return setmetatable({}, {__close = function()
        count = count + 1
        if not ok then error(saved, 0) end
    end})
end
local m, n, o = closing(close(true), 55, nil, 89)
assert(m == 55 and n == nil and o == 89 and count == 1)
local ok, err = pcall(closing, close(false), "not delivered")
assert(not ok and err == saved and count == 2)
