local s = {}
local m = { __concat = function(a, b)
    local text = "(" .. tostring(a) .. tostring(b) .. ")"
    s[#s+1] = text
    return text
end, __tostring = function(t) return t.name end }
local a,b,c = setmetatable({name="a"}, m), setmetatable({name="b"}, m), setmetatable({name="c"},m)
local text = a ..
    b .. c ..
    2 + 3 ^ 2 ^ 1
assert(text == "(a(b(c11.0)))" and table.concat(s, "|") == "(c11.0)|(b(c11.0))|(a(b(c11.0)))")
assert("a" .. 2 + 3 .. 4 == "a54" and 2^3^2 == 512)
