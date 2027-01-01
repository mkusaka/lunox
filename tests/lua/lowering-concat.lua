local trace = ""
local function part(tag, bytes)
    trace = trace .. tag
    return bytes, "not a concat operand"
end
local many = part("a", "ab\0") .. part("b", "\255") .. part("c", "Z")
assert(many == "ab\0\255Z" and trace == "abc")
local pair = part("d", "X") .. part("e", "")
assert(pair == "X" and trace == "abcde")
print(trace, #many, #pair)

local reductions = {}
local meta = {}
local function object(text) return setmetatable({text=text}, meta) end
function meta.__concat(a, b)
    assert(type(a) == "table" and type(b) == "table")
    reductions[#reductions + 1] = a.text .. ":" .. b.text
    return object(a.text .. b.text), "ignored"
end
local joined = object("a") .. object("b") .. object("c")
local binary = object("x") .. object("y")
local coercion = (-17) .. "X" .. 0
assert(joined.text == "abc" and binary.text == "xy" and coercion == "-17X0")
assert(table.concat(reductions, ",") == "b:c,a:bc,x:y")
print(joined.text, binary.text, coercion, table.concat(reductions, ","))
