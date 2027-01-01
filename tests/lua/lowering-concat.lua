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
