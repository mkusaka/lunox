-- These are all literals so the compiler exercises the object arithmetic
-- helpers instead of leaving the calculations to the register VM.
print(7 & 3, 4 | 2, 7 ~ 3, 8.0 & 7, 7 & 8.0, 2.0 & 3.0)
print(2.0 - 1, 3 * 1.5, 5.0 // 2, 5 % 2.0, 4 / 2.0, 4.0 ^ 2.0)
print(5 ^ 2, 5.0 / 2, 2.0 - 1.5, 2 - 1.5)

-- Hit the subnormal, normalized and saturated parameter encodings.
for _, value in ipairs {0, 1, 6, 11, 12, 13, 99, 396800, math.maxinteger} do
    collectgarbage("param", "stepmul", value)
    print(value, collectgarbage("param", "stepmul"))
end

for _, input in ipairs {
    "9223372036854775807", "9223372036854775808", "-9223372036854775808", "9999999999999999999",
    string.rep("1", 201) .. ".?",
} do
    print(math.type(tonumber(input)))
end
local _, message = load("return\n)")
print(message)

local label, variable = string.rep("l", 1024), string.rep("v", 2048)
_, message = load(("goto %s; local %s; ::%s:: return"):format(label, variable, label), "=format")
print(message)
