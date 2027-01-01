local function hex(s)
    return (s:gsub(".", function(b) return ("%02x"):format(b:byte()) end))
end

-- Native types, signed extension, and endianness on the wide integer paths.
local formats = "=bHlLjJTfni"
local packed = string.pack(formats, -128, 65535, -1, 2, -3, 4, 5, 1.25, 2.5, -6)
print(#packed, string.packsize(formats), string.unpack(formats, packed))
for _, prefix in ipairs{"<", ">"} do
    local fmt = prefix .. "!8 b i16 I16 c4 z x"
    packed = string.pack(fmt, 1, -2, 3, "a", "end")
    print(hex(packed), string.unpack(fmt, packed))
    local corrupt = string.rep("\0", 8) .. "\1" .. string.rep("\0", 7)
    print(pcall(string.unpack, prefix .. "I16", corrupt))
end
local align = "!8 b Xd d"
print(string.packsize(align), string.packsize("c0"), string.unpack(align, string.pack(align, -1, 1.25)))
local full = string.rep("z", 1024)
print(#string.pack("z", full), #string.pack("c1024x", full), #string.pack("c1537!8i8", full, 0))
-- Nine bytes plus this width exceed Lua's size limit without allocating the field.
local wide = "c9223372036854775799"
print(pcall(string.pack, string.rep("x", 9) .. wide, "a"))
print(pcall(string.pack, "b" .. string.rep("x", 8) .. wide, 1, "a"))
print(string.packsize(wide .. "c8"))
print(pcall(string.packsize, wide .. "!16Xi16"))
print(pcall(string.packsize, "c9000000000000000000c223372036854775808?"))
for _, fmt in ipairs{
    "i0", "i17", "c", "?", "X", "Xc1", "Xz", "!8Xi3", "z", "s4",
    "c92233720368547758077", "c9000000000000000000c223372036854775808",
} do
    print(pcall(string.packsize, fmt))
end
for _, pair in ipairs{{"b", -129}, {"b", 128}, {"B", -1}, {"c1", "ab"}, {"s1", string.rep("s", 256)}, {"z", "a\0b"}} do
    print(pcall(string.pack, pair[1], pair[2]))
end
print(pcall(string.unpack, "b", "", 2))
print(pcall(string.unpack, "b", ""))
print(pcall(string.unpack, "z", "abc"))
print(pcall(string.unpack, "s1", "\4abc"))
print(string.unpack(">s8", string.pack(">s8", "z")))
for _, start in ipairs{-5, -1, 0} do
    print(string.unpack("B", "abc", start))
end
