local text = utf8.char(65, 0xE9, 0x20AC, 0x10FFFF)
print(#utf8.char(), #utf8.char(0x7FFFFFFF), #text, utf8.len(text, -#text, -1))
print(pcall(utf8.char, -1))
print(pcall(utf8.char, 0x80000000))
print(pcall(utf8.len, text, 0))
print(pcall(utf8.len, text, #text + 2))
print(pcall(utf8.len, text, -#text - 1))
print(pcall(utf8.len, text, 1, #text + 1))
print(pcall(utf8.codepoint, text, -#text - 1, -1))
print(pcall(utf8.codepoint, text, 1, #text + 1))
print(select("#", utf8.codepoint(text, 2, 1)), utf8.len(text, 1, -#text - 1))
print(select("#", utf8.codepoint(text, 1, -#text - 1)), utf8.codepoint(text, -#text, -#text))

-- Include the extended lengths and every rejection class in the decoder.
for _, s in ipairs{
    text, utf8.char(0xD7FF, 0xE000), utf8.char(0xD800), utf8.char(0x110000),
    utf8.char(0x200000), utf8.char(0x4000000), utf8.char(0x7FFFFFFF),
    "\128", "\254", "\255", "\194", "\194x", "\192\128", "\224\128\128",
    "a\128", "x\194\128\128", "",
} do
    for _, lax in ipairs{false, true} do
        print(utf8.len(s, 1, -1, lax))
        print(pcall(utf8.codepoint, s, 1, -1, lax))
        local ok, iter, state, initial = pcall(utf8.codes, s, lax)
        if not ok then
            print(ok, iter)
        else
            local step, pos, code = pcall(iter, state, initial)
            print(step, pos, code)
            if step and pos then print(pcall(iter, state, pos)) end
            print(select("#", iter(state, -1)))
        end
    end
end

print(utf8.offset(text, 2))
print(utf8.offset(text, -1))
print(utf8.offset(text, 0, 5))
print(utf8.offset(text, 0, -1))
print(utf8.offset(text, 1, #text + 1))
print(utf8.offset(text, 9), utf8.offset(text, -9))
print(utf8.offset("a\128", 0, 2))
print(pcall(utf8.offset, "\128", 0, 1))
print(pcall(utf8.offset, text, 1, 3))
print(pcall(utf8.offset, text, 1, 0))
print(pcall(utf8.offset, text, 1, #text + 2))
print(pcall(utf8.offset, text, 1, -#text - 1))
