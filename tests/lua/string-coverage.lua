-- Positions, repeat size, and the library's arithmetic fallback.
local s = "abcd"
print(#s:sub(3, 2), s:sub(-9, -8), s:sub(0, 2), s:sub(-2), s:sub(1, 0))
print(s:byte(-9, 1), s:byte(0, 1), s:byte(-1), select('#', s:byte(5)))
print(#string.rep("", 9), pcall(string.rep, "abc", math.maxinteger, "-"))
print(pcall(string.char, -1))
print(pcall(string.dump, print))
print(pcall(string.dump, false))
print("7" - "2", "7" * "2", "7" % "2", "7" ^ "2", "7" / "2", "7" // "2", -"7")
local add = getmetatable("").__add
local proxy = setmetatable({}, {__add = function(a) return a .. "metamethod" end})
print(add("right ", proxy), pcall(add, "2", false))
print(pcall(add, "2", "3\0"))
print(pcall(add, "x", "y"))

-- Matcher extensions and errors not reached by plain search.
print(("\n!Aa0 z"):match("%c%p%u%l%x%s%g"), ("a."):match("%A"))
print(("0abZ9"):match("[a-z]+"), ("abc-"):match("[%-]"))
print(("(a(b)c)"):match("%b()"), ("(a(b)"):match("%b()"), ("abc"):match("%b()"))
print(("start END"):match("%f[%a]%u+%f[%A]"), ("aA"):match("%f[%a]%u"))
print(("a$b"):match("a$b"), ("ab"):match("a$"), ("ab"):match("(a?)b%1"))
print(("abc"):find("", 4), ("abc"):find("x", 5), ("abc"):find("abY", 1, true))
print(("abc"):gmatch(".", math.maxinteger)(), ("a"):gsub("a", "%%"))
for _, start in ipairs{-5, -1, 0} do
    print(("abc"):find(".", start), ("abc"):match(".", start), ("abc"):gmatch(".", start)())
end
print(("a\0b"):find("\0b"), ("a\0b"):find("\0."))
print(("{"):match("[a-z]"), ("-"):match("[a-]"), ("1"):match("%f[%a]"), ("ab"):match("(.)%1"))
print(("7"):match("%d"), ("4"):match("%w"), ("\0"):match("%z") == "\0")
for _, literal in ipairs{"%", "q", "{", "\255"} do
    print(literal:match("%" .. literal) == literal)
end
local empty = ("a"):gmatch("")
print(#empty(), #empty(), empty(), ("ab"):gsub("a*", "x"))
for _, pat in ipairs{")", "%", "[%", "[x%]", "%0", string.rep("()", 33)} do
    print(pcall(string.match, "s", pat))
end
print(pcall(string.gsub, "s", "s", "%2"))
print(pcall(string.gsub, "s", "s", "%z"))
print(pcall(string.gsub, "s", "s", true))

-- Format validation and the separate integer, floating and string paths.
print(string.format("literal: %%|%3c|%u|%8.2f|%e|%G|%a|%A|%4p", 65, -1, 1.25, 1.25, 1.25, 1.25, 1.25, nil))
local q = '"\\\n\0' .. '1\t\127'
print(string.format("%q", q), assert(load("return " .. string.format("%q", q)))() == q)
print(#string.format("%80s", string.rep("z", 100)), string.format("%3s|%8.3s", "a", "abcdef"))
print(string.format("%q %q %q %q %q", math.huge, -math.huge, 0/0, 1.0, math.mininteger))
-- On the reference this fills the local buffer before growing it.
local full = string.rep("z", 1024)
print(#string.format(full .. "x"), #string.format(full .. "%%"), #((full .. "z"):gsub(".", "%%")))
print(#string.format("%q", full), #string.format("%q", full:sub(1, 1023)))
for _, length in ipairs{1022, 1023} do
    print(#string.format("%q", full:sub(1, length) .. '"'))
end
for _, args in ipairs{
    {"%d"}, {"%12.34c", 65}, {"%123d", 1}, {"%" .. string.rep("0", 80) .. "d", 1},
    {"%1q", true}, {"%q", {}}, {"%3s", "a\0b"}, {"%k", 0}, {"%0c", 65},
} do
    print(pcall(string.format, table.unpack(args)))
end
