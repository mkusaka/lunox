local s='a\0bc'
for i=1,1027 do s=s:reverse() end
assert(s=='cb\0a')
for i=1,1026 do s=s:reverse() end
assert(s=='cb\0a')
local old=getmetatable('')
local n=0
debug.setmetatable('', {__index=function(_,k)
    n=n+1
    return old.__index[k]
end})
for i=1,19 do s=s:reverse() end
debug.setmetatable('',old)
assert(n==19 and s=='a\0bc')

-- A replacement table only reads the first capture. A callback
-- consumes every capture before entering its body.
local subject, pattern = "abcd", "(ab)("
local out, count = subject:gsub(pattern, {ab = "Z"})
assert(out == "Zcd" and count == 1)
local called = false
local ok, why = pcall(string.gsub, subject, pattern, function()
    called = true
end)
assert(not ok and not called and why:find("unfinished capture", 1, true))
assert(subject:gsub(pattern, "Z") == "Zcd")
assert(subject:gsub(pattern, "<%1>") == "<ab>cd")
assert(subject:gsub(pattern, "<%0>") == "<ab>cd")
assert(not pcall(string.gsub, subject, pattern, "%2"))
assert(not pcall(string.match, subject, pattern))
assert(not pcall(string.find, subject, pattern))
print(n)
