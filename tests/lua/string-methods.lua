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
print(n)
