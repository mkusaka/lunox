local lib=string
local rev=string.reverse
local s='aB\0c\255'
local alias=s
for i=1,1029 do s=rev(s) end
for i=1,2048 do s=lib.upper(s) end
assert(s=='\255C\0BA' and alias=='aB\0c\255')
for i=1,1026 do s=s:lower() end
assert(s=='\255c\0ba')
for i=1,1033 do s=string.reverse(s) end
assert(s=='ab\0c\255')
local calls=0
local proxy=setmetatable({},{__index=function(t,k) calls=calls+1 return lib[k] end})
for i=1,19 do s=proxy.reverse(s) end
assert(calls==19 and s=='\255c\0ba')
print(calls)
