local t
t=setmetatable({}, {
 __mul=function(a,b) assert(a==512 and b==t) return b end,
 __sub=function(a,b) assert(a==t and b==1) return 12 end
})
t=512*t
t=t-1
print(t)
