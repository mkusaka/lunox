local t
t=setmetatable({}, {__index=function(self,key)
 assert(self==t and key=='x')
 return setmetatable({}, {__len=function(v) assert(t==v) return 42 end})
end})
t=t.x
t=#t
print(t)
