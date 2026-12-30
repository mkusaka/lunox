local t={}
local ok,msg=pcall(function() return t:missing() end)
print(ok,msg:match("method 'missing'") ~= nil)
ok,msg=pcall(function() return t:abcdefghijklmnopqrstuvwxyz0123456789abcdef() end)
print(ok,msg:match("field 'abcdefghijklmnopqrstuvwxyz0123456789abcdef'") ~= nil)
local count=0
local function get()
 count=count+1
 return setmetatable({value=41},{__index=function(t,k)
   return function(self,n) assert(self==t) return self.value+n end
 end})
end
local obj=get()
print(obj:sum(1),get():sum(2),obj:abcdefghijklmnopqrstuvwxyz0123456789abcdef(3),count)
