local expected = debug.getinfo(1,"S").source == "=?" and "(temporary)" or "x"
local function f()
 local x=5
 local save=function() return x end
 local guard <close> = setmetatable({},{__close=function()
   coroutine.yield('paused')
   assert(debug.setlocal(2,1,51)==expected)
   collectgarbage()
   print(save())
 end})
 return (x)
end
local co=coroutine.create(f)
print(coroutine.resume(co))
print(coroutine.resume(co))
