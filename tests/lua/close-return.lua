local function direct()
 local x=1
 local guard <close> = setmetatable({},{__close=function()
    x=11
    print(debug.getlocal(2,1))
    print(debug.setlocal(2,1,42))
    print('cap',x)
 end})
 return x
end
print(direct())
local function temps()
 local x=1
 local guard <close> = setmetatable({},{__close=function()
    print(debug.getlocal(2,3))
    print(debug.setlocal(2,3,42))
 end})
 return x,2
end
print(temps())
