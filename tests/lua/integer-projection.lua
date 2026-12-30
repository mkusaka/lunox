local n,c=0,2
local function nextval(x) c=c+7 return x*3 end
for i=4099,1,-2 do n=nextval(i) end
print(n,c)
local function capture(x) c=c+1 return x end
for i=1,2050 do n=capture(c) end
print(n,c)
local function alias(x) n=n+2 return x+1 end
for i=1,1030 do n=alias(n) end
print(n,c)
local function sub(x) return x-200 end
for i=1,1024 do n=sub(i) end
print(n)
