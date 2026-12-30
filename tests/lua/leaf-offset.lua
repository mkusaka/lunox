local n=math.maxinteger
for i=1,3099 do n=n+512 end
print(n)
for i=1,1026 do n=i+n end
print(n)
for i=1,1026 do n=n-129 end
print(n)
for i=1,1026 do n=i+32768 end
print(n)
local function f(x) return x-5000 end
for i=1,1026 do n=f(n) end
print(n)
local t=0
for i=1,1030 do t=t+1000.5 end
print(t,math.type(t))
local a=1
for i=1,9 do a=a+a end
print(a)
