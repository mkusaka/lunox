local n=math.maxinteger
for i=8193,1,-2 do n=i+n end
print(n)
for i=1,1030 do n=i-n end
print(n)
local a=1
for i=1,9 do a=a+a end
print(a)
local b=13
for i=1,2049 do b=i~b end
print(b)
local c=7
for i=1,1025 do c=3*c end
print(c)
