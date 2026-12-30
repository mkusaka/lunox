local a,b,c,d=math.maxinteger,math.mininteger,0,2
for i=8193,1,-2 do a=a+i end
for i=1,8193,2 do b=b-i end
for i=1,4096 do c=c+math.maxinteger end
local k=math.mininteger+1
for i=1,2048 do d=d-k end
print(a,b,c,d)
