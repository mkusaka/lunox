local events = {}
local mt = {__add = function(a,b)
  events[#events+1] = a.x
  return a.x + (type(b) == "table" and b.x or b)
end}
local a,b=setmetatable({x=7},mt),setmetatable({x=9},mt)
b=a+b
assert(b==16 and events[1]==7)
a=a+128
assert(a==135 and events[2]==7)
local function nextval(v) return v+1 end
assert(nextval(math.maxinteger)==math.mininteger)
assert(nextval("41")==42)
local n=0
for i=1,40 do n=n+i end
assert(n==820)
local x,y=8,3
x,y=x-y,x+y
assert(x==5 and y==11)
local p,q=y+128,x+127
local function pair() return x,y end
assert(p==139 and q==132)
print(n,a,b,p,q,pair())
