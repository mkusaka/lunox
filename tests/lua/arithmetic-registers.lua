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

local trace = {}
local function operand(v) return type(v) == "table" and v.x or v end
local meta = {
    __add = function(l, r)
        l, r = operand(l), operand(r)
        trace[#trace + 1] = l .. ":" .. r
        return l + r
    end,
    __sub = function(l, r)
        l, r = operand(l), operand(r)
        trace[#trace + 1] = l .. ":" .. r
        return l - r
    end,
}
local lhs, rhs = setmetatable({x=4}, meta), setmetatable({x=9}, meta)
local reg = lhs + rhs
local imm = 5 + lhs
local pool = 900 + lhs
local negated = lhs - 17
assert(reg == 13 and imm == 9 and pool == 904 and negated == -13)
assert(table.concat(trace, ",") == "4:9,5:4,900:4,4:17")
print(reg, imm, pool, negated, table.concat(trace, ","))

local unary_trace = ""
local function unary(tag, result)
    return function(a, b)
        assert(rawequal(a, b))
        unary_trace = unary_trace .. tag
        return result, "ignored"
    end
end
local u = setmetatable({}, {__unm=unary("-", 2), __bnot=unary("~", 3), __len=unary("#", 4)})
assert(-u + ~u + #u == 9 and unary_trace == "-~#")
print(unary_trace)
