local trace = {}
local function rank(v) return type(v) == "table" and v.rank or tonumber(v) end
local function relation(op, pred)
    return function(a, b)
        a, b = rank(a), rank(b)
        trace[#trace + 1] = a .. op .. b
        if pred(a, b) then return 0 end -- truthy, but not a boolean
    end
end
local mt = {
    __lt=relation("<", function(a,b) return a < b end),
    __le=relation("<=", function(a,b) return a <= b end),
    __eq=relation("=", function(a,b) return a == b end),
}
local a, b = setmetatable({rank=3}, mt), setmetatable({rank=5}, mt)
local reversed = b > a
local unequal = a ~= b
if not (7 <= b) then
    assert(table.concat(trace, ",") == "3<5,3=5,7<=5")
else
    error("incorrect GEI branch")
end
assert(a < "6" and reversed and unequal and a == a)
assert(table.concat(trace, ",") == "3<5,3=5,7<=5,3<6")
print(table.concat(trace, ","))
