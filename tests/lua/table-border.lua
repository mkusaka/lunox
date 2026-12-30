-- Restrict exact expectations to the preallocated array. A hash search
-- may legitimately select different borders with a different state seed.
local t = table.create(16)
t[1], t[8], t[15] = true, true, true
assert(#t == 8)
t[8], t[7] = nil, true
assert(rawlen(t) == 7)
t[8], t[9], t[16] = true, true, true
assert(#t == 9)
t[9], t[8], t[7] = nil, nil, nil
assert(rawlen(t) == 1)
t[8] = true
assert(#t == 1)
setmetatable(t, {__len=function() return 99 end})
assert(#t == 99 and rawlen(t) == 1)

-- A previous full or empty prefix also affects later holey queries.
local u = table.create(16)
assert(#u == 0)
u[1], u[8] = true, true
assert(rawlen(u) == 1)
for i=1,16 do u[i] = i end
assert(#u == 16)
for i=2,14 do u[i] = nil end
assert(#u == 16)
u[16] = nil
assert(rawlen(u) == 15)

-- Rehashing even with an unchanged array size resets the initial hint.
local v = table.create(16)
for i=1,16 do v[i] = i end
assert(#v == 16)
v[9] = nil
assert(#v == 16)
v.field = true
assert(rawlen(v) == 8)
