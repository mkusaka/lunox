local x = 42
local function upvalue() return x end
local key = debug.upvalueid(upvalue, 1)
local pointers = {[key] = x}
print(pointers[debug.upvalueid(upvalue, 1)])

-- A preallocated sparse array shrinks on rehash, moving its last live
-- element into the hash part rather than dropping it.
local make = assert(load("return {" .. ("nil,"):rep(127) .. "42}"))
local sparse = make()
sparse[1] = 41
sparse[129] = 43
print(sparse[1], sparse[128], sparse[129], sparse[127])
local erased = make()
erased[129] = 43
print(erased[128], erased[129])

local long = ("long-string"):rep(1024)
local values = {[long] = 42}
print(values[("long-string"):rep(1024)])

-- A long module name reaches lua_setfield with a non-interned string.
local module = ("long-module"):rep(5)
package.preload[module] = function() return 42 end
print(require(module))
package.loaded[module] = false
print(require(module))
package.loaded[module] = nil
print(require(module))
package.preload[module], package.loaded[module] = nil, nil

-- Repeated instructions on one large line replace an existing hash slot
-- in the active-lines table (luaH_setint, not the SETI opcode).
local f = assert(load(("\n"):rep(100) .. "return (function() return 1 end)()"))
print(debug.getinfo(f, "L").activelines[101])

-- Keep the array size at one. Follow the sparse hash-length search by
-- testing each possible next index without relying on the hash seed.
local fields = {"true"}
for i = 1, 128 do fields[#fields + 1] = "h" .. i .. "=nil" end
local border = assert(load("return {" .. table.concat(fields, ",") .. "}"))()
local max = math.maxinteger
local function check_border()
    local n = #border
    assert(border[n] and (n == max or not border[n + 1]))
    return n
end
border[2], border[4] = true, true
local j = 4
if check_border() ~= j then border[4], border[3], j = nil, true, 3 end
while j <= max // 2 - 1 do
    j = 2 * j
    border[j] = true
    if check_border() ~= j then border[j], border[j + 1], j = nil, true, j + 1 end
end
check_border()
border[max] = true
check_border()
print("sparse borders")
