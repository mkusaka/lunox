local n = 0
local function f()
  n = n + 1
  return n
end

local v = f()
assert(n == 1 and v == 1)
local function forward(...)
  return ...
end
local all = table.pack(forward(f()))
assert(n == 2 and all.n == 1 and all[1] == 2)

local t = setmetatable({}, {
  __index = function()
    n = n + 1
    return n
  end,
  __newindex = function(_, _, value)
    n = value
  end,
})
assert(t.missing == 3 and n == 3)
t.value = 4
assert(n == 4)
print(n, v, all[1])

local surviving, held = 0
local function guard(close)
  return setmetatable({}, { __close = close })
end

do
  local ending = 11
  held = function() return ending end
  local resource <close> = guard(function()
    ending = 12
    surviving = 13
  end)
end
assert(surviving == 13 and held() == 12)

local left = 1
local function right()
  left = 5
  return 3
end
assert(left + right() == 8)
