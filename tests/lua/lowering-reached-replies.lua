local n = 0
local function empty()
  n = 1
end
for _ in empty do error('empty iterator entered') end
assert(n == 1)

local function next_item(_, control)
  n = n + 1
  if control < 2 then return control + 1 end
end
local saved = {}
for item in next_item, nil, 0 do
  assert(n == item + 1)
  saved[item] = function() return item end
end
assert(n == 4 and saved[1]() == 1 and saved[2]() == 2)

n = 0
local function condition()
  n = n + 1
  return n < 2
end
while condition() do assert(n == 1) end
assert(n == 2)
n = 0
repeat
  assert(n < 2)
until not condition()
assert(n == 2)
n = 0
if not condition() then
  error('wrong branch')
elseif n ~= 1 then
  error('stale elseif local')
end

local object = setmetatable({}, { __index = function()
  n = 3
  return function(self, value) return self, value end
end })
local self, value = object:method(n)
assert(self == object and value == 3)

local function header(value)
  n = n + 1
  return value
end
local iterations = {}
for i = header(1), header(2), header(1) do
  assert(n == 6 and (i == 1 or i == 2))
  iterations[i] = function() return i end
end
assert(iterations[1]() == 1 and iterations[2]() == 2)
local read_outer
for i = 1, 2 do
  assert(i == 1 or i == 2)
  read_outer = function() return n end
end
assert(read_outer() == 6)

local function resource()
  return setmetatable({}, { __close = function() n = n + 1 end })
end
do
  local guard <close> = resource()
end
assert(n == 7)
local function setup()
  n = 8
  return function() assert(n == 8) end, nil, nil, resource()
end
for _ in setup() do error('empty iterator entered') end
assert(n == 9)

local function tail()
  local captured = 0
  local function arg()
    captured = 1
    return 2
  end
  local function callee(value)
    assert(captured == 1)
    captured = value
    return function() return captured end
  end
  return callee(arg())
end
assert(tail()() == 2)
print('reached replies', n)
