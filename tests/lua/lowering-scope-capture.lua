local first, second
local outer = 10
do
  local value = 11
  first = function() return value, outer end
end
do
  local value = 22
  second = function() value = value + 1; return value end
end
print(first())
print(second())
outer = 20
print(first())
print(second())

local jumped, broken
local function jump_out()
  do
    local value = 31
    jumped = function() return value end
    goto done
  end
  ::done::
  local reused = 32
  return reused
end
local function break_out()
  while true do
    local value = 41
    broken = function() return value end
    break
  end
  do
    local reused = 42
    return reused
  end
end
local function return_out()
  do
    local value = 51
    return function() return value end
  end
end
print(jump_out(), jumped())
print(break_out(), broken())
print(return_out()())
