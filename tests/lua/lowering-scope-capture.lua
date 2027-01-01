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
