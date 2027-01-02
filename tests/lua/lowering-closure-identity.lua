local function factory(value)
  local function change(n)
    value = n
  end
  local function wrapper()
    return function(add)
      return value + add
    end
  end
  return wrapper(), change
end

local first, change = factory(7)
local second = factory(7)
change(20)
print(first ~= second, first(1), second(1))
do
  local first = (function() return 90 end)
  print(first(), second(2))
end
