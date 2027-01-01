local function many()
  print('many')
  return 4, nil, 6, 7
end

local a, b, c, d, e = 1, many()
print(a, b, c, d, e)
a, b = many(), a
print(a, b)
a = 9, many()
print(a)

local t = setmetatable({}, { __newindex = function(_, k, v) print(k, v) end })
t.first, t.second, t.third = many()

local function positional(...)
  local x, y, z = ...
  print(x, y, z)
end
positional(1)
positional(2, nil, 3, 4)

local function packed(...args)
  args[1], args.n = 9, 1
  local x, y = ...
  print(x, y)
end
packed(1, 2)
