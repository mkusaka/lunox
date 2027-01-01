local function read()
  return ({1})[1], (function() return 7 end)()
end
print(read())

-- A record write overlapping a list slot sees Lua's actual flush order.
local fields = '{1,2,3,4,5,6,7,8,9,10,11,12,[1]="record"}'
local function from_params(n)
  local names = {}
  for i = 1, n do names[i] = 'p' .. i end
  local maker = assert(load('return function(' .. table.concat(names, ',') ..
    ') local t = ' .. fields .. '; return t[1] end'))()
  return maker()
end
print(from_params(0), from_params(180))
