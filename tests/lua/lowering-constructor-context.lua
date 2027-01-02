local function read()
  return ({1})[1], (function() return 7 end)()
end
print(read())

-- Both array and hash hints are nonzero; neither prepopulates a key.
local mixed = {11, 22, field = 33}
assert(mixed[1] == 11 and mixed[2] == 22 and mixed.field == 33)
assert(mixed[0] == nil and mixed[3] == nil and mixed.other == nil)

local function list_values()
  return 9, nil, function() return 12 end
end
local listed = {function() return 5 end, list_values()}
assert(listed[1]() == 5 and listed[2] == 9 and listed[3] == nil and listed[4]() == 12)

local record = {[{}] = function() return 17 end}
local key, value = next(record)
assert(type(key) == 'table' and key ~= record and value() == 17)

local selected = false or {1}
assert(selected[1] == 1 and selected ~= (false or {1}))
assert((true or {error('skipped constructor')}) == true)
assert(not (false or {1}) == false)
assert(not (true or {error('skipped under not')}) == false)
assert((not function() error('closure body ran') end) == false)
local evaluated = false
assert((not {(function() evaluated = true end)()}) == false and evaluated)

local function declared()
  local x = {1}
  return x
end
local first = declared()
assert(first[1] == 1 and first ~= declared())

local target = {}
target[1] = {1}
target.f = function() return target[1][1] end
assert(target[1] ~= first and target.f() == 1)

local function return_list()
  return {1}, function() return 23 end
end
local tab, fun = return_list()
local tab2, fun2 = return_list()
assert(tab[1] == 1 and fun() == 23 and tab ~= tab2 and fun ~= fun2)

-- A record write overlapping a list slot sees Lua's actual flush order.
local fields = '{1,2,3,4,5,6,7,8,9,10,11,12,[1]="record"}'
local function from_params(n, body, ...)
  local names = {}
  for i = 1, n do names[i] = 'p' .. i end
  local maker = assert(load('return function(' .. table.concat(names, ',') ..
    ') ' .. body .. ' end'))()
  return maker(...)
end
local body = 'local t = ' .. fields .. '; return t[1]'
print(from_params(0, body), from_params(180, body))

-- A bare local leaves 80 free slots (batch 10); its arithmetic result
-- occupies one temporary, leaving 79 (batch 1) for the same RHS.
local receiver = setmetatable({}, {__add = function(a, b)
  if a == b then return a end
  return b[1]
end})
local rhs = ' + {1,[1]="record"}'
assert(from_params(174, 'return p1' .. rhs, receiver) == 1)
assert(from_params(174, 'return (p1+p1)' .. rhs, receiver) == 'record')
