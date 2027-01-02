local function guard(fn)
  return setmetatable({}, { __close = fn })
end

local function direct(fail)
  local value = 10
  local closer <close> = guard(function()
    value = 20
    print('captured', value)
    if fail then error('closing return', 0) end
  end)
  return value
end

local function results()
  print('producer')
  return 'first', nil, 'last'
end

local function many()
  do
    local outer <close> = guard(function() print('outer') end)
    local inner <close> = guard(function() print('inner') end)
    return results()
  end
end

print(direct(false))
print(pcall(direct, true))
print(many())
