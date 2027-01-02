local function guard(tag, fail)
  return setmetatable({}, { __close = function()
    print('close', tag)
    if fail then error(tag, 0) end
  end })
end

local function counted()
  for i = 1, 2 do
    local outer <close> = guard('counted outer ' .. i)
    do
      local inner <close> = guard('counted inner ' .. i)
      break
    end
  end
  print('after counted')
end

local function iterated()
  for i in ipairs({1, 2}) do
    local outer <close> = guard('iterator outer ' .. i)
    if i == 1 then
      local inner <close> = guard('iterator inner ' .. i, true)
      break
    end
  end
  print('unreachable')
end

counted()
print(pcall(iterated))
