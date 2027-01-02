local function guard(tag, fail)
  return setmetatable({}, { __close = function(_, why)
    print('close', tag, why)
    if fail then error(tag, 0) end
  end })
end

local function iterate(mode)
  local function next_value(_, control)
    print('next', control)
    if control < 2 then return control + 1 end
  end
  for i in next_value, nil, mode == 'empty' and 2 or 0, guard('iterator', mode == 'fail') do
    local each <close> = guard('body ' .. i)
    if mode == 'break' then break end
  end
  print('after', mode)
end

iterate('normal')
iterate('empty')
iterate('break')
print(pcall(iterate, 'fail'))

local reject = assert(load([[
  local outer <close> = setmetatable({}, { __close = function(_, why) print('bad admission', why ~= nil) end })
  for _ in error, nil, nil, {} do error('unreachable body') end
]], '=iterator-admission'))
print(pcall(reject))
