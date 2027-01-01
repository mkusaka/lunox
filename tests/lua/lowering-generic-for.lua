local function iterator(state, control)
  print('iter', state, control)
  if control == nil then return false, nil, 7 end
  if control == false then return 1 end
end

local function run(mode, closing)
  for x, y, z in iterator, mode, nil, closing do
    print('body', x, y, z)
    if mode == 'break' then break end
    if mode == 'return' or mode == 'return-close' then return x, y, z end
  end
  return 'after'
end

print(run('normal', false))
print(run('break'))
print(run('return'))
local closing = setmetatable({}, { __close = function() print('close') end })
print(run('return-close', closing))
