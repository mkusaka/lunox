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

local function initial_nil(raises)
  local seen, failure = {}, {}
  local resource = {}
  setmetatable(resource, { __close = function(value, err)
    assert(value == resource and err == nil)
    seen[#seen + 1] = 'close'
    if raises then error(failure) end
    return 'discarded'
  end })
  local function next_value(state, control)
    assert(state == 'state' and control == 'control')
    seen[#seen + 1] = 'iter'
    return nil, true
  end
  local function inputs()
    return next_value, 'state', 'control', resource
  end
  local ok, err = pcall(function()
    local outer <close> = setmetatable({}, { __close = function(_, err)
      assert(err == (raises and failure or nil))
      seen[#seen + 1] = 'outer'
    end })
    for x, y in inputs() do error('body ran') end
    seen[#seen + 1] = 'after'
  end)
  assert(ok == (not raises) and err == (raises and failure or nil))
  local order = table.concat(seen, ',')
  assert(order == (raises and 'iter,close,outer' or 'iter,close,after,outer'))
  print('initial-nil', order)
end

initial_nil(false)
initial_nil(true)
