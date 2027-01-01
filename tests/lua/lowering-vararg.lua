local function forward(...)
  return select('#', ...), ...
end

local function hidden(x, ...args)
  local function key()
    print('key', x)
    return 3
  end
  return (...), args.n, args[key()], args[8], args.missing, args[1.0], args[true]
end

local function show(...)
  print(select('#', ...), ...)
end

show(forward())
show(forward('a', nil, 'c'))
show(hidden(7, 'a', nil, 'c'))
show(hidden(8))

local function packed(...args)
  args[1], args.n = 'changed', 4
  setmetatable(args, { __index = function() error('vararg expansion must read raw') end })
  return (...), ...
end
show(packed('a', nil, 'c'))
