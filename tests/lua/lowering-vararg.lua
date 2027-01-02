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
local function sparse()
  return 9, nil, nil, 'c', nil
end
show(hidden(sparse()))

local function packed(...args)
  args[1], args.n = 'changed', 4
  setmetatable(args, { __index = function() error('vararg expansion must read raw') end })
  return (...), ...
end
show(packed('a', nil, 'c'))

local function packed_open(_, ...args)
  args[3] = 'replaced'
  return args.n, ...
end
show(packed_open(sparse()))

local public = {}
local function key(t)
  t.touched = 19
  return 1
end
local function indexed_reply(k, t, ...args)
  return args[k(t)]
end
show(indexed_reply(key, public, 7))
print(public.touched)
