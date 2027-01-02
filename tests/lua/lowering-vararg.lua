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

-- The same reached block in hidden and forced-packed prototypes. The
-- second key call reads the first call's public mutation.
local body = 'local a = args[k(t)]; return a, args[k(t)], args.missing, args.n'
local function check_repeated_reads(prefix)
  local f = assert(load('return function(k, t, ...args) ' .. prefix .. body .. ' end'))()
  local t = {count = 0}
  local a, b, missing, n = f(function(h)
    h.count = h.count + 1
    return h.count
  end, t, 7, 11)
  assert(a == 7 and b == 11 and missing == nil and n == 2 and t.count == 2)
end
check_repeated_reads('')
check_repeated_reads('if false then return args end; ')

-- The hidden table must not affect which public accesses dispatch.
local dispatch_body = 'local i = t.key; t[i] = args[i]; return t[i], args[0]'
for _, prefix in ipairs{'', 'if false then return args end; '} do
  local f = assert(load('return function(t, ...args) ' .. prefix .. dispatch_body .. ' end'))()
  local t = setmetatable({}, {
    __index = function(_, key) assert(key == 'key'); return 2 end,
    __newindex = function(h, key, value) rawset(h, key, value + 1) end,
  })
  local value, miss = f(t, 7, 11)
  assert(value == 12 and miss == nil and t[2] == 12)
  local nested = assert(load('return function(...args) ' .. prefix .. 'return args[args[1]] end'))()
  assert(nested(2, 7) == 7)
  local singleton = assert(load('return function(...args) ' .. prefix .. 'return {1} end'))()
  local one = singleton()
  assert(one[1] == 1 and #one == 1)
  local arithmetic = assert(load('return function(...args) ' .. prefix ..
    'return (args[1] + args[2]) * args[3] + 1 end'))()
  assert(arithmetic('2', 3, 4) == 21)
  local allocate_and_call = assert(load('return function(k, ...args) ' .. prefix ..
    'local n = args[1]; return k(function() return n end, n) end'))()
  local called, keyed = allocate_and_call(function(new, n)
    local seen = {[new] = n}
    return new(), seen[new]
  end, 7)
  assert(called == 7 and keyed == 7)
  local scope = assert(load('return function(t, ...args) ' .. prefix ..
    'do local guard <close> = t end; return args[1] end'))()
  local closer = setmetatable({closed = 0}, {__close = function(h)
    h.closed = h.closed + 1
    if h.fail then error('vararg close', 0) end
  end})
  assert(scope(closer, 7) == 7 and closer.closed == 1)
  closer.fail = true
  local ok, err = pcall(scope, closer, 7)
  assert(not ok and err == 'vararg close' and closer.closed == 2)
  local rejected = assert(load('return function(t, ...args) ' .. prefix ..
    'local guard <close> = t; local invalid <close> = args[1] end'))()
  closer.fail = false
  local admitted, admission_error = pcall(rejected, closer, 42)
  assert(not admitted and admission_error:find('non%-closable value') and closer.closed == 3)
end

-- The first body instruction allocates, and callers can allocate again
-- without aliasing that table or either child's returned closure.
local function hidden_entry(...args)
  return {}, function() return 7 end, args.n
end
local function packed_entry(...args)
  if false then return args end
  return {}, function() return 7 end, args.n
end
local hidden_table, hidden_child, hidden_n = hidden_entry(7, nil)
local caller_table = {}
local packed_table, packed_child, packed_n = packed_entry(7, nil)
assert(hidden_table ~= packed_table and hidden_table ~= caller_table and packed_table ~= caller_table)
assert(hidden_child ~= packed_child and hidden_child() == 7 and packed_child() == 7)
assert(hidden_n == 2 and packed_n == 2)

-- Allocating a fresh packed table must not inherit a recycled metatable.
local function discard_with_handler()
  return setmetatable({}, {__index = function() return 'old handler' end})
end
discard_with_handler()
collectgarbage('collect')
local function inspect_pack(...args)
  assert(getmetatable(args) == nil)
  local a, b = args[0], args[true]
  setmetatable(args, {__index = function() return 'new handler' end})
  return a, b, args.n, args[0]
end
local a, b, pack_n, miss = inspect_pack(7, nil)
assert(a == nil and b == nil and pack_n == 2 and miss == 'new handler')

local function named_environment(..._ENV)
  local count = n
  local _ENV = { n = 41 }
  return count, n
end
local incoming, shadowed = named_environment(2, 7)
assert(incoming == 2 and shadowed == 41)
