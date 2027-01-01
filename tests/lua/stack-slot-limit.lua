-- Test slot accounting independently of when Lua shrinks an emergency stack.
collectgarbage('stop')

local function make(width, vararg, meta)
  local names = {}
  for i = 1, width do names[i] = 'v' .. i end
  local params = meta and 'self, n' or vararg and 'n, ...' or 'n'
  local recurse = vararg and 'n - 1, ...' or 'n - 1'
  return assert(load(('local function f(%s) local %s; if n > 0 then %s(%s) end end; return f')
    :format(params, table.concat(names, ','), meta and 'self' or 'f', recurse), '=stack-slots'))()
end

local function boundary(label, invoke, low, high)
  assert(invoke(low))
  local ok, err = invoke(high)
  assert(not ok)
  while high - low > 1 do
    local middle = (low + high) // 2
    local passed, message = invoke(middle)
    if passed then low = middle else high, err = middle, message end
  end
  print(label, low, false, err)
end

local f = make(39, false)
local g = make(56, true)
local function checked(n) return pcall(f, n) end
local function resumed(n) return coroutine.resume(coroutine.create(g), n) end
boundary('fixed pcall', checked, 24387, 24389)
boundary('vararg coroutine', resumed, 16391, 16393)
local function handler(message)
  local function descend(n) if n > 0 then descend(n - 1) end end
  descend(12)
  return message
end
boundary('fixed xpcall', function(n) return xpcall(f, handler, n) end, 24387, 24389)
boundary('hooked varargs', function(n)
  local co = coroutine.create(g)
  debug.sethook(co, function() end, '', 4096)
  return coroutine.resume(co, n, nil, 9, nil)
end, 15622, 15624)
local proxy = setmetatable({}, {__call = make(70, false, true)})
boundary('Lua __call', function(n) return pcall(proxy, n) end, 13696, 13698)

local expand = assert(load([[
  (function(...) print(select('#', ...)) end)(table.unpack({}, 1, 520000))
]], '=expanded'))
print(pcall(expand))

local emergency = assert(load('return function(...a) a.n=1000001; return ... end', '=stack'))()
print(xpcall(emergency, emergency))
collectgarbage('restart')
