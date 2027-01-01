local function make(width, vararg)
  local names = {}
  for i = 1, width do names[i] = 'v' .. i end
  local params = vararg and 'n, ...' or 'n'
  local recurse = vararg and 'n - 1, ...' or 'n - 1'
  return assert(load(('local function f(%s) local %s; if n > 0 then f(%s) end end; return f')
    :format(params, table.concat(names, ','), recurse), '=stack-slots'))()
end

local function boundary(label, invoke, low, high)
  assert(invoke(low))
  assert(not invoke(high))
  while high - low > 1 do
    local middle = (low + high) // 2
    if invoke(middle) then low = middle else high = middle end
  end
  local ok, err = invoke(high)
  print(label, low, ok, err)
end

local f = make(39, false)
local g = make(56, true)
local function checked(n) return pcall(f, n) end
local function resumed(n) return coroutine.resume(coroutine.create(g), n) end
boundary('fixed pcall', checked, 24385, 24392)
boundary('vararg coroutine', resumed, 16389, 16396)
local function handler(message)
  local function descend(n) if n > 0 then descend(n - 1) end end
  descend(12)
  return message
end
boundary('fixed xpcall', function(n) return xpcall(f, handler, n) end, 24385, 24392)
local co = coroutine.create(g)
debug.sethook(co, function() end, '', 4096)
print('hooked recursion', coroutine.resume(co, 15000))

local expand = assert(load([[
  (function(...) print(select('#', ...)) end)(table.unpack({}, 1, 520000))
]], '=expanded'))
print(pcall(expand))

-- In Lua, collection can shrink the emergency stack before the handler.
-- Stop it here to compare just the retained reserve, not collector timing.
collectgarbage('stop')
local emergency = assert(load('return function(...a) a.n=1000001; return ... end', '=stack'))()
print(xpcall(emergency, emergency))
collectgarbage('restart')
