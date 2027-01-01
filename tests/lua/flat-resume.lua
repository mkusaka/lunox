-- Resumes from coroutine bodies run from heap frames: levels, messages and
-- the depth left must be Lua's.
local function short(e) return (tostring(e):gsub('^.-:[%d?]+: ', '')) end
-- A loaded or dumped chunk has another name.
local function where(trace)
  return (trace:gsub('\t[^\n]-:(%d+): in function <[^\n]*:(%d+)>', '\t%1: in function <%2>'))
end
local function depth()
  local n = 0
  local function go() n = n + 1 assert(pcall(go)) end
  pcall(go)
  return n
end

local stripped = debug.getinfo(1, 'l').currentline <= 0

local function run(name, body)
  print(name, pcall(body, name))
end

run('resume', function()
  local n, msg, status, rest = 0
  local function f()
    n = n + 1
    local co = coroutine.create(f)
    local ok, e = coroutine.resume(co)
    if not ok and not msg then msg, status, rest = e, coroutine.status(co), depth() end
  end
  f()
  return n, msg, status, rest
end)

run('wrap', function()
  local n, msg = 0
  local function g()
    n = n + 1
    local ok, e = pcall(coroutine.wrap(g))
    if not ok and not msg then msg = short(e) end
  end
  g()
  return n, msg
end)

run('wrap error', function(name)
  local n = 0
  local function h() n = n + 1 coroutine.wrap(h)() end
  local ok, e = pcall(h)
  -- Each level adds its position, which a stripped chunk lacks.
  local positions = select(2, e:gsub(':%d+: ', ''))
  assert(stripped or positions == (name == 'mixed' and 98 or 196), positions)
  return n, ok, e:match('C stack overflow$')
end)

run('mixed', function(name)
  local n = 0
  local function m()
    n = n + 1
    if n % 2 == 0 then
      coroutine.wrap(m)()
    else
      local ok, e = coroutine.resume(coroutine.create(m))
      if not ok then error(e, 0) end
    end
  end
  local ok, e = pcall(m)
  -- Each level adds its position, which a stripped chunk lacks.
  local positions = select(2, e:gsub(':%d+: ', ''))
  assert(stripped or positions == (n % 2 == 1 and n - 1 or n) or positions > 0, positions)
  return n, ok, e:match('C stack overflow$')
end)

for _, k in ipairs{1, 50, 100, 150, 194, 195, 196, 197, 198} do
  run('under pcall ' .. k, function()
    local n, msg = 0
    local function p()
      n = n + 1
      local ok, e = coroutine.resume(coroutine.create(p))
      if not ok and not msg then msg = short(e) end
    end
    local function nest(j)
      if j == 0 then return p() end
      local r = {pcall(nest, j - 1)}
      if not r[1] then error(r[2], 0) end
    end
    nest(k)
    return n, msg
  end)
end

run('yields between levels', function()
  local n = 0
  local function f(k)
    if k == 0 then
      local x = coroutine.yield('bottom')
      return x + 1
    end
    local co = coroutine.wrap(f)
    local v = co(k - 1)
    n = n + 1
    local w = coroutine.yield(v)
    return co(w) + 1
  end
  local co = coroutine.wrap(f)
  local v = co(150)
  return n, v, co(10)
end)

run('error through levels', function()
  local function f(k)
    if k == 0 then error({code = 7}) end
    local co = coroutine.create(f)
    local ok, e = coroutine.resume(co, k - 1)
    assert(not ok and coroutine.status(co) == 'dead')
    error(e)
  end
  local ok, e = coroutine.resume(coroutine.create(f), 180)
  return ok, e.code
end)

run('close variables', function()
  local closed = {}
  local function f(k)
    local v <close> = setmetatable({}, {__close = function() closed[#closed + 1] = k end})
    if k == 0 then return coroutine.running() ~= nil end
    return coroutine.wrap(f)(k - 1)
  end
  local ok = coroutine.wrap(f)(180)
  return ok, #closed, closed[1], closed[#closed]
end)

run('collection', function()
  local function f(k, keep)
    local t = {k}
    collectgarbage()
    if k == 0 then return keep[1] end
    local co = coroutine.create(f)
    local ok, v = coroutine.resume(co, k - 1, keep)
    assert(ok and t[1] == k)
    return v
  end
  return select(2, assert(coroutine.resume(coroutine.create(f), 100, {'kept'})))
end)

run('status and traceback', function()
  local outer
  outer = coroutine.wrap(function()
    local parent = coroutine.running()
    local inner = coroutine.wrap(function()
      print(coroutine.status(parent), coroutine.isyieldable(parent), coroutine.isyieldable())
      print(coroutine.resume(parent))
      print(pcall(coroutine.close, parent))
      local tb, own = where(debug.traceback(parent)), where(debug.traceback())
      if not stripped then
        local line = tb:match("^stack traceback:\n\t%[C%]: in local 'inner'\n\t(%d+): in function <%d+>$")
        assert(line, tb)
        assert(own:find("^stack traceback:\n\t%d+: in function <"), own)
        assert(debug.getinfo(parent, 0, 'n').name == 'inner')
        assert(debug.getinfo(parent, 1, 'l').currentline == tonumber(line))
      end
      return 1
    end)
    local r = inner()
    return r
  end)
  return outer()
end)

run('self close', function()
  local function f()
    local co = coroutine.create(function() coroutine.close() end)
    return coroutine.resume(co)
  end
  return coroutine.wrap(f)()
end)

for _, mask in ipairs{'call', 'return', 'line', 'count'} do
  run('hooks ' .. mask, function()
    local seen, names = {}, {}
    local co = coroutine.create(function()
      local inner = coroutine.create(function(a)
        local b = coroutine.yield(a + 1)
        return b * 2
      end)
      local function hook(event, line)
        local i = debug.getinfo(2, 'n')
        -- A stripped chunk has no lines and no names.
        seen[#seen + 1] = event
        if not stripped then names[#names + 1] = tostring(line) .. ':' .. tostring(i and i.name) end
      end
      debug.sethook(hook, mask == 'count' and '' or mask:sub(1, 1), mask == 'count' and 3 or 0)
      local _, x = coroutine.resume(inner, 1)
      local _, y = coroutine.resume(inner, x)
      local w = coroutine.wrap(function(z) return z end)
      w(y)
      debug.sethook()
      return y
    end)
    local ok, y = coroutine.resume(co)
    local all = table.concat(names, ' ')
    if not stripped and (mask == 'call' or mask == 'return') then
      assert(all:find('nil:resume nil:resume nil:wrap nil:w', 1, true), all)
    end
    -- Counts follow the instructions, which depend on the compiler.
    if mask == 'count' then return ok, y, #seen > 0 end
    if mask == 'line' then return ok, y, stripped or #seen > 0 end
    return ok, y, table.concat(seen, ' ')
  end)
end

run('hook replaces the thread', function()
  return coroutine.wrap(function()
    local a = coroutine.create(function() return 'a' end)
    local b = coroutine.create(function() return 'b' end)
    debug.sethook(function()
      if debug.getinfo(2, 'f').func == coroutine.resume then debug.setlocal(2, 1, b) end
    end, 'c')
    local r = {coroutine.resume(a)}
    debug.sethook()
    return r[1], r[2], coroutine.status(a), coroutine.status(b)
  end)()
end)

-- An iterator call has a name, which the resumed thread can read.
run('generators', function()
  local function walk(k)
    return coroutine.wrap(function()
      local parent = coroutine.running()
      if k > 0 then
        for v in walk(k - 1) do coroutine.yield(v + 1) end
      else
        coroutine.wrap(function()
          local i = debug.getinfo(parent, 0, 'n')
          assert(stripped or i.name == nil or type(i.name) == 'string')
        end)()
        coroutine.yield(0)
      end
    end)
  end
  local results = {}
  for k = 94, 102 do
    local ok, v = pcall(function()
      for v in walk(k) do return v end
    end)
    results[#results + 1] = ok and tostring(v) or v:match('C stack overflow$') or short(v)
  end
  return table.concat(results, ' ')
end)

run('iterator name', function()
  return coroutine.wrap(function()
    local names = {}
    debug.sethook(function()
      local i = debug.getinfo(2, 'nS')
      if i.what == 'C' then names[#names + 1] = tostring(i.name) end
    end, 'c')
    for v in coroutine.wrap(function() coroutine.yield(1) end) do break end
    debug.sethook()
    local all = table.concat(names, ' ')
    assert(stripped or all == 'wrap for iterator sethook', all)
    return #names
  end)()
end)

local function depth()
  local n = 0
  local function go() n = n + 1 assert(pcall(go)) end
  pcall(go)
  return n
end

-- Nest until Lua refuses. Each scenario reports how far it got, why it
-- stopped, and the native levels left before and after.
local function limit(name, step, wrap)
  run('limit ' .. name, function()
    local before, n, why, left = depth(), 0
    local function f()
      n = n + 1
      local ok, e = step(f, wrap)
      if not ok and not why then why, left = short(e):match('C stack overflow$') or short(e), depth() end
    end
    coroutine.wrap(f)()
    return n, why, left, before, depth()
  end)
end
local function resume(f) return coroutine.resume(coroutine.create(f)) end
local function wrapped(f) return pcall(coroutine.wrap(f)) end
local function mixed(f)
  mixing = not mixing
  if mixing then return wrapped(f) end
  return resume(f)
end

for _, kind in ipairs{{'resume', resume}, {'wrap', wrapped}, {'mixed', mixed}} do
  local name, call = kind[1], kind[2]
  limit(name, call)
  limit(name .. ' with yields', function(f)
    local function body() coroutine.yield() f() return 'done' end
    local co = coroutine.wrap(body)
    co()
    return pcall(co)
  end)
  limit(name .. ' with closers', function(f)
    return call(function()
      local v <close> = setmetatable({}, {__close = function() closes = (closes or 0) + 1 end})
      f()
    end)
  end)
  limit(name .. ' with collection', function(f)
    return call(function() local keep = {name} collectgarbage('step') f() assert(keep[1] == name) end)
  end)
end

run('closers that ran', function() return closes end)

run('error and closers at every level', function()
  local before, seen, n = depth(), 0, 0
  local function f()
    n = n + 1
    local v <close> = setmetatable({}, {__close = function() seen = seen + 1 end})
    coroutine.wrap(f)()
  end
  local ok, e = pcall(coroutine.wrap(f))
  return n, seen, short(e):match('C stack overflow$'), before, depth()
end)

for _, mask in ipairs{'call', 'count'} do
  limit('resume with ' .. mask .. ' hooks', function(f)
    return resume(function()
      local fired = 0
      debug.sethook(function() fired = fired + 1 end, mask == 'call' and 'c' or '', mask == 'count' and 1 or 0)
      f()
      assert(fired > 0)
    end)
  end)
end

run('from a replacement function', function()
  return coroutine.wrap(function()
    local before, n, why = depth(), 0
    local function f()
      n = n + 1
      string.gsub('x', 'x', function()
        local ok, e = coroutine.resume(coroutine.create(f))
        if not ok and not why then why = short(e):match('C stack overflow$') or short(e) end
      end)
    end
    f()
    return n < 100, why ~= nil, before, depth()
  end)()
end)

run('failed wrapper closes inside the call', function()
  return coroutine.wrap(function()
    local parent, seen = coroutine.running()
    local w = coroutine.wrap(function()
      local v <close> = setmetatable({}, {__close = function()
        seen = table.concat({tostring(coroutine.isyieldable(parent)), coroutine.status(parent), depth()}, ' ')
      end})
      error('x')
    end)
    local ok = pcall(w)
    return ok, seen, depth()
  end)()
end)
