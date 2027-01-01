-- Resumes from coroutine bodies run from heap frames: levels, messages and
-- the depth left must be Lua's.
local function short(e) return (tostring(e):gsub('^.-:%d+: ', '')) end
local function left()
  local n = 0
  local function go() n = n + 1 go() end
  pcall(go)
  return n > 0
end
local function depth()
  local n = 0
  local function go() n = n + 1 assert(pcall(go)) end
  pcall(go)
  return n
end

local function run(name, body)
  print(name, pcall(body))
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

run('wrap error', function()
  local n = 0
  local function h() n = n + 1 coroutine.wrap(h)() end
  local ok, e = pcall(h)
  return n, ok, #e, short(e)
end)

run('mixed', function()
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
  return n, ok, #e, short(e)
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
      print(debug.traceback(parent))
      print(debug.getinfo(parent, 0, 'n').name, debug.getinfo(parent, 1, 'l').currentline)
      print(debug.traceback())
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
    local seen = {}
    local co = coroutine.create(function()
      local inner = coroutine.create(function(a)
        local b = coroutine.yield(a + 1)
        return b * 2
      end)
      local function hook(event, line)
        local i = debug.getinfo(2, 'n')
        seen[#seen + 1] = event .. ':' .. tostring(line) .. ':' .. tostring(i and i.name)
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
    return ok, y, table.concat(seen, ' ')
  end)
end

run('hook replaces the thread', function()
  return coroutine.wrap(function()
    local a = coroutine.create(function() return 'a' end)
    local b = coroutine.create(function() return 'b' end)
    debug.sethook(function()
      if debug.getinfo(2, 'n').name == 'resume' then debug.setlocal(2, 1, b) end
    end, 'c')
    local r = {coroutine.resume(a)}
    debug.sethook()
    return r[1], r[2], coroutine.status(a), coroutine.status(b)
  end)()
end)
