-- Native levels left inside close methods that a reset runs: coroutine.close,
-- a coroutine closing itself and a failed wrapper. Each line is the number of
-- metamethod calls that still fit, compared with the reference.
local function d() local n=0 local t=setmetatable({}, {__index=function(t,k) n=n+1 return t[k] end}) pcall(function() return t.x end) return n end
local function mk(f) return setmetatable({}, {__close=f}) end
local function susp() local co=coroutine.create(function() local a <close> = mk(function() print('  in', d()) end) local b <close> = mk(function() print('  in2', d()) end) coroutine.yield(1) end) coroutine.resume(co) return co end
print('top', d()) coroutine.close(susp())
print('pcall', pcall(function() print(d()) return coroutine.close(susp()) end))
print('pcall2', pcall(pcall, function() return coroutine.close(susp()) end))
print('incoro', coroutine.resume(coroutine.create(function() print(d()) return coroutine.close(susp()) end)))
print('self')
print(coroutine.resume(coroutine.create(function() local a <close> = mk(function() print('  in', d()) end) print(d()) coroutine.close() end)))
print('self-pcall')
print(coroutine.resume(coroutine.create(function() local a <close> = mk(function() print('  outer', d()) end) pcall(function() local b <close> = mk(function() print('  inner', d()) end) coroutine.close() end) end)))
print('wrap')
print(pcall(coroutine.wrap(function() local a <close> = mk(function() print('  in', d()) end) error('x',0) end)))
print('failed')
local co=coroutine.create(function() local a <close> = mk(function() print('  in', d()) end) error('y',0) end)
print(coroutine.resume(co)) print(coroutine.close(co))
print('nested')
local outer=coroutine.create(function() local a <close> = mk(function() print('  outer', d()) coroutine.close(susp()) end) coroutine.yield() end)
coroutine.resume(outer) print(coroutine.close(outer))
print('self-in-close')
print(coroutine.resume(coroutine.create(function() local a <close> = mk(function() print('  a', d()) end) local b <close> = mk(function() print('  b', d()) coroutine.close() end) end)))
do
local function susp() local co=coroutine.create(function() local a <close> = mk(function() print(' in', d()) end) coroutine.yield(1) end) coroutine.resume(co) return co end
-- self-close without an intervening recovery keeps the deeper level
print(coroutine.resume(coroutine.create(function() local a <close> = mk(function() print(' a', d()) end) pcall(pcall, pcall, function() coroutine.close() end) end)))
-- a closer of the reset closes the thread again, deeper each time
print(coroutine.resume(coroutine.create(function()
  local a <close> = mk(function() print(' a', d()) end)
  local b <close> = mk(function() pcall(pcall, function() coroutine.close() end) end)
  local c <close> = mk(function() pcall(function() coroutine.close() end) end)
  coroutine.close() end)))
local function nest(k, f) if k==0 then return f() end local ok,a,b = pcall(nest, k-1, f) if not ok then error(a, 0) end return a, b end
for k=190,200 do
  local co=susp()
  local ok,a,b=pcall(nest, k, function() return coroutine.close(co) end)
  print(k, ok, a, (tostring(b):gsub('\n.*','')))
  local s=coroutine.create(function() local a <close> = mk(function() print(' self', k) end) return nest(k, function() coroutine.close() end) end)
  print(k, coroutine.resume(s))
end
end
