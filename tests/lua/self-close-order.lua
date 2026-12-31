-- A coroutine that closes itself starts its reset over. The remaining
-- close methods get no error, can use pcall, and can close again.
local log = {}
local function note(...)
  local t = table.pack(...)
  for i = 1, t.n do t[i] = tostring(t[i]) end
  log[#log + 1] = table.concat(t, ' ')
end
local function selfclose() return coroutine.close(coroutine.running()) end
local function obj(name, f)
  return setmetatable({}, {__close = function(_, ...)
    note('close', name, select('#', ...), ...)
    note(pcall(error, 'inner', 0))
    if f then return f(...) end
  end})
end
local function fail(e) return function() error(e, 0) end end
local function try(name, body)
  note('case', name)
  local co = coroutine.create(body)
  note(coroutine.resume(co))
  note(coroutine.status(co))
  note(coroutine.close(co))
  note(coroutine.close(co))
end

local function suspended(last, first, failure)
  return function()
    local a <close> = obj('a')
    local b <close> = obj('b', first)
    local c <close> = obj('c', selfclose)
    local d <close> = obj('d', last)
    if failure then error(failure, 0) end
    coroutine.yield()
  end
end
for _, failure in ipairs{false, 'E'} do
  try('plain', suspended(nil, nil, failure))
  try('error before', suspended(fail'D', nil, failure))
  try('error after', suspended(nil, fail'B', failure))
  try('twice', suspended(nil, selfclose, failure))
  try('error between', suspended(fail'D', fail'B', failure))
end
try('nested frames', function()
  local a <close> = obj('a')
  local b <close> = obj('b', function()
    local x <close> = obj('x')
    local y <close> = obj('y', fail'Y')
    pcall(function()
      local z <close> = obj('z')
      selfclose()
    end)
    note('unreachable')
  end)
  coroutine.yield()
end)
try('running', function()
  local a <close> = obj('a', selfclose)
  pcall(function()
    local b <close> = obj('b', fail'B')
    selfclose()
  end)
end)
try('error closer under pcall', function()
  local a <close> = obj('a')
  pcall(function()
    local y <close> = obj('y')
    local z <close> = obj('z', selfclose)
    error('Z', 0)
  end)
  note('unreachable')
end)
try('library callback', function()
  local a <close> = obj('a')
  table.sort({3, 2, 1}, function()
    local s <close> = obj('s', fail'S')
    local t <close> = obj('t')
    selfclose()
  end)
end)
try('iterator', function()
  for _ in next, {1}, nil, obj('i', fail'I') do
    local s <close> = obj('s')
    selfclose()
  end
end)
local w = coroutine.wrap(function()
  local a <close> = obj('a')
  local b <close> = obj('b', selfclose)
  error('W', 0)
end)
note(pcall(w))
print(table.concat(log, '\n'))
