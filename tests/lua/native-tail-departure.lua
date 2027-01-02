-- Change only validated instruction words; the source compiler still
-- emits an ordinary native tail trailer for each unpatched template.
local function word(op, a, b)
  return string.pack('<I4', op | a << 7 | b << 16)
end
local function patch(fn, old, new)
  local chunk = string.dump(fn, true)
  local at = assert(chunk:find(old, 1, true), 'unexpected tail call words')
  return assert(load(chunk:sub(1, at - 1) .. new .. chunk:sub(at + #old), '@edited-tail', 'b'))
end
local function same(got, expected)
  assert(got.n == expected.n, ('expected %d results, got %d'):format(expected.n, got.n))
  for i = 1, expected.n do assert(got[i] == expected[i], 'unexpected result at ' .. i) end
end
local pack = table.pack

local function original(f, x) return f(x) end
local call, ret = word(69, 2, 2), word(70, 2, 0)
local tail = patch(original, call .. ret, call .. word(70, 1, 0))
-- The C ABI fixture supplies a real lua_yieldk callback here.
local native = ...
if type(native) == 'function' then
  local co = coroutine.create(tail)
  same(pack(coroutine.resume(co, native, 5)), pack(true, 5))
  same(pack(coroutine.resume(co, 7, nil, 9)), pack(true, 5, 7, nil, 9))
  assert(coroutine.status(co) == 'dead')
  return
end
local marker, seen = {}, 0
local function handler(e)
  assert(e == marker)
  seen = seen + 1
  return 'handled'
end
same(pack(xpcall(tail, handler, math.abs, -42)), pack(true, 42))
same(pack(xpcall(tail, handler, error, marker)), pack(false, 'handled'))
same(pack(pcall(tail, tostring, 7)), pack(true, '7'))
assert(seen == 1)
for _, protected in ipairs{false, true} do
  local entry = protected and function() return pcall(tail, coroutine.yield, 5) end or tail
  local co = coroutine.create(entry)
  same(pack(coroutine.resume(co, coroutine.yield, 5)), pack(true, 5))
  same(pack(coroutine.resume(co, 7, nil, 9)),
       protected and pack(true, true, 5, 7, nil, 9) or pack(true, 5, 7, nil, 9))
  assert(coroutine.status(co) == 'dead')
end

local function native(f, a, b, c, d) local prefix = 5; return f(a, b, c, d) end
call, ret = word(69, 6, 5), word(70, 6, 0)
local many = patch(native, call .. ret, call .. word(70, 5, 0))
local function twice()
  coroutine.yield('first')
  coroutine.yield('second')
  return 7, nil, 9
end
local co = coroutine.create(many)
same(pack(coroutine.resume(co, pcall, twice)), pack(true, 'first'))
same(pack(coroutine.resume(co)), pack(true, 'second'))
same(pack(coroutine.resume(co)), pack(true, 5, true, 7, nil, 9))
co = coroutine.create(many)
same(pack(coroutine.resume(co, xpcall, function()
  coroutine.yield('first'); error(marker, 0)
end, handler)), pack(true, 'first'))
same(pack(coroutine.resume(co)), pack(true, 5, false, 'handled'))
assert(seen == 2)

-- A protected error in a yieldable thread also abandons the native call,
-- even without a yield. A synchronous protected call still skips the trailer.
local function fails() error(marker, 0) end
same(pack(many(pcall, fails)), pack(false, marker))
same(pack(many(xpcall, fails, handler)), pack(false, 'handled'))
for _, protect in ipairs{pcall, xpcall} do
  co = coroutine.create(many)
  same(pack(coroutine.resume(co, protect, fails, handler)),
       pack(true, 5, false, protect == pcall and marker or 'handled'))
end
co = coroutine.create(many)
same(pack(coroutine.resume(co, pcall, function()
  local ok, err = pcall(fails)
  assert(not ok and err == marker)
  return 7, nil, 9
end)), pack(true, 5, true, 7, nil, 9))
co = coroutine.create(function()
  return many(string.gsub, 'a', '.', function()
    same(pack(many(pcall, fails)), pack(false, marker))
    return 'ok'
  end)
end)
same(pack(coroutine.resume(co)), pack(true, 'ok', 1))

-- One throw leaves three native continuations, separated by Lua receivers.
local function tagged(f, a, b, tag) return f(a, b, tag) end
call, ret = word(69, 4, 4), word(70, 4, 0)
local tagged_tail = patch(tagged, call .. ret, call .. word(70, 3, 0))
local function middle()
  local r = pack(tagged_tail(xpcall, fails, handler, 'inner'))
  return 'middle', table.unpack(r, 1, r.n)
end
local function outside()
  local r = pack(tagged_tail(pcall, middle, nil, 'middle-prefix'))
  return 'outside', table.unpack(r, 1, r.n)
end
local function lua_receiver(...)
  local r = pack(tagged_tail(...))
  return 'lua', table.unpack(r, 1, r.n)
end
local function protected_receiver(...) return pcall(tagged_tail, ...) end
for _, entry in ipairs{tagged_tail, protected_receiver, lua_receiver} do
  co = coroutine.create(entry)
  local reply = pack(coroutine.resume(co, pcall, outside, nil, 'outer'))
  local prefix = entry == protected_receiver and true or (entry == lua_receiver and 'lua' or nil)
  local first = prefix and 3 or 2
  assert(reply[1] and coroutine.status(co) == 'dead')
  if prefix then assert(reply[2] == prefix) end
  same(pack(table.unpack(reply, first, reply.n)),
       pack('outer', true, 'outside', 'middle-prefix', true, 'middle', 'inner', false, 'handled'))
end

-- __call forwards through two nonfunctions before entering the native.
local inner = setmetatable({}, {__call = coroutine.yield})
local outer = setmetatable({}, {__call = inner})
co = coroutine.create(tail)
same(pack(coroutine.resume(co, outer, 5)), pack(true, inner, outer, 5))
same(pack(coroutine.resume(co, 7, nil, 9)), pack(true, 5, 7, nil, 9))

-- A child thread yields to wrap, but wrap returns synchronously to this frame.
local wrap = coroutine.wrap(twice)
same(pack(many(wrap)), pack('first'))
same(pack(many(wrap)), pack('second'))
same(pack(many(wrap)), pack(7, nil, 9))

-- These natives call back, but their callbacks may not yield past the C boundary.
same(pack(many(string.gsub, 'ab', '.', function(x) return x:upper() end)), pack('AB', 2))
local list = {3, 1, 2}
same(pack(many(table.sort, list, function(x, y) return x < y end)), pack())
assert(table.concat(list) == '123')
for _, args in ipairs{
  pack(string.gsub, 'ab', '.', coroutine.yield),
  pack(table.sort, {3, 1, 2}, coroutine.yield),
} do
  co = coroutine.create(many)
  local ok, err = coroutine.resume(co, table.unpack(args, 1, args.n))
  assert(not ok and err:find('attempt to yield', 1, true) and coroutine.status(co) == 'dead')
  local trace = debug.traceback(co)
  assert(trace:find('?: in function <?:', 1, true), trace)
end

-- The instruction after a native tail is not necessarily RETURN.
local function calls(consume, f, x) local result = consume(f(x)); return result end
local function lists(f, x) return {5, f(x)} end
local callnext = patch(calls, word(68, 4, 2), word(69, 4, 2))
local listnext = patch(lists, word(68, 4, 2), word(69, 4, 2))
local function consume(...) same(pack(...), pack(7, nil, 9)); return 'consumed' end
same(pack(callnext(consume, math.abs, -42)), pack(42))
same(pack(listnext(math.abs, -42)), pack(42))
co = coroutine.create(callnext)
same(pack(coroutine.resume(co, consume, coroutine.yield, 5)), pack(true, 5))
same(pack(coroutine.resume(co, 7, nil, 9)), pack(true, 'consumed'))
co = coroutine.create(listnext)
same(pack(coroutine.resume(co, coroutine.yield, 5)), pack(true, 5))
local ok, values = coroutine.resume(co, 7, nil, 9)
assert(ok and values[1] == 5 and values[2] == 7 and values[3] == nil and values[4] == 9)

-- A synchronous native completion gets the caller's return hook without
-- counting its trailer. After a yield the trailer is an actual instruction.
for _, suspend in ipairs{false, true} do
  local target = suspend and coroutine.yield or math.abs
  local co = coroutine.create(tail)
  local events = {}
  debug.sethook(co, function(event)
    local info = debug.getinfo(2, 'ft')
    if info.func == tail or info.func == target then
      assert(not info.istailcall)
      events[#events + 1] = (info.func == tail and 'lua:' or 'native:') .. event
    end
  end, 'cr', 1)
  if suspend then
    same(pack(coroutine.resume(co, target, 5)), pack(true, 5))
    same(pack(coroutine.resume(co, 7, nil, 9)), pack(true, 5, 7, nil, 9))
  else
    same(pack(coroutine.resume(co, target, -42)), pack(true, 42))
  end
  print(table.concat(events, ','))
end

-- No additional native charge is left after a suspended protected tail.
local function nesting(n)
  if n == 0 then return coroutine.yield('depth') end
  local prefix, ok, value = many(pcall, nesting, n - 1)
  assert(prefix == 5 and ok)
  return value
end
co = coroutine.create(function() return nesting(32) end)
same(pack(coroutine.resume(co)), pack(true, 'depth'))
same(pack(coroutine.resume(co, 17)), pack(true, 17))
print('native tail departure and resumption')
