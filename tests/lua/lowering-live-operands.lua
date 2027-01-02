local n = 1
local function f(value)
  n = 5
  return value or 3
end

print('left', n + f())
n = 1; print('right', f() + n)
n = 1; print('paren', (n) + f())
n = 1; print('order', n < f())
n = 1; print('equality', n == f(5))
n = 1; print('greater', n > f())
n = 1; print('bitwise', n & f())
n = 1; print('folded selection', (false or n) + f())
n = 1; print('integer zero fold', ((0 + 0) and n) + f())
n = 1; print('float zero not folded', ((0.0 + 0.0) and n) + f())

local t = { [1] = 'first', [5] = 'fifth' }
n = 1; t[n], n = f(), 2
print('protected key', t[1], t[5], n)
t[1] = 'first'
n = 1; t[n], t.extra = f(), 2
print('live key', t[1], t[5], t.extra, n)
local sink = setmetatable({}, { __newindex = function() n = 5 end })
n = 1; t[n], sink.key = 'after setter', true
print('key after later store', t[1], t[5], n)
n = 1; t[n], sink.key, n = 'before setter', true, 2
print('key protected from later stores', t[1], t[5], n)
n = 1; t[n] = f()
print('key in one field store', t[1], t[5], n)
n = 1; local record = { [n] = f() }
print('record key after value', record[1], record[5], n)

local nested = { { [1] = 'inner first', [5] = 'inner fifth' } }
n = 1; print('nested key', nested[n][f(5)])
local function getnested()
  n = 5
  return nested
end
n = 1; print('late nested key', getnested()[1][n])
local old, new = { [1] = 'old' }, { [1] = 'new' }
local receiver = old
local function key()
  receiver = new
  return 1
end
print('receiver', receiver[key()])
receiver = old
print('nested receiver', ({receiver})[1][key()])
local function upvalue_index()
  return receiver[key()]
end
receiver = old
print('upvalue receiver', upvalue_index())
local function parenthesized_upvalue_index()
  return (receiver)[key()]
end
receiver = old
print('parenthesized upvalue receiver', parenthesized_upvalue_index())

local function retargeted_key()
  local seen = 0
  local proxy = setmetatable({}, { __index = function()
    seen = 1
    receiver = new
    return 1
  end })
  local value = receiver[proxy.key]
  assert(value == 'new' and seen == 1)
end
receiver = old
retargeted_key()

local function g(...)
  print('arguments', ...)
end
n = 1; print('concat', n .. f())
n = 1; g(n, f())
n = 1; local list = {n, f()}; print('list', list[1], list[2])
local function returns()
  local r = 1
  local function change() r = 5; return 3 end
  return r, change()
end
print('returns', returns())
local function upvalue() return n + f() end
n = 1; print('upvalue', upvalue())
local constant <const> = 1
n = 1; print('const', constant + f())
