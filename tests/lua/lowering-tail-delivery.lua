local function reply(...)
  return ...
end

local function redirect(...)
  return reply(...)
end

local function caller()
  local a, b, c, d = redirect('first', nil, 'last')
  print(a, b, c, d)
  local all = table.pack(redirect('first', nil, 'last'))
  print(all.n, table.unpack(all, 1, all.n))
end
caller()

local obj = { name = 'receiver' }
function obj:apply(...)
  return self.name, ...
end
local function method(...)
  return obj:apply(...)
end
print(method(nil, 42))
