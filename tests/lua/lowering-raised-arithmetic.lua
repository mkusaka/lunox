local object_error = {}
local function check(mode)
  local n, seen, later = 0, nil, 0
  local function mark(value)
    n = n + 1
    return value
  end
  local function rest()
    later = later + 1
  end
  local function body()
    local guard <close> = setmetatable({}, {__close = function(_, err)
      assert(err ~= nil)
      seen = n
    end})
    if mode == "mod-register" then return mark(5) % mark(0), rest() end
    if mode == "mod-constant" then return mark(5) % 0, rest() end
    if mode == "nil-add" then return mark(nil) + mark(1), rest() end
    if mode == "unary-call" then return -mark(nil), rest() end
    if mode == "unary-local" then
      local v = mark(nil)
      v = -v
      return rest()
    end
    if mode == "binary-local" then
      local v, divisor = mark(5), mark(0)
      v = v % divisor
      return rest()
    end
    local value
    value = setmetatable({}, {__sub = function(a, b)
      assert(a == 3 and b == value)
      n = n + 1
      error(object_error, 0)
    end})
    return 3 - mark(value), rest()
  end
  local ok, err = pcall(body)
  assert(not ok and later == 0)
  local expected = ({["mod-constant"] = 1, ["unary-call"] = 1, ["unary-local"] = 1})[mode] or 2
  assert(seen == expected)
  if mode == "handler" then assert(err == object_error) end
  print(mode, seen, later, type(err))
end
for _, mode in ipairs{"mod-register", "mod-constant", "nil-add", "unary-call", "unary-local", "binary-local", "handler"} do
  check(mode)
end
