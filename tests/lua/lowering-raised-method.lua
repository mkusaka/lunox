local err = {}
local long = string.rep("long", 16)
local function check(stage, wide)
  local n, observed, later = 0, nil, 0
  local function run()
    local guard <close> = setmetatable({}, {__close = function(_, e)
      assert(e == err)
      observed = n
    end})
    local function fail(v)
      n = v
      error(err, 0)
    end
    local object = {}
    local function hit(self, a, b)
      assert(self == object and a == 7 and b == 8 and n == 10)
      fail(13)
    end
    if stage == "lookup" then
      setmetatable(object, {__index = function(self, key)
        assert(self == object and key == (wide and long or "short") and n == 10)
        fail(14)
      end})
    else
      object.short, object[long] = hit, hit
    end
    local function receiver()
      if stage == "receiver" then fail(11) end
      n = 10
      return object
    end
    local function arguments()
      assert(n == 10)
      if stage == "arguments" then fail(12) end
      return 7, 8
    end
    local function unreachable()
      later = later + 1
    end
    if wide then
      return (receiver():longlonglonglonglonglonglonglonglonglonglonglonglonglonglonglong(arguments())), unreachable()
    end
    return (receiver():short(arguments())), unreachable()
  end
  local ok, result = pcall(run)
  assert(not ok and result == err and later == 0)
  assert(observed == ({receiver = 11, arguments = 12, method = 13, lookup = 14})[stage])
  print(stage, wide, observed, later)
end
for _, stage in ipairs{"receiver", "lookup", "arguments", "method"} do
  check(stage, false)
  check(stage, true)
end
