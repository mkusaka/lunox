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
    object.short, object[long] = hit, hit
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
  assert(observed == (stage == "receiver" and 11 or stage == "arguments" and 12 or 13))
  print(stage, wide, observed, later)
end
for _, stage in ipairs{"receiver", "arguments", "method"} do
  check(stage, false)
  check(stage, true)
end
