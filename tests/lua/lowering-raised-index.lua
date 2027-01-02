local err = {}
local function check(which)
  local seen, n, later = nil, 0, 0
  local function fail(i)
    n = i
    error(err, 0)
  end
  local outer = setmetatable({}, {__index = function(_, key)
    assert(key == 7 and n == 5)
    fail(6)
  end})
  local keys = setmetatable({}, {__index = function()
    if which == "moved-key" then fail(4) end
    n = 5
    return 7
  end})
  local function box()
    if which == "receiver" then fail(1) end
    return outer
  end
  local function key()
    fail(2)
  end
  local function rest()
    later = later + 1
  end
  local function body()
    local guard <close> = setmetatable({}, {__close = function(_, e)
      assert(e == err)
      seen = n
    end})
    if which == "receiver" or which == "key" then
      return box()[key()], rest()
    elseif which == "global" then
      local _ENV = setmetatable({}, {__index = function(_, name)
        assert(name == "missing")
        fail(3)
      end})
      return missing, rest()
    end
    return outer[keys["selected"]], rest()
  end
  local ok, value = pcall(body)
  assert(not ok and value == err and later == 0)
  assert(seen == ({receiver = 1, key = 2, global = 3, ["moved-key"] = 4, lookup = 6})[which])
  print(which, seen, later)
end
for _, name in ipairs{"receiver", "key", "global", "moved-key", "lookup"} do
  check(name)
end
