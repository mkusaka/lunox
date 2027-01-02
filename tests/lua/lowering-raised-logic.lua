local err = {}
local function check(mode)
  local n, seen, later = 0, nil, 0
  local function fail(v)
    n = v
    error(err, 0)
  end
  local function rest()
    later = later + 1
  end
  local object
  object = setmetatable({}, {__lt = function(a, b)
    if mode == "left-literal" then assert(a == 7 and b == object)
    else assert(a == object and b == 7) end
    fail(5)
  end})
  local function get()
    n = 4
    return object
  end
  local function body()
    local guard <close> = setmetatable({}, {__close = function(_, e)
      assert(e == err)
      seen = n
    end})
    local no, yes = false, true
    if mode == "left-literal" then return 7 < get(), rest() end
    if mode == "register" then
      local k = 7
      return get() < k, rest()
    end
    if mode == "index-literal" then return ({object})[1] < 7, rest() end
    if mode == "not-compare" then return not (object < 7), rest() end
    if mode == "right-or" then return (no or fail(5)), rest() end
    if mode == "not-and" then return not (yes and fail(5)), rest() end
    local skipped = nil
    local function must_not_run()
      skipped = true
      fail(99)
    end
    assert((no and must_not_run()) == false)
    assert((yes or must_not_run()) == true)
    assert(not (no and must_not_run()))
    assert(skipped == nil)
    return fail(5) and must_not_run(), rest()
  end
  local ok, value = pcall(body)
  assert(not ok and value == err and seen == 5 and later == 0)
  print(mode, seen, later)
end
for _, mode in ipairs{"left-literal", "register", "index-literal", "not-compare", "right-or", "not-and", "skip"} do
  check(mode)
end
