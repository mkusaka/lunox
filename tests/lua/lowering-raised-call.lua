local raised, replaced = {}, {}
local function check(replace, nested)
  local observed, later, escaped, prefix = nil, 0, nil, 0
  local function run()
    local n = 0
    escaped = function() return n end
    local guard <close> = setmetatable({}, {__close = function(_, err)
      assert(err == raised)
      observed = n
      if replace then error(replaced, 0) end
    end})
    local function fail()
      assert(n == (nested and 3 or 0))
      n = 17
      error(raised, 0)
    end
    local function must_not_run()
      later = later + 1
      return 99
    end
    if nested then
      local function first()
        prefix = prefix + 1
        n = 3
        return 7
      end
      return (must_not_run(first(), fail(), must_not_run())), must_not_run()
    end
    return (fail()), (must_not_run())
  end
  local ok, err = pcall(run)
  assert(not ok and err == (replace and replaced or raised))
  assert(observed == 17 and escaped() == 17 and later == 0 and prefix == (nested and 1 or 0))
  print(ok, err == raised, err == replaced, observed, escaped(), later, prefix)
end
check(false, false)
check(true, false)
check(false, true)
