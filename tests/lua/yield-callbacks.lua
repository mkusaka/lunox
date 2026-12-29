-- Libraries that call Lua without a continuation cannot allow suspension.
local boundary = "attempt to yield across a C-call boundary"
local calls = 0
local function blocked()
  calls = calls + 1
  assert(not coroutine.isyieldable())
  coroutine.yield("unexpected")
end

local function worker()
  local function check(fn, ...)
    local ok, err = pcall(fn, ...)
    assert(not ok and err == boundary, err)
    assert(coroutine.isyieldable())
  end
  check(table.sort, {2, 1}, blocked)
  check(string.gsub, "x", "x", blocked)
  local iter, t, index = ipairs(setmetatable({}, {__index = blocked}))
  check(iter, t, index)
  local chunk, err = load(blocked)
  assert(chunk == nil and err == boundary, err)
  assert(calls == 4 and coroutine.isyieldable())

  -- pairs, unlike ipairs, has a continuation. A suspended __pairs
  -- must resume with all four iterator values, including the closer.
  local object = setmetatable({}, {
    __pairs = function()
      assert(coroutine.isyieldable())
      return coroutine.yield("pairs")
    end
  })
  local sum = 0
  for key, value in pairs(object) do
    sum = sum + key * value
  end
  return sum
end

local co = coroutine.create(worker)
local ok, event = coroutine.resume(co)
assert(ok and event == "pairs", event)
local closed = false
local closer = setmetatable({}, {__close = function(_, err)
  assert(err == nil)
  closed = true
end})
local success, sum = coroutine.resume(co, next, {4, 5}, nil, closer)
assert(success and sum == 14 and closed, sum)
assert(coroutine.status(co) == "dead")
print("native callbacks", calls, sum, closed)
