local parent
local function probe(expected)
  assert(coroutine.status(parent) == "normal")
  assert(coroutine.isyieldable(parent) == expected)
end

parent = coroutine.create(function()
  coroutine.wrap(probe)(true)
  local value = setmetatable({}, {
    __tostring = function()
      assert(not coroutine.isyieldable())
      assert(coroutine.resume(coroutine.create(probe), false))
      coroutine.wrap(probe)(false)
      return coroutine.yield("forbidden")
    end
  })
  local ok, err = pcall(tostring, value)
  assert(not ok and err == "attempt to yield across a C-call boundary")
  assert(coroutine.isyieldable())
  coroutine.wrap(probe)(true)
  local resource <close> = setmetatable({}, {
    __close = function()
      coroutine.wrap(probe)(false)
      coroutine.yield("forbidden")
    end
  })
  coroutine.yield("ready")
end)
local ok, value = coroutine.resume(parent)
assert(ok and value == "ready", value)
assert(coroutine.isyieldable(parent))
ok, value = coroutine.close(parent)
assert(not ok and value == "attempt to yield across a C-call boundary", value)
print("native boundaries ok")
