for _, pause in ipairs({false, true}) do
  local n=0
  local object
  object=setmetatable({}, {__pairs=function()
    n=n+1
    if pause and n==1 then coroutine.yield("pause") end
    if n==240 then error("sentinel",0) end
    return pairs(object)
  end})
  local co=coroutine.create(function() return pcall(pairs,object) end)
  if pause then
    local ok, signal = coroutine.resume(co)
    assert(ok and signal=="pause")
  end
  local resumed, ok, reason=coroutine.resume(co)
  assert(resumed and not ok and reason == "C stack overflow")
  assert(n == (pause and 197 or 195))
end

-- The message handler inspects the failing frames before unwinding,
-- while the closer and the recovered caller see the trimmed stack.
local function contains_pairs()
  local level = 1
  while true do
    local row = debug.getinfo(level, "n")
    if not row then return false end
    if row.name == "pairs" then return true end
    level = level + 1
  end
end

local seen, closed = false, false
local object
object = setmetatable({}, {__pairs = function()
  return pairs(object)
end})
local co = coroutine.create(function()
  local ok, err = xpcall(function()
    local guard <close> = setmetatable({}, {__close = function(_, reason)
      assert(reason == "C stack overflow")
      assert(not contains_pairs())
      closed = true
    end})
    return pairs(object)
  end, function(message)
    seen = contains_pairs()
    return message
  end)
  assert(not ok and err == "C stack overflow")
  assert(not contains_pairs())
end)
local ok, err = coroutine.resume(co)
assert(ok, err)
assert(seen and closed)
