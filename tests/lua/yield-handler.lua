-- An xpcall handler transforms the active error before __close runs.
-- A second error after suspension must pass through the handler again.
local events = {}
local function handler(reason)
  assert(not coroutine.isyieldable())
  events[#events + 1] = "handle " .. reason
  return "handled " .. reason
end

local function fail()
  local item <close> = setmetatable({}, {
    __close = function(_, err)
      events[#events + 1] = "close " .. err
      assert(coroutine.isyieldable())
      local reply = coroutine.yield(err)
      error(reply, 0)
    end
  })
  error("first", 0)
end

local co = coroutine.create(function()
  local ok, reason = xpcall(fail, handler)
  assert(not ok and reason == "handled second", reason)
  assert(coroutine.isyieldable())
  return reason
end)
local ok, value = coroutine.resume(co)
assert(ok and value == "handled first", value)
collectgarbage("collect")
ok, value = coroutine.resume(co, "second")
assert(ok and value == "handled second", value)
assert(coroutine.status(co) == "dead")
local log = table.concat(events, ",")
assert(log == "handle first,close handled first,handle second", log)
print("protected close", log)
