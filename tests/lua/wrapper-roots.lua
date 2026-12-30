-- Keep only the wrapper strongly reachable across a collection.
-- The suspended coroutine must retain its live slots and upvalues.
local weak = setmetatable({}, {__mode="v"})
local function spawn()
  local anchor = {}
  local run = coroutine.wrap(function(...)
    local owner = coroutine.running()
    local slot = {}
    weak.thread, weak.slot, weak.capture = owner, slot, anchor
    weak.arg = ...
    local v = coroutine.yield("pause")
    assert(owner == coroutine.running() and weak.thread == owner)
    assert(weak.slot == slot and weak.capture == anchor and weak.arg == (...))
    return v
  end)
  assert(run({}) == "pause")
  return run
end
local function resume()
  local run = spawn()
  collectgarbage("collect")
  assert(weak.thread and coroutine.status(weak.thread) == "suspended")
  assert(weak.slot and weak.capture and weak.arg)
  assert(run(73) == 73 and coroutine.status(weak.thread) == "dead")
end
resume()
collectgarbage("collect")
assert(next(weak) == nil)
local function discard()
  local run = spawn()
  assert(weak.thread and coroutine.status(weak.thread) == "suspended")
end
discard()
collectgarbage("collect")
assert(next(weak) == nil)
