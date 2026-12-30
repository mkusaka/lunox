-- A finalizer can reach an ephemeron chain after the ordinary mark.
-- Weak values seen in the first pass must stay cleared on resurrection.
local keys = setmetatable({}, {__mode="k"})
local values = setmetatable({}, {__mode="v"})
local both = setmetatable({}, {__mode="kv"})
local saved, calls = nil, 0
local function seed()
  local object = setmetatable({}, {__gc=function(t)
    calls = calls + 1
    saved = t
    assert(values.item == nil and values.fn == nil and both[t] == nil)
    assert(keys[keys[t]]() == 73)
    t.ran = true
  end})
  local nextkey = {}
  local function payload() return 73 end
  keys[object], keys[nextkey] = nextkey, payload
  values.item, values.fn, both[object] = object, payload, payload
end
collectgarbage("stop")
seed()
collectgarbage("collect")
assert(calls == 1 and saved.ran and keys[keys[saved]]() == 73)
assert(next(values) == nil and next(both) == nil)
saved = nil
collectgarbage("collect")
assert(next(keys) == nil)

-- Drop many tables and closures together, then collect again with the
-- old free lists populated. Neither kind may leave stale weak endpoints.
local function populate(n)
  for i=1,n do
    local t = {}
    local function f() return t end
    keys[t], keys[f], values[i], both[f] = f, t, f, t
  end
end
for _,n in ipairs({5, 650, 650}) do
  populate(n)
  collectgarbage("collect")
  collectgarbage("collect")
  assert(next(keys) == nil and next(values) == nil and next(both) == nil)
  local live = {}
  for i=1,n do
    local t = {i}
    local function f() return t end
    live[i] = f
    assert(keys[t] == nil and keys[f] == nil and both[f] == nil and values[i] == nil)
  end
  for i=1,n do assert(live[i]()[1] == i) end
end
assert(calls == 1)
collectgarbage("restart")
