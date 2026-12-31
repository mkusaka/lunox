-- debug.setlocal can store an object in a slot of a running library call.
-- The collector must keep it even when the call itself ignores that slot.
local function churn()
  local kept = {}
  for i = 1, 200 do kept[i] = {tag = 'other' .. i} end
  return kept
end

local function level_of(thread)
  for level = 0, 12 do
    local info = thread and debug.getinfo(thread, level, 'f') or debug.getinfo(level + 1, 'f')
    if info and info.func == table.concat then return level end
  end
end

-- Slot 5 is the buffer of table.concat, unused after its creation.
local function check(edit)
  local list = setmetatable({}, {__index = function(_, i)
    if i == 1 then edit() end
    return 'a'
  end})
  assert(table.concat(list, ',', 1, 3) == 'a,a,a')
end

check(function()
  local level = level_of()
  assert(debug.setlocal(level, 5, {tag = 'mine'}))
  collectgarbage()
  local kept = churn()
  local _, value = debug.getlocal(level, 5)
  print(type(value), value.tag, #kept)
end)

local outer = coroutine.running()
check(function()
  coroutine.wrap(function()
    local level = level_of(outer)
    for slot = 2, 5 do debug.setlocal(outer, level, slot, {tag = 'mine' .. slot}) end
    collectgarbage()
    local kept = churn()
    for slot = 2, 5 do
      local _, value = debug.getlocal(outer, level, slot)
      print(slot, type(value), value.tag, #kept)
    end
  end)()
end)
