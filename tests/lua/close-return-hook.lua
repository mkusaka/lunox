-- A return hook reports the returned values, not the locals published for
-- the close method that ran before it.
local function work(p, ...)
  local x <close> = setmetatable({}, {__close = function() debug.getlocal(2, 1) end})
  return p + 1
end
local thread = coroutine.create(work)
debug.sethook(thread, function()
  local info = debug.getinfo(2, 'fr')
  if info.func == work then print(info.ftransfer, info.ntransfer) end
end, 'r')
print(coroutine.resume(thread, 3, 8, nil))
