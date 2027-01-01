assert(load([[
  local memory = 'not enough ' .. 'memory'
  local calls = 0
  local function handler() calls = calls + 1; return 'handled' end
  print(xpcall(error, handler, memory, 0))
  print(xpcall(error, handler, memory .. '!', 0))
  print(xpcall(function() error(memory) end, handler))
  local co = coroutine.create(function() return xpcall(error, handler, memory, 0) end)
  print(coroutine.resume(co))
  print(xpcall(error, function()
    calls = calls + 1
    error(memory, 0)
  end, 'original', 0))
  print(calls)
]], '=memory-error'))()
