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
