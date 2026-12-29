local weak=setmetatable({}, {__mode="v"})
local seen=0
local function run()
  local function failure()
    error({reason="cancel"},0)
  end
  local token <close> = setmetatable({}, {__close=function(_,err)
    collectgarbage()
    assert(weak.reason==err and err.reason=="cancel")
    seen=seen+1
  end})
  failure()
end
for i=1,12 do
  local co=coroutine.create(run)
  do
    local ok,e=coroutine.resume(co)
    assert(not ok and e.reason=="cancel")
    weak.reason=e
  end
  collectgarbage()
  assert(weak.reason and weak.reason.reason=="cancel")
  do
    local ok,e=coroutine.close(co)
    assert(not ok and e==weak.reason)
  end
  assert(coroutine.close(co) and seen==i)
  co=nil
  collectgarbage()
  collectgarbage()
  assert(weak.reason==nil)
end
print("retained errors",seen)
