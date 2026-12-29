local seen,revived=0,nil
local ephemerons=setmetatable({}, {__mode='k'})
local function run()
  local key={}
  ephemerons[key]={back=key,token=777}
  local item=setmetatable({key=key}, {__gc=function(x) seen=seen+1;revived=x end})
  local function capture() return item end
  coroutine.yield()
  assert(ephemerons[capture().key].token==777)
end
local co=coroutine.create(run)
assert(coroutine.resume(co))
collectgarbage()
assert(seen==0)
assert(coroutine.resume(co))
assert(coroutine.close(co))
co=nil
collectgarbage()
collectgarbage()
assert(seen==1 and revived and ephemerons[revived.key].token==777)
revived=nil
collectgarbage()
collectgarbage()
assert(seen==1 and next(ephemerons)==nil)
print("finalized once",seen)
