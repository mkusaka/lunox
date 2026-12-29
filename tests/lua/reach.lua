local function cycle(mode)
  collectgarbage(mode)
  local weak=setmetatable({}, {__mode='v'})
  local log={}
  local function guard(k,payload)
    return setmetatable({id=k,p=payload},{
      __close=function(self,err)
        collectgarbage()
        assert(not err and self.p.id==self.id)
        log[#log+1]=self.id
      end})
  end
  for i=1,40 do
    local co=coroutine.create(function()
      local obj={id=i}
      obj.cycle=obj
      weak[i]=obj
      local a <close> = guard(i,obj)
      local b <close> = guard(-i,{id=-i})
      local answer=coroutine.yield(i)
      collectgarbage()
      assert(answer==obj.id+2 and weak[i]==obj)
      return answer+1
    end)
    local ok,value=coroutine.resume(co)
    assert(ok and value==i)
    collectgarbage()
    assert(weak[i] and weak[i].id==i)
    if i%2==0 then
      local done,result=coroutine.resume(co,i+2)
      assert(done and result==i+3)
    end
    assert(coroutine.close(co))
    assert(coroutine.close(co))
    assert(#log==2*i and log[2*i-1]==-i and log[2*i]==i)
    co=nil
    collectgarbage()
    collectgarbage()
    assert(weak[i]==nil)
  end
  print(mode,#log,next(weak)==nil)
end
cycle("incremental")
cycle("generational")
