local log={}
local weak=setmetatable({}, {__mode="v"})
local function resource(name)
  local object=setmetatable({name=name},{
    __close=function(self,err)
      assert(err==nil)
      log[#log+1]=self.name..":begin"
      local reply=coroutine.yield(self.name)
      collectgarbage()
      assert(reply==self.name.."-ok")
      log[#log+1]=self.name..":end"
    end})
  weak[name]=object
  return object
end
local co=coroutine.create(function()
  local a <close> = resource("a")
  local b <close> = resource("b")
  local value={tag=41}
  weak.result=value
  return value,nil,43
end)
local ok,key=coroutine.resume(co)
assert(ok and key=="b")
collectgarbage()
assert(weak.a and weak.b and weak.result)
ok,key=coroutine.resume(co,"b-ok")
assert(ok and key=="a")
collectgarbage()
assert(weak.a and weak.result)
local values=table.pack(coroutine.resume(co,"a-ok"))
assert(values.n==4 and values[1] and values[2].tag==41 and values[3]==nil and values[4]==43)
assert(table.concat(log,",")=="b:begin,b:end,a:begin,a:end")
assert(coroutine.close(co))
print(table.concat(log,","),values[2].tag,values[4])
