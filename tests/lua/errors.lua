local seen={}
local original={type="original"}
local replacement={type="replacement"}
local function resource(name,throws)
  return setmetatable({name=name},{
    __close=function(self,err)
      collectgarbage()
      seen[#seen+1]=self.name.."/"..(err and err.type or "ok")
      if throws then error(replacement,0) end
    end})
end
local function faulty()
  local first <close> = resource("outer")
  local last <close> = resource("inner",true)
  error(original,0)
end
local success,msg=pcall(faulty)
assert(not success and msg==replacement)
assert(table.concat(seen,",")=="inner/original,outer/replacement")
local co=coroutine.create(faulty)
success,msg=coroutine.resume(co)
assert(not success and msg==original)
assert(#seen==2)
collectgarbage()
success,msg=coroutine.close(co)
assert(not success and msg==replacement)
assert(coroutine.close(co))
assert(table.concat(seen,",")=="inner/original,outer/replacement,inner/original,outer/replacement")
print(table.concat(seen,","))
