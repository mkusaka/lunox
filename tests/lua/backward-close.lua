-- A backward branch closes only the suffix registered since the label.
-- Same-name declarations still occupy distinct cells.
local log, saved = {}, {}
local function resource(tag)
  return setmetatable({tag=tag}, {__close=function(self,err)
    assert(err==nil)
    log[#log+1]=self.tag
  end})
end
local function run()
  local x <close> = resource("outer")
  local n=0
  ::again::
  n=n+1
  local x <close>, plain = resource("a"..n), n
  saved[n]=function() return x.tag,plain end
  local x <close> = false
  local x <close> = resource("b"..n)
  if n<4 then goto again end
end
run()
assert(table.concat(log,",")=="b1,a1,b2,a2,b3,a3,b4,a4,outer")
for i=1,4 do
  local name,number=saved[i]()
  assert(name=="a"..i and number==i)
end
