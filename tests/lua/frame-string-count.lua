-- All copies of a short string share an owner. Retaining two references
-- to one long string must charge it once until its last alias dies.
collectgarbage("stop")
local collect,rep=collectgarbage,string.rep
local function check(width)
  local function make() return rep("z",width) end
  local warm=make()
  collect("collect")
  local base=collect("count")
  local first=make()
  collect("collect")
  local delta=(collect("count")-base)*1024
  local second=first
  local alias=collect("count")
  first=nil
  collect("collect")
  local after=collect("count")
  second=nil
  collect("collect")
  local done=collect("count")
  local size = width <= 40 and 0 or width + 33
  assert(#warm == width and delta == size, delta)
  assert(alias == after and (after-done)*1024 == size)
end
for _,w in ipairs{40,41,64,257} do check(w) end
