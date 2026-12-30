local parts = {"a", "", "b\0", "c", "d"}
local a,b,c,d,e = table.unpack(parts)
assert(a..b..c..d..e == table.concat(parts))
local events = {}
local boundary = setmetatable({}, {__concat = function(_, suffix)
  events[#events+1] = suffix
  coroutine.yield(suffix)
  return "!"..suffix
end})
local t = coroutine.create(function() return a..c..e..boundary..c..d..e end)
local ok, suffix = coroutine.resume(t)
assert(ok and suffix=="b\0cd")
local done, result = coroutine.resume(t)
assert(done and result=="ab\0d!b\0cd" and #events==1)
assert(a..c..e..(17)..c..d..e == "ab\0d17b\0cd")
