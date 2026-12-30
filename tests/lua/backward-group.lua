local closed, seen = {}, {}
local mt = {__close = function(self)
  closed[#closed+1] = self.id
end}
local x, n = 7, 0
local function outer() return x end
::again::
assert(x == 7 and #closed == n)
n = n + 1
local handle <close>, x, x = setmetatable({id=n}, mt), 20, n
seen[n] = function() return x end
assert(handle.id == n and x == n)
if n < 4 then goto again end
assert(outer() == 7)
for i=1,3 do assert(closed[i] == i and seen[i]() == i) end

