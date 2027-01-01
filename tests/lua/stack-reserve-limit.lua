collectgarbage('stop')
local names = {}
for i = 1, 70 do names[i] = 'v' .. i end
local work = assert(load('local function f() local ' .. table.concat(names, ',') .. '; f() end; return f', '=reserve'))()
local function descend(n) if n == 0 then return 0 end return 1 + descend(n - 1) end
local function run(n)
  local _, got = xpcall(work, function(message) return descend(n) end)
  return got == n, got
end
local lo, hi = 102, 109
assert(run(lo))
assert(not run(hi))
while hi - lo > 1 do
  local middle = (lo + hi) // 2
  if run(middle) then lo = middle else hi = middle end
end
print(lo, run(hi))
