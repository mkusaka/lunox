local calls = 0
local function fallback(n)
    calls = calls + n
    return false
end

local function run(flag)
    local n, sum = 0, 0
    while n < 4 do
        n = n + 1
        sum = sum + n
    end
    if flag and n == 4 or fallback(n) then
        sum = sum + 10
    else
        sum = sum - 1
    end
    return n, sum
end

local n, sum = run(true)
assert(n == 4 and sum == 20 and calls == 0)
n, sum = run(false)
assert(n == 4 and sum == 9 and calls == 4)
