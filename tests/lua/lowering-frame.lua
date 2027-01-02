local left, right = 20, 22
local function recursive(n)
    if n == 0 then return left + right end
    return recursive(n - 1)
end
assert(recursive(2) == 42)

local function outer(seed, ...extra)
    local tbl = { seed, ... }
    local function captured(x)
        return seed + x
    end
    local sum = 0
    for _, v in ipairs(tbl) do
        sum = sum + v
    end
    local function pair()
        return captured(sum), extra.n
    end
    return pair()
end

print(outer(5, 7, 9))
