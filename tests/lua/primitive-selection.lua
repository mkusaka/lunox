local function immediate(x) return x - 0 end
local function registers(x, k) return x - k end
local function multiline(x)
    return x -
           0
end

local function chain(x)
    return x * 1 * 1 * 1 * 1 * 1 * 1 - 0
end

assert(1 / chain(-0.0) == math.huge)
assert(1 / chain('-0.0') == math.huge)
assert(1 / immediate(-0.0) == math.huge)
assert(1 / multiline(-0.0) == math.huge)
assert(1 / registers(-0.0, 0) == -math.huge)
assert(1 / immediate('-0.0') == -math.huge)
assert(1 / multiline('-0.0') == -math.huge)
assert(1 / registers('-0.0', 0) == -math.huge)

local function boundaries(x)
    return x - 127, x - 128, x - (-127), x - (-128),
           x + 128, x + 129, 128 + x, 129 + x, x * 129, 129 * x
end
local expected = {-126.5, -127.5, 127.5, 128.5, 128.5, 129.5, 128.5, 129.5, 64.5, 64.5}
for _, x in ipairs({0.5, '0.5'}) do
    local values = {boundaries(x)}
    assert(#values == #expected)
    for i, value in ipairs(expected) do
        assert(values[i] == value, i)
    end
end
print('primitive selection')
