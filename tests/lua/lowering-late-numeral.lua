local function with_params(n, body)
    local names = {}
    for i = 1, n do names[i] = 'p' .. i end
    local source = 'return function(' .. table.concat(names, ',') .. ') ' .. body .. ' end'
    return assert(load(source, '=late-numeral', 't', {sink = function() end}))()
end

-- The delayed numeral leaves 80 free slots instead of 79. With batch
-- 10 the pending list write follows the overlapping record write.
local original = debug.getmetatable(0)
local mt = {}
for _, name in ipairs{'add', 'sub', 'mul', 'div', 'idiv', 'mod', 'pow', 'band', 'bor', 'bxor', 'shl', 'shr'} do
    mt['__' .. name] = function(a, b)
        assert(a == 1000 and type(b) == 'table')
        return b[1]
    end
end
mt.__lt = function(a, b)
    assert(type(a) == 'number' and type(b) == 'table')
    return b[1] == 1
end
debug.setmetatable(0, mt)
local rhs = '{1,[1]=99}'
assert(with_params(174, 'return 1000 - ' .. rhs)() == 1)
for _, op in ipairs{'+', '-', '*', '/', '//', '%', '^', '&', '|', '~', '<<', '>>'} do
    assert(with_params(174, 'return 1000 ' .. op .. ' ' .. rhs)() == 1, op)
end

-- ADDK can use a short constant or fall back to the two-register form.
local prefix = {}
for i = 1, 260 do prefix[i] = ('sink("k%d");'):format(i) end
assert(with_params(174, table.concat(prefix) .. 'return 1000 + ' .. rhs)() == 1)

-- Order comparisons retain a small numeral, not an arbitrary numeral.
assert(with_params(174, 'return 3 < ' .. rhs)())
assert(not with_params(174, 'return 129 < ' .. rhs)())
debug.setmetatable(0, original)

-- A real temporary occupied by the left operand still moves the RHS.
local receiver = setmetatable({}, {__add = function(a, b)
    if a == b then return a end
    return b[1]
end})
assert(with_params(174, 'return p1 + ' .. rhs)(receiver) == 1)
assert(with_params(174, 'return (p1+p1) + ' .. rhs)(receiver) == 99)

-- Register fallback preserves source order; the immediate SUB still
-- has its own signed-zero behavior.
local function ordered(t) return 20 - t[1] end
local function immediate(x) return x - 0 end
local function registers(x, y) return x - y end
assert(ordered{3} == 17 and 1/immediate(-0.0) == math.huge)
assert(1/registers(-0.0, 0) == -math.huge)
assert('prefix' .. ('suffix') == 'prefixsuffix')
