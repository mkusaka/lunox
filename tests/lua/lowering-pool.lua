local t = {other = 'different pooled key', field = 'initial'}
function t:method()
    return self.field
end

local function exercise(_ENV, x)
    local marker = 'loaded constant'
    t.field = 'replacement'
    t[7] = 'indexed value'
    t[x] = 'register key'
    local scaled = x * 1.25
    local object = setmetatable({}, {__add = function(a, b) return b end})
    return marker, t:method(), t[7], t[x], scaled == 2.5, object + 129.5
end

local marker, field, indexed, keyed, equal, fallback = exercise({t = t, setmetatable = setmetatable}, 2)
assert(marker == 'loaded constant')
assert(field == 'replacement' and indexed == 'indexed value' and keyed == 'register key')
assert(equal and fallback == 129.5)
assert(t.other == 'different pooled key')
local env = {beta = 'old beta', alpha = 'old alpha'}
local function globals(_ENV)
    global alpha, beta
    alpha, beta = 'new alpha', 'new beta'
    return beta, alpha
end
local beta, alpha = globals(env)
assert(beta == 'new beta' and alpha == 'new alpha')

local function across_goto(n)
    local marker = 'before the branch'
    goto done
    marker = 'skipped'
    ::done::
    return marker, n + 129.5
end
local marker_after, sum = across_goto(3)
assert(marker_after == 'before the branch' and sum == 132.5)
assert(assert(load('return 65537'))() == 65537)
assert(assert(load('return "pool literal"'))() == 'pool literal')

local function literal_group(taken)
    local other = 'an earlier pool slot'
    if taken then goto selected end
    do return other end
    ::selected::
    return 'the selected literal'
end
assert(literal_group(false) == 'an earlier pool slot')
assert(literal_group(true) == 'the selected literal')
