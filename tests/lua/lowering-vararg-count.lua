local function head(...)
    local first = ...
    return first
end
local function all(...)
    return ...
end
assert(head(nil, 'later') == nil)
assert(head('first', 'later') == 'first')
assert(select('#', all(nil, 'later', nil)) == 3)

local function packed_head(n, ...args)
    args.n = n
    args[1] = nil
    local first = ...
    return first
end
local function packed_all(n, ...args)
    args.n = n
    args[1] = nil
    return ...
end
assert(packed_head(0, 'discarded') == nil)
assert(packed_head(1073741823, 'deleted') == nil)
local a, b, c = packed_all(3, 'deleted', 'kept')
assert(a == nil and b == 'kept' and c == nil)
assert(select('#', packed_all(3, 'deleted', 'kept')) == 3)
assert(select('#', packed_all(0, 'discarded')) == 0)

for _, fn in ipairs{packed_head, packed_all} do
    for _, n in ipairs{false, 1.0, 1.5, -1, 1073741824, '1'} do
        local ok, err = pcall(fn, n, 'arg')
        assert(not ok and err:find("vararg table has no proper 'n'", 1, true), err)
    end
    local ok, err = pcall(fn, nil, 'arg')
    assert(not ok and err:find("vararg table has no proper 'n'", 1, true), err)
end
