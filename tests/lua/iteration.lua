local function check()
    local function invalid(t, k)
        local ok, err = pcall(next, t, k)
        assert(not ok and err == "invalid key to 'next'")
    end

    local t = table.create(8, 2)
    assert(next(t, 1) == nil and next(t, 8) == nil)
    invalid(t, 9)
    invalid(t, 8.0)
    rawset(t, 3.0, 'array')
    rawset(t, 2.5, 'fraction')
    assert(next(t, 1) == 3 and math.type(next(t, 1)) == 'integer')
    local k, v = next(t, 8)
    assert(k == 2.5 and v == 'fraction')
    invalid(t, 3.0)
    rawset(t, 3.0, nil)
    assert(next(t, 3) == 2.5)
    rawset(t, 2.5, nil)
    assert(next(t, 2.5) == nil and next(t) == nil)

    -- Resume with the exact keys yielded by next. Hash order itself
    -- can differ across processes, so capture this table's order first.
    for i = 1, 48 do rawset(t, i, i) end
    for i = 1, 12 do rawset(t, 'x'..i, i) end
    local keys = {}
    for key in next,t do keys[#keys+1] = key end
    assert(#keys == 60)
    for i, key in ipairs(keys) do
        rawset(t, key, nil)
        assert(next(t, key) == keys[i+1])
    end
    assert(next(t) == nil)

    local range = {}
    for i = 1, 3 do range[i] = i end
    assert(next(range, 4) == nil)
    invalid(range, 4.0)

    local weak = setmetatable(table.create(8,4), {__mode='v'})
    local keep = {}
    weak[1], weak[2], weak[4], weak.x = keep, {}, keep, keep
    weak.y, weak.z = {}, {}
    collectgarbage()
    collectgarbage()
    assert(weak[2] == nil and weak.y == nil and weak.z == nil)
    assert(next(weak, 1) == 4 and next(weak, 2) == 4)
    assert(next(weak, 4) == 'x' and next(weak, 8) == 'x')
    assert(weak[4] == keep and weak.x == keep)
end
check()
assert(load(string.dump(check)))()
print('iteration ok')
