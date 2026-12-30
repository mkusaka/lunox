local function check()
    local nan, inf = 0/0, math.huge
    local t = {}
    local aliases = {
        {0.0, 0}, {-0.0, 0}, {1.0, 1}, {-1.0, -1},
        {0x1.fffffffffffffp52, 9007199254740991},
        {0x1p53, 9007199254740992},
        {0x1.0000000000001p53, 9007199254740994},
        {-0x1p63, math.mininteger},
        {0x1.fffffffffffffp62, 9223372036854774784},
    }
    for _, pair in ipairs(aliases) do
        local x, i = pair[1], pair[2]
        t[x] = 'float'
        assert(t[i] == 'float' and math.type(next(t)) == 'integer')
        rawset(t, i, 'int')
        assert(rawget(t, x) == 'int')
        t[x] = nil
        assert(next(t) == nil)
    end

    local other = {0x1p63, -0x1.0000000000001p63, inf, -inf, 0.25, -0.25, 0x1p-1074}
    for i, x in ipairs(other) do t[x] = i end
    t[math.maxinteger], t[math.mininteger] = 'max', 'min'
    t[0x1p53], t[9007199254740993] = 'exact', 'next'
    for i, x in ipairs(other) do assert(t[x] == i) end
    assert(t[math.maxinteger] == 'max' and t[math.mininteger] == 'min')
    assert(t[0x1p53] == 'exact' and t[9007199254740993] == 'next')

    local cursor = {1, 2, [0] = 3, [1.5] = 4, [inf] = 5}
    for _, k in ipairs({1.0, 2.0, 0.0, -0.0, nan, 'absent'}) do
        local ok, why = pcall(next, cursor, k)
        assert(not ok and why == "invalid key to 'next'")
    end
    for _, k in ipairs({1, 2, 0, 1.5, inf}) do
        assert(pcall(next, cursor, k))
    end

    local seen = 0
    local function intercept(_, k, v)
        seen = seen + 1
        if v == 'nil' then assert(k == nil)
        elseif v == 'nan' then assert(k ~= k)
        elseif v == 'zero' then assert(k == 0 and 1 / k == -inf)
        else assert(k == 1 and math.type(k) == 'float') end
    end
    local sink = setmetatable({}, {__newindex = intercept})
    local proxy = setmetatable({}, {__newindex = sink})
    local function write(k, v)
        proxy[k] = v
    end
    write(nil, 'nil')
    write(nan, 'nan')
    write(-0.0, 'zero')
    write(1.0, 'one')
    rawset(sink, 1, 17)
    write(1.0, 'replaced')
    assert(seen == 4 and sink[1] == 'replaced')
    local function invalid(k, label)
        assert(t[k] == nil and rawget(t, k) == nil)
        local ok, why = pcall(rawset, t, k, nil)
        assert(not ok and why == 'table index is ' .. label)
        ok, why = pcall(function() t[k] = nil end)
        assert(not ok and why:match('table index is ' .. label .. '$'))
        ok, why = pcall(function() return {[k] = 1} end)
        assert(not ok and why:match('table index is ' .. label .. '$'))
    end
    invalid(nil, 'nil')
    invalid(nan, 'NaN')
end
check()
assert(load(string.dump(check)))()
print('numeric keys ok')
