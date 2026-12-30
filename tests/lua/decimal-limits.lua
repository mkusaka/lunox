local function check()
    local high, low = math.maxinteger, math.mininteger
    assert(math.type(-9223372036854775808) == "float")
    assert(math.type(9223372036854775807) == "integer")
    for _, prefix in ipairs({"", "0", string.rep("0", 64)}) do
        for d = 0,9 do
            local s = prefix .. "922337203685477580" .. d
            local pos, neg = tonumber(" +" .. s .. "\t"), tonumber("-" .. s)
            assert(math.type(pos) == (d <= 7 and "integer" or "float"))
            assert(math.type(neg) == (d <= 8 and "integer" or "float"))
            if d <= 7 then assert(pos == high - (7 - d)) end
            if d <= 8 then assert(neg == low + (8 - d)) end
        end
    end
    for _, bad in ipairs({"", "-", "+", "++1", "12\0", "12z", "- 1", "12--3", "1\255"}) do
        assert(tonumber(bad) == nil)
    end
    local n = 0
    for i = high - 2, "+9223372036854775807" do
        assert(i == high - (2 - n) and math.type(i) == "integer")
        n = n + 1
    end
    assert(n == 3)
    n = 0
    for i = low + 2, "-9223372036854775808", -1 do
        assert(i == low + (2 - n) and math.type(i) == "integer")
        n = n + 1
    end
    assert(n == 3)
    return "decimal limits"
end

print(check())
