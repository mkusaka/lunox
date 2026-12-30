local function check()
    local function expect(text, expected, kind)
        local n = tonumber(text)
        assert(math.type(n) == kind and n == expected, text)
    end
    expect(" +0xFFFFFFFFFFFFFFFF ", -1, "integer")
    expect("-0X8000000000000000", math.mininteger, "integer")
    expect(" -0x1.Ap+2 ", -6.5, "float")
    expect(" +.5e-1\v", 0.05, "float")
    expect("1.", 1.0, "float")
    assert(1 / tonumber("-0.0") == -math.huge)
    assert(1 / tonumber("-0x0p3") == -math.huge)
    for _, text in ipairs({
        "NaN", "-inf", "+Infinity", "-.", "--1", "-+1", "+-2", "0x",
        "0x.p2", "0x1p+", "1e-", "1 2", "1--x", "1\000", "0xFF\0000", "\255"
    }) do
        assert(tonumber(text) == nil, text)
    end
    local total = 0
    for i = 1, "0x1.8p+1" do total = total + i end
    assert(total == 6 and math.type(total) == "integer")
end
check()
assert(load(string.dump(check)))()
print("numeric fallback")
