-- Exercise both operand orders. An equal rank must preserve the first
-- argument's type. Real neighbors of the signed bounds differ by 1024
-- on the inner side of 2^63 and 2048 on the outer side.
local lo, hi = math.mininteger, math.maxinteger
local tiny = 0x1p-1074
local negtiny = -0x1p-1074
local function identical(a,b)
    return math.type(a)==math.type(b) and a==b and (a~=0 or 1/a==1/b)
end
local function ordered(a,b)
    assert(a<b and not (b<a) and a<=b and not (b<=a) and a~=b)
    assert(identical(math.min(a,b),a) and identical(math.min(b,a),a))
    assert(identical(math.max(a,b),b) and identical(math.max(b,a),b))
end
local function tied(a,b)
    assert(a==b and not (a<b) and not (b<a) and a<=b and b<=a)
    for _,op in ipairs({math.min, math.max}) do
        assert(identical(op(a,b),a) and identical(op(b,a),b))
    end
end
ordered(-math.huge,lo)
ordered(-0x1.0000000000001p63,lo)
tied(lo,-0x1p63)
ordered(-0x1p63,lo+1)
ordered(lo+1023,-0x1.fffffffffffffp62)
tied(lo+1024,-0x1.fffffffffffffp62)
ordered(-0x1.fffffffffffffp62,lo+1025)
ordered(negtiny,0)
tied(-0.0,0)
ordered(0,tiny)
ordered(hi-1024,0x1.fffffffffffffp62)
tied(hi-1023,0x1.fffffffffffffp62)
ordered(0x1.fffffffffffffp62,hi-1022)
ordered(hi,0x1p63)
ordered(hi,math.huge)
for exponent=53,62 do
    local n = 1<<exponent
    local f = n + 0.0
    ordered(n-1,f)
    tied(n,f)
    ordered(f,n+1)
    ordered(-n-1,-f)
    tied(-n,-f)
    ordered(-f,-n+1)
end
for _,n in ipairs({lo,hi,0,-1,1}) do
    local nan=0/0
    assert(not (n<nan or nan<n or n<=nan or nan<=n or n==nan))
    for _,op in ipairs({math.min,math.max}) do
        local x=op(nan,n)
        assert(x~=x and identical(op(n,nan),n))
    end
end

-- A winning NaN is copied without changing its sign or payload.
for _,bits in ipairs({
    0x7ff8000000000001, 0xfff8000000000001,
    0x7ff0000000000001, 0xfff0000000000001,
    0x7fffffffffffffff, 0xffffffffffffffff
}) do
    local raw = string.pack('<I8',bits)
    local nan = string.unpack('<d',raw)
    assert(nan~=nan)
    for _,op in ipairs({math.min,math.max}) do
        local x = op(nan,hi,lo,-math.huge,math.huge)
        assert(string.pack('<d',x)==raw)
        assert(op(hi,nan,lo)==(op==math.max and hi or lo))
    end
end

-- Lua narrows the exponent to a C int, including numeric strings.
assert(identical(math.ldexp(1,hi),0.5))
assert(identical(math.ldexp(1,lo),1.0))
assert(identical(math.ldexp(1,"4294967297"),2.0))
assert(identical(math.ldexp(-1,0x80000000),-0.0))
assert(identical(math.ldexp(1,0x7fffffff),math.huge))

-- Preserve the low bit until rounding the final subnormal.
assert(identical(math.ldexp(0x1.0000000000005p-1,-1024),0x0.2000000000001p-1022))
assert(identical(math.ldexp(0x1.0000000000009p-1,-1025),0x0.1000000000001p-1022))
assert(identical(math.ldexp(0x1.0000000000001p-1,-1074),tiny))
assert(identical(math.ldexp(-0x1.0000000000001p-1,-1074),negtiny))
assert(identical(math.ldexp(-0.5,-1074),-0.0))
assert(identical(math.ldexp(tiny,2097),0x1p1023))
