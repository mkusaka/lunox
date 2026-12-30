local function check()
    local function invalid(t, cursor)
        local ok, why = pcall(next, t, cursor)
        assert(not ok and why == "invalid key to 'next'")
    end
    local t = table.create(0,32)
    for _,x in ipairs({0.0,-0.0,3.0,0x1p53,-0x1p63}) do
        local i=assert(math.tointeger(x))
        rawset(t,x,'value')
        invalid(t,x)
        assert(pcall(next,t,i))
        local before, v = next(t,i)
        rawset(t,i,nil)
        invalid(t,x)
        local after, w = next(t,i)
        assert(after==before and w==v)
    end

    local keys={0x1p63,-0x1.0000000000001p63,math.maxinteger,math.mininteger,
                9007199254740993,math.huge,-math.huge,0.125,'retained'}
    for i,k in ipairs(keys) do rawset(t,k,i) end
    rawset(t,'removed',100)
    rawset(t,'removed',nil)
    assert(pcall(next,t,'removed'))
    for i=1,128 do if i~=3 then rawset(t,i,true) end end
    -- A resize removes dead hash entries. A new array slot with the
    -- same numeric cursor remains valid, even when the slot is empty.
    invalid(t,'removed')
    invalid(t,3.0)
    assert(next(t,3)==4)
    for i,k in ipairs(keys) do
        assert(t[k]==i and pcall(next,t,k))
        local expected, v = next(t,k)
        rawset(t,k,nil)
        local actual, w = next(t,k)
        assert(actual==expected and w==v)
    end
end
check()
assert(load(string.dump(check)))()
print('hash cursors ok')
