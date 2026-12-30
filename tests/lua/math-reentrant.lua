-- A nested comparison can write both its own arguments and the
-- suspended outer call. Each call must remember an index, not a copy.
for _, maximum in ipairs({false,true}) do
    local select_outer = maximum and math.max or math.min
    local select_inner = maximum and math.min or math.max
    local outer, inner = {}, {}
    local a, b, c = setmetatable({},outer), setmetatable({},outer), setmetatable({},outer)
    local i, j = setmetatable({},inner), setmetatable({},inner)
    local changed, future = setmetatable({},outer), setmetatable({},outer)
    local nested, final = {}, {}
    local comparisons = 0

    function inner.__lt(left, right)
        assert(left==(maximum and j or i) and right==(maximum and i or j))
        assert(debug.setlocal(2,2,nested)=='(C temporary)')
        assert(debug.setlocal(4,2,changed)=='(C temporary)')
        assert(debug.setlocal(4,3,future)=='(C temporary)')
        collectgarbage()
        return 0, false
    end

    function outer.__lt(left, right)
        comparisons = comparisons + 1
        if comparisons==1 then
            assert(left==(maximum and a or b) and right==(maximum and b or a))
            assert(select_inner(i,j)==nested)
            local _, current = debug.getlocal(2,2)
            assert(current==changed)
            return '', false
        end
        assert(left==(maximum and changed or future) and right==(maximum and future or changed))
        assert(debug.setlocal(2,2,final)=='(C temporary)')
        return false, true
    end
    assert(select_outer(a,b,c)==final and comparisons==2)

    -- This tie did not exist before the comparison. The callback
    -- selected slot 2, so rescanning the final window would be wrong.
    function outer.__lt()
        assert(debug.setlocal(2,1,1.0)=='(C temporary)')
        assert(debug.setlocal(2,2,1)=='(C temporary)')
        return true
    end
    assert(math.type(select_outer(a,b))=='integer')
    assert(math.type(select_outer(1.0,1))=='float')

    local token = {}
    function outer.__lt()
        assert(select_inner(i)==i)
        error(token,0)
    end
    local ok, err = pcall(select_outer,a,b,c)
    assert(not ok and err==token)
end
-- A callback can replace every remaining operand with a primitive.
-- A second metamethod call or a lossy integer conversion changes the winner.
for _, maximum in ipairs({false,true}) do
    local extreme = maximum and math.max or math.min
    local count, mt = 0, {}
    local input = setmetatable({},mt)
    local function compare(current,next_value)
        function mt.__lt()
            count = count + 1
            assert(debug.setlocal(2,2,current)=='(C temporary)')
            assert(debug.setlocal(2,3,next_value)=='(C temporary)')
            return true
        end
        return extreme(input,input,input)
    end
    local whole, rounded = 9007199254740993, 9007199254740992.0
    local winner = compare(whole,rounded)
    if maximum then
        assert(winner==whole and math.type(winner)=='integer')
    else
        assert(winner==rounded and math.type(winner)=='float')
    end
    assert(1/compare(-0.0,0.0)==-math.huge)
    assert(compare(4,0/0)==4)
    local nan = compare(0/0,4)
    assert(nan~=nan)
    local high = compare(math.maxinteger,0x1p63)
    if maximum then
        assert(high==0x1p63 and math.type(high)=='float')
    else
        assert(high==math.maxinteger and math.type(high)=='integer')
    end
    assert(math.type(compare(math.mininteger,-0x1p63))=='integer')
    assert(compare(-0x1p63,math.mininteger)==math.mininteger and count==7)
end
