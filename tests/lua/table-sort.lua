local function check()
    local data = {4,2,5,1,3}
    local trace = ''
    local proxy = setmetatable({},{
        __len = function() return #data end,
        __index = function(_,k)
            trace = trace..'R'..k
            return data[k]
        end,
        __newindex = function(_,k,v)
            trace = trace..'W'..k..v
            data[k] = v
        end
    })
    table.sort(proxy,function(a,b)
        trace = trace..'C'..a..b
        return a<b
    end)
    assert(trace == 'R1R5C34W13W54R3R1C53R5C45W34W55R3R4W31W44R2C24R3C14R4C44R3C41W44W44R1R3C13W11W33R2R1C21R3C32', trace)
    assert(table.concat(data)=='12345')
    local ok, msg = pcall(table.sort,{1,2,3,4},function() return true end)
    assert(not ok and msg=='invalid order function for sorting')
    -- The sort's own error names its Lua caller. A user error carrying
    -- the same text preserves its requested level instead.
    local located=assert(load([[table.sort({1,2,3,4,5}, ...)]],"@sort-call.lua"))
    local diagnostic="invalid order function for sorting"
    for _,always in ipairs{true,false} do
        local seen=0
        local ok,reason=pcall(located,function(a,b)
            seen=seen+1
            if always then return true end
            if seen<=3 then return a<b end
            return a==3
        end)
        assert(not ok and reason=="sort-call.lua:1: "..diagnostic,reason)
    end
    local ok,reason=pcall(located,function() error(diagnostic,0) end)
    assert(not ok and reason==diagnostic,reason)
    local t = {3,2,1}
    local calls = 0
    local success, why = pcall(table.sort,t,function(a,b)
        calls = calls+1
        if calls == 2 then error('stop',0) end
        return a<b
    end)
    assert(not success and why=='stop' and table.concat(t)=='123')
    ok, msg = pcall(table.sort,setmetatable({},{__len=function() return 2147483647 end}),false)
    assert(not ok and msg=="bad argument #1 to 'table.sort' (array too big)", tostring(msg))

    -- The first value can still be in use when another proxy read runs GC.
    local values = {5,7,6,4,1,3,2}
    local fresh = setmetatable({}, {
        __len=function() return #values end,
        __index=function(_,k)
            collectgarbage('collect')
            return {n=values[k]}
        end,
        __newindex=function(_,k,v)
            collectgarbage('collect')
            values[k]=v.n
        end
    })
    table.sort(fresh, function(a,b) return a.n<b.n end)
    assert(table.concat(values)=='1234567')

    local repeated = {}
    for i=1,256 do repeated[i]=i%16 end
    table.sort(repeated)
    for i=1,256 do assert(repeated[i]==(i-1)//16) end

    -- Equal ranks need not be stable. Every distinct payload must
    -- survive exactly once, with ranks nondecreasing.
    for n=0,31 do
        local entries, payloads = {}, {}
        for i=1,n do
            local entry = {rank=(i*i+3*n+i)%7}
            entries[i],payloads[entry] = entry,true
        end
        table.sort(entries,function(a,b) return a.rank<b.rank end)
        assert(#entries==n)
        for i,entry in ipairs(entries) do
            assert(payloads[entry] and (i==1 or entries[i-1].rank<=entry.rank))
            payloads[entry]=nil
        end
        assert(next(payloads)==nil)
    end
end
check()
assert(load(string.dump(check)))()
print('table sort ok')
