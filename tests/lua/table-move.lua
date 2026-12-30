local function check()
    local source, dest, calls = {1,2,3}, {}, 0
    setmetatable(source, {__eq = function(a,b)
        calls = calls+1
        a[2] = 42
        return true
    end})
    assert(rawequal(table.move(source,'1',3,'2',dest),dest))
    assert(calls == 1 and dest[3] == 42)
    table.move(source,1,3,4,dest)
    table.move(source,2,1,2,dest)
    assert(calls == 1)

    for _, reverse in ipairs({true,false}) do
        local trace = ''
        setmetatable(source, {__eq = function(a,b)
            setmetatable(b,{__newindex = function(t,k,v)
                trace = trace .. k
                rawset(t,k,v)
            end})
            return reverse
        end})
        table.move(source,1,3,2,{})
        assert(trace == (reverse and '432' or '234'))
    end

    -- A reverse move inserts 8 and 7 before deleting 6 and 5. Clearing
    -- the destination first would instead shrink the reserved array.
    for _, last in ipairs({7,1000}) do
        local a = table.create(4,1)
        a[5] = 5
        a[6] = 6
        table.move(a,1,last,3)
        assert(a[7] == 5 and a[8] == 6 and not a[5] and not a[6])
        assert(pcall(next,a,1))
        assert(not pcall(next,a,9))
    end

    local t = table.pack(nil,nil,nil)
    assert(next(t,3) == 'n' and t.n == 3)
    t = table.create('3','1')
    table.insert(t,'1','x')
    assert(table.remove(t,'1') == 'x')
    assert(table.concat('') == '')
    for _, len in ipairs({math.maxinteger,-2}) do
        local proxy = setmetatable({}, {
            __len = function() return len end,
            __index = error,
            __newindex = rawset
        })
        table.insert(proxy,1,9)
        assert(rawget(proxy,1) == 9)
    end

    -- Unsigned MIN - 1 equals MAX. Abort immediately on the first read.
    local proxy = setmetatable({}, {
        __len = function() return math.maxinteger end,
        __index = function(_,k) error(k,0) end,
        __newindex = rawset
    })
    local ok, key = pcall(table.remove,proxy,math.mininteger)
    assert(not ok and key == math.mininteger)

    local function fails(expected, f, ...)
        local ok, err = pcall(f,...)
        assert(not ok and err == expected, tostring(err))
    end
    fails("bad argument #2 to 'table.move' (number expected, got no value)", table.move,{})
    fails("bad argument #3 to 'table.move' (too many elements to move)",
          table.move,{},math.mininteger,math.maxinteger,1)
    fails("bad argument #4 to 'table.move' (destination wrap around)",
          table.move,{},1,2,math.maxinteger)
    fails("bad argument #1 to 'table.create' (out of range)", table.create,-1)
    fails("bad argument #2 to 'table.sort' (function expected, got boolean)", table.sort,{1,2},false)
    fails("invalid value (boolean) at index 1 in table for 'concat'", table.concat,{false})

    -- Mirror the scalar writes, including nil holes. Compare both
    -- the final payloads and which cursors survived growth.
    local seed = 2
    local function sample(n)
        seed = (seed*16807)%2147483647
        return seed%n
    end
    for trial=1,32 do
        local finish = trial%2==0 and 31 or 7
        local array, hash, mask, dest = sample(5),sample(5),sample(128),sample(10)
        local a,b = table.create(array,hash),table.create(array,hash)
        for i=1,7 do
            if mask & (1<<(i-1)) ~= 0 then
                a[i]=i
                b[i]=i
            end
        end
        table.move(a,1,finish,dest)
        local first,last,step = 0,finish-1,1
        if dest>1 and dest<=finish then first,last,step = finish-1,0,-1 end
        for i=first,last,step do b[dest+i]=b[1+i] end
        for k=0,dest+finish do
            assert(a[k]==b[k])
            local actual = pcall(next,a,k)
            local expected = pcall(next,b,k)
            assert(actual==expected)
        end
    end
end
check()
assert(load(string.dump(check)))()
print('table move ok')
