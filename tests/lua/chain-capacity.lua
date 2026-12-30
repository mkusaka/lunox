-- The final redirect performs one raw probe without another handler step.
local function check()
    local sink = table.create(4, 4)
    local route = {__newindex=sink}
    local proxy = setmetatable({}, route)
    for _=1,1999 do
        proxy = setmetatable({}, {__newindex=proxy})
    end
    local function put(k,v) proxy[k]=v end
    local function check_write(k,v,success)
        local ok,why = pcall(put,k,v)
        assert(ok==success)
        if ok then assert(rawget(sink,k)==v)
        else assert(why:find("'__newindex' chain too long; possible loop",1,true)) end
    end
    local short,long = string.rep('s',40),string.rep('s',41)
    local function probe(cached)
        for _,k in ipairs({1,2.0,4,'missing',short}) do check_write(k,nil,cached) end
        for _,k in ipairs({0,5,1.5,false,long}) do check_write(k,nil,false) end
    end
    probe(true)
    setmetatable(sink,{})
    probe(true)
    local meta = {marker=1}
    setmetatable(sink,meta)
    probe(false)
    sink[1]=10
    probe(true)
    meta.marker=2
    probe(true)
    meta.other=3
    probe(false)
    sink[1]=10
    probe(true)
    rawset(meta,'marker',3)
    probe(false)
    sink[1]=10
    probe(true)
    meta.__newindex=function() error('handler should not run') end
    probe(false)
    meta.__newindex=nil
    probe(false)
    sink[1]=10
    probe(true)
    setmetatable(sink,nil)
    check_write(4.0,7,true)
    check_write(5,7,false)
    check_write(long,7,false)
    for _,k in ipairs({'a','b','c',short}) do check_write(k,7,true) end
    check_write('extra',7,false)
    check_write('a',8,true)
    check_write('a',nil,true)
    -- A removed key is still a cursor, not a free slot for fast insertion.
    check_write('a',9,false)

    -- Reuse the same 2,000 forwards. Array hints are exact, while
    -- a nonempty hash reservation rounds up to a power of two.
    local names = {}
    for i=1,17 do names[i]='key'..i end
    for _,hint in ipairs({0,1,2,3,4,5,7,8,9}) do
        sink=table.create(hint,hint)
        route.__newindex=sink
        for i=1,hint do check_write(i,i,true) end
        check_write(hint+1,1,false)
        local capacity = hint==0 and 0 or 1
        while capacity<hint do capacity=capacity*2 end
        for i=1,capacity do check_write(names[i],i,true) end
        check_write(names[capacity+1],1,false)
    end
end
check()
assert(load(string.dump(check)))()
print('chain capacity ok')
