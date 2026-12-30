-- getfield leaves the key above the date table. setfield also keeps
-- the value below the key. Arguments after the table are discarded.
local tag = "(C temporary)"
local fields = {year=2000, month=3, day=0}
local reads, writes = 0, 0
local proxy = setmetatable({}, {
    __index=function(t,k)
        local call = debug.getinfo(1,"n")
        assert(call.name==nil and call.namewhat=="")
        local n1,a = debug.getlocal(2,1)
        local n2,b = debug.getlocal(2,2)
        assert(n1==tag and a==t and n2==tag and b==k and not debug.getlocal(2,3))
        if k=="year" then
            local leap = os.time{year=2020,month=3,day=0}
            assert(os.date("!%F",leap)=="2020-02-29")
            assert(select(2,debug.getlocal(2,2))==k)
        end
        reads = reads+1
        return fields[k]
    end,
    __newindex=function(t,k,v)
        local call = debug.getinfo(1,"n")
        assert(call.name==nil and call.namewhat=="")
        local n1,a = debug.getlocal(2,1)
        local n2,b = debug.getlocal(2,2)
        local n3,c = debug.getlocal(2,3)
        assert(n1==tag and a==t and n2==tag and b==v and n3==tag and c==k)
        assert(not debug.getlocal(2,4))
        if k=="year" then
            assert(debug.setlocal(2,2,42)==tag and debug.setlocal(2,3,"ignored")==tag)
        end
        writes = writes+1
        fields[k] = v
    end
})
assert(os.time(proxy, 11, 22)==os.time{year=2000,month=2,day=29})
assert(reads==7 and writes==9 and fields.year==2000 and fields.yday==60)

-- Keep the redirected table alive solely through the edited slot.
local redirect = setmetatable({}, {
    __index=function(_,k)
        assert(k=="year")
        assert(debug.setlocal(2,1,{month=2,day=2})==tag)
        collectgarbage("collect")
        return 2000
    end
})
assert(os.time(redirect)==os.time{year=2000,month=2,day=2})
local out = {}
local other = setmetatable({}, {
    __index={year=2000,month=3,day=0},
    __newindex=function(_,k,v)
        assert(k=="year" and v==2000)
        assert(debug.setlocal(2,1,out)==tag)
    end
})
assert(os.time(other)==os.time{year=2000,month=2,day=29})
assert(out.year==nil and out.month==2 and out.day==29 and out.yday==60)

local names = {[os.date]="date",[os.time]="time",[os.difftime]="difference",
               [os.setlocale]="locale",[os.clock]="clock"}
local trace = {}
debug.sethook(function()
    local i = debug.getinfo(2,"fr")
    if names[i.func] then
        local _,first = debug.getlocal(2,1)
        trace[#trace+1] = names[i.func].."/"..type(first).."/"..i.ftransfer.."/"..i.ntransfer
    end
end,"r")
os.date(123,0)
os.date("!*t",0,33)
os.time({year=2024,month=2,day=29},55)
os.time(nil,33)
os.difftime("33",12,55)
os.setlocale("C","time",33)
os.clock(1,2)
debug.sethook()
print(table.concat(trace, " "))
