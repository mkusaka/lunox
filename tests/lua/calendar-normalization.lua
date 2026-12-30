-- Both runners use UTC. Compare the mutated fields against the calendar
-- obtained from the returned timestamp, including the default noon.
local function check(t, expected, text)
    local stamp = os.time(t)
    assert(stamp == expected and math.type(stamp) == "integer")
    assert(os.date("!%F %T %j %w %G-W%V-%u", stamp) == text)
    local normalized = os.date("!*t", stamp)
    for k,v in pairs(normalized) do assert(t[k] == v) end
    assert(os.time(normalized) == stamp)
end

check({year=1900,month=2,day=29}, -2203848000, "1900-03-01 12:00:00 060 4 1900-W09-4")
check({year="2000",month=3,day=0}, 951825600, "2000-02-29 12:00:00 060 2 2000-W09-2")
check({year=2100,month=3,day=0}, 4107499200, "2100-02-28 12:00:00 059 0 2100-W08-7")
check({year=2024,month=0,day=32,hour=-25,min=120,sec=-61},
      1703984339, "2023-12-31 00:58:59 365 0 2023-W52-7")
check({year=2023,month=14,day=28,hour=23,min=59,sec=60},
      1709164800, "2024-02-29 00:00:00 060 4 2024-W09-4")
assert(os.date("!%G-W%V-%u", os.time{year=2016,month=1,day=1}) == "2015-W53-5")
assert(os.date("!%G-W%V-%u", os.time{year=2018,month=12,day=31}) == "2019-W01-1")

-- A normalized timestamp of -1 signals failure after field writeback.
local t = {year=1970,month=1,day=1,hour=0,sec=-1}
assert(not pcall(os.time, t))
assert(t.year==1969 and t.month==12 and t.day==31 and t.yday==365)
assert(t.hour==23 and t.min==59 and t.sec==59 and t.isdst==false)

-- Record the order separately from the contents of the result table.
local events = {}
local proxy = setmetatable({}, {
    __index=function(_,k)
        events[#events+1] = k
        return ({year=2000, month=3, day=0})[k]
    end,
    __newindex=function(_,k,v)
        events[#events+1] = k.."="..tostring(v)
    end
})
assert(os.time(proxy) == 951825600)
print(table.concat(events, " "))

-- In the UTC GNU reference, a supplied daylight-saving flag asks
-- mktime to subtract one hour. Zero and the empty string are true
-- in Lua. A second call sees the normalized false flag instead.
for _,flag in ipairs{true,0,"",{}} do
    local d={year=1970,month=1,day=1,hour=0,isdst=flag}
    assert(os.time(d)==-3600)
    assert(d.year==1969 and d.month==12 and d.day==31 and d.hour==23)
    assert(d.isdst==false and os.time(d)==-3600)
end
local d={year=1970,month=1,day=1,hour=0,isdst=false}
assert(os.time(d)==0 and d.hour==0 and d.isdst==false)

-- A decimal overflowing the timestamp range and a hexadecimal
-- integer wrapping to 1 have distinct interpretations.
assert(os.date("!%S","\v +0x10000000000000001\r")=="01")
assert(os.date("!%S","0x1.8p1")=="03")
assert(not pcall(os.date,"!%S","9223372036854775808"))
