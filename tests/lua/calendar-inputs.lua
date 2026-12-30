-- An ordinary format preserves NUL bytes. The table selector and the
-- failing conversion quoted in a diagnostic use a C string.
assert(os.date("!%Y\0%T"," 0x10 ") == "1970\0".."00:00:16")
assert(os.date("!*t\0tail","0.0").year == 1970)
assert(os.date("!%F %T","-1") == "1969-12-31 23:59:59")
assert(os.date("!%%!%Y",0) == "%!1970")
local function rejects(expected,fn,...)
    local ok,err = pcall(fn,...)
    assert(not ok and err:find(expected,1,true),err)
end
rejects("invalid conversion specifier '%Qtail'",os.date,"!%Qtail\0more",0)
rejects("invalid conversion specifier '%'",os.date,"!%",0)
rejects("string expected, got boolean",os.date,false,false)
rejects("number has no integer representation",os.date,"!%F","1.25")
rejects("field 'year' missing in date table",os.time,{})
rejects("field 'month' is not an integer",os.time,{year=2000,month="2\0"})
rejects("field 'day' is out-of-bound",os.time,{year=2000,month=2,day=0x80000000})
local t={year="0x7d0",month="3.0",day=0,sec="60.0",min="-1"}
assert(os.time(t)==os.time{year=2000,month=2,day=29})
assert(math.type(t.year)=="integer" and t.sec==0 and t.min==0 and t.hour==12)

-- Category options stop at NUL. No host locale data is needed.
assert(os.setlocale(nil,"time\0ignored")=="C")
assert(os.setlocale("C\0ignored","time")=="C")
rejects("invalid option 'ti'",os.setlocale,nil,"ti\0me")
local named=setmetatable({}, {__name="calendar",__tostring=function() error("unexpected conversion") end})
rejects("string expected, got calendar",os.date,named)
rejects("number expected, got calendar",os.date,"!%F",named)

-- The difference is taken before rounding to binary64. Adjacent
-- integers can coincide when each operand is converted separately.
local hi,lo=math.maxinteger,math.mininteger
assert(os.difftime(hi,hi-1)==1 and os.difftime(lo,lo+1)==-1)
assert(os.difftime(hi,lo)==0x1p64 and os.difftime(lo,hi)==-0x1p64)
assert(math.type(os.difftime(" 0x10 ","16.0"))=="float")
rejects("number has no integer representation",os.difftime,"1.5",0)

-- Preserve the complete prefix across buffer growth and quote the
-- failing suffix only, even if that suffix also needs a large buffer.
local pad=string.rep("a",4097)
assert(os.date("!"..pad.."%Y\0%%",0)==pad.."1970\0%")
rejects("invalid conversion specifier '%Q"..pad.."'",os.date,"!"..pad.."%Q"..pad.."\0end",0)

-- Control the NaN sign explicitly, independently of arithmetic.
for _,msb in ipairs{0x7f,0xff} do
    local x = string.unpack(">d",string.char(msb,0xf8,0,0,0,0,0,1))
    print(os.date(x,0),tostring(x),x.."",string.len(x))
end
