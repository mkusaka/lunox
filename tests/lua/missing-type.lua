-- A nonexistent slot looks like nil to luaL_getmetafield. Its
-- non-string result occupies only the first slot above the arguments.
local old = debug.getmetatable(nil)
local function fails(expected,fn,...)
    local ok,err=pcall(fn,...)
    assert(not ok and err:find(expected,1,true),err)
end
for _,case in ipairs{{"missing\0tail","missing"},{123,"number"},{false,"boolean"},{{},"table"}} do
    local field,kind = case[1],case[2]
    debug.setmetatable(nil,{__name=field})
    fails("number expected, got "..kind,math.abs)
    fails("string expected, got "..kind,string.len)
    fails("string expected, got "..kind,string.find,"x")
    fails("table expected, got "..kind,rawget)
    fails("number expected, got "..(type(field)=="string" and kind or "no value"),math.fmod)
    fails("number expected, got "..(type(field)=="string" and kind or "nil"),math.abs,nil)
    fails("value expected",tostring)
    debug.setmetatable(nil,old)
end
