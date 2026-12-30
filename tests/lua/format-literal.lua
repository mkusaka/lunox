local function check(value)
    local mt = debug.getmetatable(value)
    local calls = 0
    local result
    debug.setmetatable(value,{__tostring=function(arg)
        calls = calls+1
        assert(arg==value)
        return result
    end})
    for _,text in ipairs{"replacement", "a\0b", ("abc"):rep(1700), 12} do
        result = text
        assert(string.format("A%qB",value) == "A"..text.."B")
    end
    assert(calls==4)
    assert(not pcall(string.format,"%1q",value) and calls==4)
    result = {}
    local ok,err = pcall(string.format,"%q",value)
    assert(not ok and err=="'__tostring' must return a string" and calls==5)
    local marker = {}
    debug.setmetatable(value,{__tostring=function() error(marker,0) end})
    ok,err = pcall(string.format,"%q",value)
    debug.setmetatable(value,mt)
    assert(not ok and err==marker)
end
check(nil)
check(false)
check(true)
assert(string.format("%q|%q|%q",nil,false,true)=="nil|false|true")

-- Other literals bypass the conversion hook.
for _,v in ipairs{42, 1.25, "abc"} do
    local expected = string.format("%q",v)
    local mt = debug.getmetatable(v)
    debug.setmetatable(v,{__tostring=function() error("unexpected") end})
    local actual = string.format("%q",v)
    debug.setmetatable(v,mt)
    assert(actual==expected)
end
