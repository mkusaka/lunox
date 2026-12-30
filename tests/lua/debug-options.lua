-- Lua checks the options type and a leading '>' before looking up the
-- level. Unknown options in the rest of the string require a live frame.
local function check()
    local co=coroutine.create(function() end)
    local function fails(index,detail,...)
        local ok,msg=pcall(debug.getinfo,...)
        local expected="bad argument #"..index.." to 'debug.getinfo' ("..detail..")"
        assert(not ok and msg==expected,msg)
    end
    fails(1,"number expected, got no value")
    fails(1,"number expected, got nil",nil)
    fails(1,"number expected, got table",{})
    fails(1,"number has no integer representation",1.5)
    fails(2,"number expected, got table",co,{})
    fails(3,"string expected, got table",co,nil,{})
    fails(3,"string expected, got table",co,999,{})
    fails(2,"invalid option '>'",999,">")
    fails(2,"invalid option '>'",{},">")
    fails(2,"invalid option '>'",print,">f")
    fails(2,"invalid option",1,7)
    fails(2,"invalid option",print,7)
    fails(2,"invalid option",print,"?")
    fails(2,"invalid option",print,"f>")
    assert(debug.getinfo(999,"?")==nil)
    assert(debug.getinfo(co,999,"?")==nil)
    assert(debug.getinfo(999,7)==nil)
    assert(debug.getinfo(print,"f\0>").func==print)
    assert(debug.getinfo(0,nil).func==debug.getinfo)
    assert(debug.getinfo(-1)==nil)
    assert(debug.getinfo(2^32,"S").what=="C")
end
check()
assert(load(string.dump(check)))()
assert(load(string.dump(check,true)))()

local probe=assert(load([[local t={["a\255"]=debug.getinfo} return t["a\255"]({})]],"=chunk\254"))
for _,f in ipairs({probe,assert(load(string.dump(probe)))}) do
    local ok,msg=pcall(f)
    assert(not ok and msg=="chunk\254:1: bad argument #1 to 'a\255' (number expected, got table)",msg)
end

-- luaL_typeerror reads __name as a C string even when both the type
-- and the selected function label contain non-UTF-8 bytes.
local function custom()
    local t=setmetatable({},{__name="x\255y\0z"})
    local m={["a\254"]=table.move}
    local function fails(detail,f,...)
        local ok,msg=pcall(f,...)
        assert(not ok and msg:sub(-#detail)==detail,msg)
    end
    fails("bad argument #2 to 'table.move' (number expected, got x\255y)",table.move,{},t)
    fails("bad argument #2 to 'a\254' (number expected, got x\255y)",function() return m["a\254"]({},t) end)
    fails("bad argument #1 to 'debug.getinfo' (number expected, got x\255y)",debug.getinfo,t)
    fails("bad argument #1 to 'io.open' (string expected, got x\255y)",io.open,t)
end
custom()
assert(load(string.dump(custom)))()
assert(load(string.dump(custom,true)))()

-- The optional integer is checked before the target. Missing values,
-- explicit nil and absent uservalue slots have distinct results.
local function uservalues()
    local function fails(f,name,n,detail,...)
        local ok,msg=pcall(f,...)
        assert(not ok and msg=="bad argument #"..n.." to 'debug."..name.."' ("..detail..")",msg)
    end
    local get,set=debug.getuservalue,debug.setuservalue
    assert(get()==nil and get(io.stdout,nil)==nil)
    assert(select('#',get(io.stdout,0))==1 and select('#',set(io.stdout,nil,0))==1)
    fails(get,"getuservalue",2,"number expected, got boolean",{},false)
    fails(get,"getuservalue",2,"number has no integer representation",nil,1.5)
    fails(get,"getuservalue",2,"number expected, got table",io.stdout,{})
    fails(set,"setuservalue",1,"userdata expected, got no value")
    fails(set,"setuservalue",3,"number expected, got boolean",{},nil,false)
    fails(set,"setuservalue",1,"userdata expected, got boolean",false)
    fails(set,"setuservalue",2,"value expected",io.stdout)
    fails(debug.getmetatable,"getmetatable",1,"value expected")
    fails(debug.setmetatable,"setmetatable",2,"nil or table expected, got no value")
    fails(debug.setmetatable,"setmetatable",2,"nil or table expected, got boolean",{},true)
    fails(debug.setmetatable,"setmetatable",2,"nil or table expected, got number",{},1)
end
uservalues()
assert(load(string.dump(uservalues)))()
assert(load(string.dump(uservalues,true)))()
print("debug options ok")
