local calls=0
local function reader()
    calls=calls+1
    local eof=setmetatable({}, {__call=function() return nil end})
    assert(debug.setlocal(2,1,eof)=="(C temporary)")
    assert(debug.setlocal(2,2,"=ignored"))
    assert(debug.setlocal(2,3,"b"))
    assert(debug.setlocal(2,4,{marker=42})=="(C temporary)")
    collectgarbage("collect")
    assert(calls==1)
    return "return marker"
end
local f=assert(load(reader,"=reader","t",{marker=24}))
assert(f()==42 and calls==1)
assert(debug.getinfo(f,"S").source=="=reader")
