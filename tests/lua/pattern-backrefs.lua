-- A position capture is valid as a result or replacement. A pattern
-- backreference to it cannot match a byte sequence, even an empty one.
for _,subject in ipairs{"","a","aa","\0a"} do
    for _,pattern in ipairs{"()%1","(a*)()%2","a-()%1","^(())%2"} do
        assert(string.find(subject,pattern)==nil)
        assert(string.match(subject,pattern)==nil)
        assert(select("#",string.gmatch(subject,pattern)())==0)
        local text,n=string.gsub(subject,pattern,function() error("unexpected match") end)
        assert(text==subject and n==0)
    end
end
assert(string.match("aa","(a)%1")=="a")
assert(string.match("","(a*)%1")=="")
assert(string.gsub("x","()x","%1")=="1")
local function fails(fn,pattern,expected,...)
    local ok,err=pcall(fn,"abc",pattern,...)
    assert(not ok and err:find(expected,1,true),err)
end
for _,case in ipairs{
    {"%b","malformed pattern (missing arguments to '%b')"},
    {"%ba","malformed pattern (missing arguments to '%b')"},
    {"%f","missing '[' after '%f' in pattern"},
    {"%fx","missing '[' after '%f' in pattern"},
    {"(%1)","invalid capture index %1"},
    {"()%2","invalid capture index %2"},
} do
    local pattern,expected=case[1],case[2]
    fails(string.find,pattern,expected)
    fails(string.match,pattern,expected)
    fails(string.gsub,pattern,expected,"-")
    fails(function(s,p) return string.gmatch(s,p)() end,pattern,expected)
end

-- The iterator diagnoses malformed patterns on use. Its caller supplies
-- the location, including a Lua tail call, but a direct pcall has none.
local broken=string.gmatch("x","[")
local message="malformed pattern (missing ']')"
local ok,err=pcall(broken)
assert(not ok and err==message,err)
local invoke=assert(load("local iter=...\nreturn iter()","@iterator.lua"))
ok,err=pcall(invoke,broken)
assert(not ok and err=="iterator.lua:2: "..message,err)
local co=coroutine.create(function()
    assert(load("local iter=...\ncoroutine.yield(iter())","@yield.lua"))(broken)
end)
ok,err=coroutine.resume(co)
assert(not ok and err=="yield.lua:2: "..message,err)

-- A generic loop invokes its iterator implicitly, including through __call.
-- Neither the protected boundary nor an earlier call supplies its line.
for _,target in ipairs{broken,setmetatable({},{__call=broken})} do
    local loop=assert(load("local f=...\nfor x in\nf do end","@generic.lua"))
    ok,err=pcall(loop,target)
    assert(not ok and err=="generic.lua:3: "..message,err)
    ok,err=coroutine.resume(coroutine.create(loop),target)
    assert(not ok and err=="generic.lua:3: "..message,err)
end

-- A call inside the body changes the active site before the next iteration.
local loop=assert(load([[local f=...
for x in f do
    tostring(x)
end]],"@loop.lua"))
local function step(_,k)
    if k then error("stop",2) end
    return 1
end
ok,err=pcall(loop,step)
assert(not ok and err=="loop.lua:2: stop",err)
ok,err=coroutine.resume(coroutine.create(loop),step)
assert(not ok and err=="loop.lua:2: stop",err)
