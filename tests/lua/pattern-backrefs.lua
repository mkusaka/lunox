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
