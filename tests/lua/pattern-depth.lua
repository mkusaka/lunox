-- Lua counts active calls to match, including the initial call.
local function limit(s,p)
    local ok,err=pcall(string.match,s,"^"..p)
    assert(not ok and err:find("pattern too complex",1,true),err)
end
local function accepts(s,p)
    assert(string.match(s,"^"..p)~=nil)
end
local a=string.rep("a",240)
local ab=string.rep("ab",240)
for _,item in ipairs{"a?","a-","a+b","a*b"} do
    local s=#item==2 and a or ab
    accepts(s,string.rep(item,199))
    limit(s,string.rep(item,200))
end
-- Nonmatching optional items skip the suffix without a recursive call.
for _,item in ipairs{"x?","x-","x*"} do
    accepts(a,string.rep(item,300).."a")
end
-- Each position uses one call. A substring uses an opening and a close.
accepts(a,string.rep("()",32)..string.rep("a?",167))
limit(a,string.rep("()",32)..string.rep("a?",168))
accepts(a,"(x?)"..string.rep("a?",197))
limit(a,"(x?)"..string.rep("a?",198))
-- On failure '?' retries at its caller's depth. '*' keeps one level.
accepts("ab"..a,"a?ab"..string.rep("a?",199))
limit("ab"..a,"a*ab"..string.rep("a?",199))
