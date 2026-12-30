local mt={__close=function(s,e) result=s.tag end}
local capture
local function f(mode)
    local first <close> = setmetatable({tag='old'},mt)
    capture=function() return first end
    local second <close> = setmetatable({}, {__close=function()
        debug.setupvalue(capture,1,setmetatable({tag='new'},mt))
        collectgarbage()
    end})
    if mode=='pause' then coroutine.yield('pause') end
    error('bad',0)
end
local function go()
    result=nil
    local ok,e=pcall(f)
    assert(not ok and e=='bad' and result=='old' and capture().tag=='new')
    result=nil
    ok,e=xpcall(f,function(e)
        debug.setupvalue(capture,1,setmetatable({tag='handler'},mt))
        return 'changed'
    end)
    assert(not ok and e=='changed' and result=='handler' and capture().tag=='new')
end
go()
coroutine.wrap(go)()
for _,mode in ipairs{'pause','fail'} do
    result=nil
    local c=coroutine.create(f)
    local ok,e=coroutine.resume(c,mode)
    if mode=='pause' then assert(ok and e=='pause') else assert(not ok and e=='bad') end
    ok,e=coroutine.close(c)
    if mode=='pause' then assert(ok) else assert(not ok and e=='bad') end
    assert(result=='old' and capture().tag=='new')
end
