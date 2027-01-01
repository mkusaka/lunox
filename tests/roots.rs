use lunox::Lua;

// Each source below is the only thing that holds its object. It survives a
// collection through that source and is collected once the source is dropped.
// The lanes no script can set alone are in src/gc.rs.
const SOURCES: &[u8] = br#"
local function new(w) local o={} w[1]=o return o end
local function case(name,hold)
    local w=setmetatable({},{__mode="v"})
    local drop=hold(w)
    collectgarbage() collectgarbage()
    assert(w[1]~=nil,name.." lost")
    drop()
    collectgarbage() collectgarbage()
    assert(w[1]==nil,name.." kept")
end
case("table value",function(w) local t={k=new(w)} return function() t.k=nil end end)
case("table key",function(w)
    local t={[new(w)]=true}
    return function() t[next(t)]=nil end
end)
case("metatable",function(w)
    local t=setmetatable({},new(w))
    return function() setmetatable(t,nil) end
end)
case("ephemeron value",function(w)
    local key={}
    local t=setmetatable({[key]=new(w)},{__mode="k"})
    return function() key=nil assert(t) end
end)
case("upvalue",function(w)
    local function close(o) return function() return o end end
    local f=close(new(w))
    return function() f=nil end
end)
case("wrapped thread",function(w)
    local f=coroutine.wrap(function(o) coroutine.yield() return o end)
    f(new(w))
    return function() f=nil end
end)
case("new thread",function(w)
    local function close(o) return coroutine.create(function() return o end) end
    local co=close(new(w))
    return function() co=nil end
end)
case("suspended frame",function(w)
    local co=coroutine.create(function() local o=new(w) coroutine.yield() return o end)
    assert(coroutine.resume(co))
    return function() co=nil end
end)
case("failed frame",function(w)
    local co=coroutine.create(function() local o=new(w) error("stop") return o end)
    assert(not coroutine.resume(co))
    return function() coroutine.close(co) end
end)
case("global",function(w) G=new(w) return function() G=nil end end)
case("registry",function(w)
    debug.getregistry().probe=new(w)
    return function() debug.getregistry().probe=nil end
end)
case("primitive metatable",function(w)
    debug.setmetatable(0,new(w))
    return function() debug.setmetatable(0,nil) end
end)
case("hook",function(w)
    local function close(o) return function() return o end end
    debug.sethook(close(new(w)),"r")
    return function() debug.sethook() end
end)
local w=setmetatable({},{__mode="v"})
local function resumer()
    local o=new(w)
    local co=coroutine.wrap(function() collectgarbage() assert(w[1]~=nil,"resumer lost") end)
    co()
    return type(o)
end
resumer()
collectgarbage()
assert(w[1]==nil,"resumer kept")
w=setmetatable({},{__mode="v"})
local function extra(...) collectgarbage() assert(w[1]~=nil,"varargs lost") end
extra(new(w))
collectgarbage()
assert(w[1]==nil,"varargs kept")
"#;

#[test]
fn every_script_root_source_keeps_its_object_until_dropped() -> Result<(), String> {
    Lua::new().run(SOURCES)?;
    Ok(())
}
