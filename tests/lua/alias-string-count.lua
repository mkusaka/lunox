local gc=collectgarbage
gc("stop")
local function measure()
    gc("collect")
    return gc("count")*1024
end
local function show(base,...)
    local current=measure()
    local x,y=...
    assert(x==y)
    return current-base
end
local function add()
    local text=string.rep("q",64)
    return text,text
end
for i=1,3 do
    local base=measure()
    local delta=show(base,add())
    if i > 1 then assert(delta==97,delta) end
end
local container={}
local function store(x)
    container[1]=x
    return x
end
for i=1,3 do
    container[1]=false
    local base=measure()
    local value=store(add())
    local live=measure()
    container[1]=false
    local solo=measure()
    value=nil
    local done=measure()
    if i > 1 then assert(live-base==97 and solo==live and done==base) end
end
