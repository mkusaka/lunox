-- Warm the call stack before measuring a closed upvalue and a parked thread.
local collect=collectgarbage
collect("stop")
local function counts()
    collect("collect")
    return collect("count")*1024
end
local function make() return string.rep("s",64) end
local function capture(x)
    return function(v,replace)
        if replace then x=v end
        return x
    end
end
local f=capture(nil)
local function closed(measure)
    f(nil,true)
    local base=counts()
    f(make(),true)
    local live=counts()
    f(nil,true)
    local done=counts()
    if measure then assert(live-base==97 and live-done==97) end
end
closed(false)
closed(true)
local co=coroutine.create(function()
    local x
    while true do
        x=coroutine.yield()
    end
end)
local function checkparked()
    assert(coroutine.resume(co))
    local base=counts()
    assert(coroutine.resume(co,make()))
    local live=counts()
    assert(coroutine.resume(co))
    local done=counts()
    assert(live-base==97 and live-done==97)
end
checkparked()
checkparked()
