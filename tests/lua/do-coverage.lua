print(pcall(coroutine.yield))
local finished = coroutine.create(function() return 1 end)
print(coroutine.resume(finished))
print(coroutine.resume(finished, "extra"))
local failed = coroutine.create(function() error("failed", 0) end)
print(coroutine.resume(failed))
print(coroutine.resume(failed, "extra"))

-- Yield in the return-time close; the return hook belongs after the close.
local target = assert(load([[
return function(closer)
    local x <close> = closer
    return 7, 8
end
]], "=close-return"))()
local closing = setmetatable({}, {
    __close = function() coroutine.yield("closing return") end,
})
local co = coroutine.create(target)
debug.sethook(co, function(event)
    if debug.getinfo(2, "f").func == target then print(event, "target") end
end, "r")
print(coroutine.resume(co, closing))
print(coroutine.resume(co))

-- The C-library continuation adapts all of __pairs' yielded results.
local t = setmetatable({}, {__pairs = function()
    coroutine.yield("pairs callback")
    return "iterator", "state", "control", "close"
end})
local producer = coroutine.create(function() return pairs(t) end)
print(coroutine.resume(producer))
print(coroutine.resume(producer))
print(load("return 1", "=text", "b"))
print(load(string.dump(function() return 1 end), "=binary", "t"))

local function chain(length)
    local callable = function(...) return select("#", ...) end
    for _ = 1, length do callable = setmetatable({}, {__call = callable}) end
    return callable
end
local tail = assert(load("return function(f) return f(42) end", "=tail call chain"))()
local call = assert(load("return function(f) local n=f(42); return n end", "=call chain"))()
local callable = chain(15)
print(call(callable), tail(callable))
print(pcall(call, chain(16)))
print(pcall(tail, chain(16)))
local function deeper(n)
    if n == 0 then return tail(callable) end
    local a = deeper(n-1)
    return a
end
for i = 1, 40 do assert(deeper(i) == 16) end
local path = os.tmpname()
local f = assert(io.open(path, "w"))
assert(f:write('coroutine.yield("file continuation"); return 1,2,3,4,5,6,7,8'))
assert(f:close())
local filethread = coroutine.create(function() return dofile(path) end)
print(coroutine.resume(filethread))
print(coroutine.resume(filethread))
assert(os.remove(path))
