local factory = assert(load("return function() coroutine.yield('paused') end", "=traceback"))
local co = coroutine.create(factory())
assert(coroutine.resume(co))
local yield = coroutine.yield
coroutine.yield = nil
package.loaded[false] = true
print(debug.traceback(co))
package.loaded[false] = nil
coroutine.yield = yield
local tail = coroutine.create(assert(load(
    "local function inner() coroutine.yield() end; return inner()", "=tail-traceback")))
assert(coroutine.resume(tail))
print(debug.traceback(tail))

local dead = coroutine.create(function() end)
assert(coroutine.resume(dead))
print(debug.traceback(dead, "short"))
print(debug.traceback(dead, ("message-"):rep(128)))

local value = 1
local function slot() return value end
print(pcall(math.sin, debug.upvalueid(slot, 1)))
print(math.atan(1), math.atan(0, -1))
print(pcall(table.concat, setmetatable({}, {__len = function() return 1.5 end})))

local file = assert(io.tmpfile())
local metatable = debug.getmetatable(file)
print(io.type(false))
print(pcall(file.read, false))
debug.setmetatable(file, nil)
print(io.type(file))
debug.setmetatable(file, {})
print(io.type(file))
debug.setmetatable(file, metatable)
print(file:seek("set", -1))
file:close()

local name = "lauxlib-bom.lua"
local function write(source)
    local handle = assert(io.open(name, "w"))
    assert(handle:write(source))
    assert(handle:close())
end
write("\239\187\191#!lua\nreturn 42")
print(assert(loadfile(name))())
local block = "return 43 --"
write(block .. (" "):rep(8192 - #block))
print(assert(loadfile(name))())
write("\239\187return 42")
local _, why = loadfile(name)
print(why)
write("\239return 42")
_, why = loadfile(name)
print(why)

warn("@on")
warn("@not-a-control")
warn("warning text")
warn("@off")
