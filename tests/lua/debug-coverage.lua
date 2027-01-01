local co = coroutine.create(assert(load("coroutine.yield()\nreturn 2", "=debug-lines")))
assert(coroutine.resume(co))
local lines = debug.getinfo(co, 1, "L").activelines
print(lines[1], lines[2], lines[3])
print(pcall(debug.getlocal, co, 99, 1))

local function make(n)
    return function() return n end
end
local a, b = make(1), make(2)
print(type(debug.upvalueid(a, 1)), debug.upvalueid(a, 99), debug.upvalueid(a, 1) == debug.upvalueid(b, 1))
print(pcall(debug.upvaluejoin, a, 99, b, 1))
local iter = string.gmatch("a", ".")
print(type(debug.upvalueid(iter, 1)))
print(pcall(debug.upvaluejoin, iter, 1, a, 1))
print(pcall(debug.upvaluejoin, a, 1, iter, 1))
debug.upvaluejoin(a, 1, b, 1)
print(a(), debug.upvalueid(a, 1) == debug.upvalueid(b, 1))

local file = assert(io.tmpfile())
print(debug.getuservalue(file, 1), debug.setuservalue(file, {}, 1))
assert(file:close())
debug.debug() -- EOF immediately after the input chunk.
