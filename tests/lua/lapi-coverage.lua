print(rawlen("short"), rawlen(("long"):rep(20)))
print(pcall(coroutine.resume, false))

local file = io.stdout
local original = debug.getmetatable(file)
local x = 0
local function captured() return x end
local id = debug.upvalueid(captured, 1)
print(io.type(id), io.type(file))
for _, value in ipairs {id, file} do
    local a, b = string.format("%p", value), string.format("%p", value)
    print(a == b, a:match("^0x%x+$") ~= nil)
end

local make = assert(load("return function(value) return function() return value end end"))()
local receiver = make(42)
local older = {}
collectgarbage("generational")
collectgarbage("collect")
debug.setmetatable(file, {__name = "stream"})
print(debug.getmetatable(file).__name)
debug.setmetatable(file, original)
print(debug.setupvalue(receiver, 1, older), receiver() == older)
local younger = {}
print(debug.setupvalue(receiver, 1, younger), receiver() == younger)
local donor = make(43)
debug.upvaluejoin(receiver, 1, donor, 1)
collectgarbage("collect")
debug.upvaluejoin(receiver, 1, donor, 1)
print(receiver(), debug.upvalueid(receiver, 1) == debug.upvalueid(donor, 1))
print(debug.upvalueid(receiver, 0), debug.upvalueid(receiver, 2))

local callback = string.gmatch("abc", ".")
local label, subject = debug.getupvalue(callback, 1)
print(label, subject, debug.upvalueid(callback, 1) == debug.upvalueid(callback, 1))
print(debug.getupvalue(callback, 4), debug.upvalueid(callback, 4), debug.upvalueid(callback, 0),
    debug.upvalueid(print, 1))
print(debug.setupvalue(callback, 1, 42))

local backing = {1, 2, 3}
debug.setmetatable(0, {
    __index = backing,
    __newindex = function(_, k, v) backing[k] = v end,
    __len = function() return 3 end,
})
print(table.move(0, 1, 2, 2, 0), backing[2], backing[3])
debug.setmetatable(0, nil)
local array = setmetatable({nil, 21}, {__newindex = function(t, k, v) rawset(t, k, v) end})
print(table.move({43, 44}, 1, 2, 1, array) == array, array[1], array[2])
local aged = setmetatable({0, 0}, {})
collectgarbage("collect")
table.move({older, {}}, 1, 2, 1, aged)
print(aged[1] == older, type(aged[2]))

local hook_result
local function hook()
    debug.sethook()
    local ok, value = pcall(function() return 42 end)
    hook_result = ok and value
end
assert(load("debug.sethook(...)\nreturn 1", "=hook"))(hook, "l")
print(hook_result)

local name = "lapi-test-chunk.lua"
local f = assert(io.open(name, "w"))
f:write("return table.unpack({}, 1, 60)")
f:close()
print(select("#", dofile(name)))
print(select("#", pcall(function() return table.unpack({}, 1, 60) end)))
local searchers = package.searchers
package.searchers = {nil, searchers[2]}
print(pcall(require, "no-lapi-searcher"))
package.searchers = searchers

print(collectgarbage("incremental"), collectgarbage("incremental"))
print(collectgarbage("generational"), collectgarbage("generational"))
print(collectgarbage("param", "stepmul", -1))
collectgarbage("incremental")
collectgarbage("param", "stepsize", 0)
collectgarbage("stop")
local debt = {}
for i = 1, 4096 do rawset(debt, i, i) end
print(collectgarbage("step", math.maxinteger), debt[4096])
collectgarbage("restart")
local r = debug.getregistry()
local env = r[2]
local binary = string.dump(function() return _ENV end)
r[2] = false
local text_chunk = assert(load("return _ENV", "=registry"))
local binary_chunk = assert(load(binary, "=registry"))
local explicit = assert(load(binary, "=registry", "b", nil))
r[2] = env
print(text_chunk(), binary_chunk(), explicit())
local first = true
local streamed = assert(load(function()
    if first then first = false; return "return _ENV" end
    r[2] = false
end, "=registry-reader"))
r[2] = env
print(streamed())
