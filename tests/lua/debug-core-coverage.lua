local f = assert(load("local a=1\n" .. string.rep("\n", 150) .. "return a", "=line-span"))
local info = debug.getinfo(f, "SLt")
print(info.activelines[1], info.activelines[151], info.activelines[152], info.istailcall)
local variadic = assert(load("return function(...) return ... end", "=lines vararg"))()
print(debug.getinfo(variadic, "L").activelines[1])
print(next(debug.getinfo(assert(load(string.dump(f, true))), "L").activelines) == nil)
print(debug.getinfo(print, "L").activelines)

local function metaname()
    local info = debug.getinfo(1, "n")
    print(info.name, info.namewhat)
    return true
end
local mt = {__newindex = metaname, __concat = metaname, __eq = metaname, __lt = metaname, __le = metaname}
local a, b = setmetatable({}, mt), setmetatable({}, mt)
a[1] = 9
print(a .. b, a == b, a < b, a <= b)
local key = 1.5
local t = {[key] = metaname}
print(t[key]())

local observed
local function hook()
    local info = debug.getinfo(1, "n")
    observed = info.namewhat
end
debug.sethook(hook, "", 1)
local got = 42
debug.sethook()
print(observed, got)
setmetatable({}, {__gc = metaname})
collectgarbage()

local bad = assert(load("local value; return function() return value+1 end", "=upvalue"))()
print(pcall(bad))
print(pcall(assert(load("return name", "=bad environment", "t", false))))
local function locals(x)
    print(debug.getlocal(1, 0), debug.setlocal(1, 0, 2), x)
end
locals(1)
