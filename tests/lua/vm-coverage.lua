-- Dynamic operands cover the register and constant arithmetic families.
local metatable = {}
local modes = {
    {"+", "add"}, {"-", "sub"}, {"*", "mul"}, {"%", "mod"}, {"^", "pow"},
    {"/", "div"}, {"//", "idiv"}, {"&", "band"}, {"|", "bor"}, {"~", "bxor"},
    {"<<", "shl"}, {">>", "shr"},
}
for _, mode in ipairs(modes) do
    local tag = mode[2]
    metatable["__" .. tag] = function() return tag end
end
local proxy = setmetatable({}, metatable)
local function arithmetic(op, rhs)
    return assert(load("return function(a,b) return a " .. op .. " " .. rhs .. " end", "=operand"))()
end
local function matrix()
    for i, mode in ipairs(modes) do
        local op = mode[1]
        local rr, rk = arithmetic(op, "b"), arithmetic(op, i < 3 and "4096" or "3")
        for _, pair in ipairs{{9, 2}, {9.0, 2}, {9, 2.0}, {9.0, 2.0}, {"9", 2}, {9, "2"},
                             {proxy, 2}, {2, proxy}} do
            print(i, pcall(rr, pair[1], pair[2]))
        end
        print(i, pcall(rk, 7))
        print(i, pcall(rk, 7.0))
        print(i, pcall(rk, proxy))
        if i <= 7 then
            local fraction = arithmetic(op, "2.5")
            print(i, pcall(fraction, 4))
            print(i, pcall(fraction, 4.0))
            print(i, pcall(fraction, proxy))
        end
    end
end
matrix()
-- Exercise the VM's traced dispatch without comparing hook counts.
debug.sethook(function() end, "", 32)
matrix()
debug.sethook()
local mod = arithmetic("%", "b")
print(pcall(mod, 1, 0))
print(math.sin(string.rep(" ", 80) .. "0"))
print(mod(5.5, -2.0), mod(-5.5, 2.0), mod(-5.5, -2.0), mod(-4.0, 2.0))
print((function(a) return ~a end)(1.0))
local function shift(a, b) return a << b, a >> b end
for _, i in ipairs{-128, -64, -1, 0, 1, 64, 128} do print(shift(1, i)) end
local shli = assert(load("return function(b) return 1 << b end", "=shift"))()
print(shli(2.0), shli(-64), shli(64))
print(pcall(shli, 3.5))
print(pcall(shli, proxy))

local function compare(a, b) return a < b, a <= b, a == b end
for _, pair in ipairs{{"a\0a", "a\0b"}, {"a", "a\0"}, {"a\0", "a"}, {"a\0b", "a\0b"},
                     {1, 1.0}, {1.0, 1}, {1.0, 2.0}, {1, 2}} do
    print(compare(pair[1], pair[2]))
end
local long = string.rep("q", 100)
print(compare(long, long .. "\0x"))
print(compare(long, "x"))
local le = assert(load("return function(a,b) return a<=b end", "=less-equal"))()
print(pcall(le, "a", false))
print(pcall(le, false, "a"))
local length = assert(load("return function(value) return #value end", "=length"))()
print(pcall(length, false))
local immediate = assert(load("return function(a) return a<7,a<=7,a>7,a>=7,a==7 end", "=compare"))()
print(immediate(7))
print(immediate(7.0))
print(pcall(immediate, nil))
local concat = assert(load("return function(a,b,c) return a..b..c end", "=concat"))()
print(concat("", "", 4), concat(5, "", ""))
print(pcall(concat, "", false, 1))
local left, right = {}, {}
setmetatable(right, {__eq = function(a,b) return rawequal(a, left) and rawequal(b, right) end})
print(left == right, rawequal(left, right))
local u, v = assert(io.tmpfile()), assert(io.tmpfile())
print(u == v, rawequal(u, v))
local mt = debug.getmetatable(v)
debug.setmetatable(v, {__eq = function(a,b) return rawequal(a, u) and rawequal(b, v) end})
print(u == u, u == v, rawequal(u, v))
debug.setmetatable(v, mt)
u:close()
v:close()
local held = {}
local coro = coroutine.create(function() end)
local oldmt = debug.getmetatable(coro)
debug.setmetatable(coro, {__len = function() return 17 end, __newindex = function(_, k, v) held[k] = v end})
coro.example = 18
print(#coro, held.example)
local shared = 3
local function a() return shared end
local function b() return shared end
local function c() return held end
print(debug.upvalueid(a, 1) == debug.upvalueid(b, 1), debug.upvalueid(a, 1) == debug.upvalueid(c, 1))
debug.setmetatable(coro, oldmt)

local values = setmetatable({}, {
    __index = function(_, key) return "missing:" .. key end,
    __newindex = function(t, key, value) rawset(t, key, value * 2) end,
})
local key = 2
print(values[key], values[3], values.field)
values[key], values[3], values.field = 2, 3, 4
print(values[key], values[3], values.field)
print(assert(load("local prior=absent; new=6; return prior,new", "=environment", "t", values))())
local backing = {[1] = "first", field = "field"}
local layered = setmetatable({}, {__index = backing, __newindex = backing})
local index = 1
print(layered[index], layered[1], layered.field)
layered[index], layered[1], layered.field = 8, 9, 10
print(backing[1], backing.field)
local keeper = {weak = false}
local weak = setmetatable({}, {__mode = "v"})
collectgarbage("generational")
collectgarbage()
collectgarbage()
local value = {}
weak[1] = value
keeper.weak = value
value = nil
collectgarbage("step")
print(type(keeper.weak), weak[1] == keeper.weak)

local function span(first, last, step)
    local count = 0
    for i = first, last, step do
        count = count + 1
        assert(count <= 1)
    end
    return count
end
print(span("1.0", "1.0", "1.0"))
print(span(math.maxinteger, "1e999", 1), span(math.mininteger, -math.huge, -1))
print(span(math.maxinteger, -math.huge, 1), span(math.mininteger, math.huge, -1))
local close = coroutine.create(function()
    local mt = {__close = function() coroutine.yield("closing block") end}
    do
        local x <close> = setmetatable({}, mt)
    end
    return "after block"
end)
print(coroutine.resume(close))
print(coroutine.resume(close))
