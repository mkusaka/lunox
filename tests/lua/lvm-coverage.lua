-- Compile with variable operands, integer and float constants, and
-- immediate constants on either side. Exercise each fast path and its
-- metamethod fallback without relying on opcode equality between ports.
local symbols = {"+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>", "<", "<=", ">", ">="}
local tags = {"add", "sub", "mul", "mod", "pow", "div", "idiv", "band", "bor", "bxor", "shl", "shr", "lt", "le", "lt", "le"}
local meta = {}
for _, tag in ipairs(tags) do
    meta["__" .. tag] = function(a, b)
        return type(a) == "table" and 17 or 18
    end
end
meta.__bnot = function() return 19 end
local object = setmetatable({}, meta)
local operands = {4, 4.0, 4.25, object}
local function compile(expr)
    return assert(load("local a, b = ...; return " .. expr, "=vm"))
end
debug.sethook(function() end, "", 10000)
for i, op in ipairs(symbols) do
    local bitwise = i >= 8 and i <= 12
    local limit = bitwise and 2 or 3
    for _, form in ipairs {"a %s b", "a %s 2", "a %s 2.0", "2 %s a", "2.0 %s a", "a %s 129"} do
        local f = compile(form:format(op))
        for a = 1, #operands do
            if a <= limit or a == 4 then
                for b = 1, #operands do
                    if b <= limit or b == 4 then print(pcall(f, operands[a], operands[b])) end
                end
            end
        end
    end
end
for _, op in ipairs {"&", "|", "~", "<<", ">>"} do
    local f = compile("a " .. op .. " b")
    print(pcall(f, 1.5, 1))
    print(pcall(f, 1, 1.5))
end
print(compile("a ^ b")(4.0, 2.0))
local shift = compile("a << b, a >> b, 2 << b, a << 64, a >> 64")
print(2 << -64, 2 << 64, 2 >> -64, 2 >> 64)
for _, n in ipairs {math.mininteger, -65, -64, -63, -1, 0, 63, 64, 65, math.maxinteger} do
    print(shift(3, n))
end
local unary = compile("~a")
for _, x in ipairs {4, 4.0, 4.25, object} do print(pcall(unary, x)) end

local mod = compile("a % b")
for _, a in ipairs {-5.0, 5.0, -4.0, 4.0} do
    for _, b in ipairs {-2.0, 2.0, -math.huge, math.huge, 0.0} do
        local x = mod(a, b)
        print(x == x and string.pack(">d", x):byte(1) or "nan", x == x and x or "nan")
    end
end
print(pcall(mod, 1, 0))
local join = compile("a .. b")
print(join(42, ""), join("abc", ""), join("x", "y"))
print(math.abs("3"), math.abs("3.0"))

local loop = assert(load("local a,b,c=...; for i=a,b,c do return i end; return 'skip'", "=limit"))
for _, last in ipairs {math.huge, -math.huge, 0/0, (" "):rep(60) .. "3.0", "3", "1e500", "?"} do
    print(pcall(loop, 0, last, 1))
    print(pcall(loop, 0, last, -1))
end

local strings = {"a", "a\0", "a\0x", "a\0xy", "a\0\0", "b", ("a"):rep(50)}
local order = compile("a < b, a <= b, a == b")
for _, a in ipairs(strings) do
    for _, b in ipairs(strings) do print(order(a, b)) end
end
print(order(2.0, 2.0), order(2, 2), order("a", object))
local eqi = compile("a == 4")
print(eqi(4.0), eqi(object))

local eq = compile("a == b, rawequal(a, b)")
local key = 1
local function a() return key end
local other = 2
local function b() return other end
print(eq(debug.upvalueid(a, 1), debug.upvalueid(a, 1)))
print(eq(debug.upvalueid(a, 1), debug.upvalueid(b, 1)))
local u, v = io.stdout, io.stderr
local original = debug.getmetatable(u)
for _, tm in ipairs {false, {unrelated = true}, {__eq = function() end}, {__eq = function() return true end}} do
    debug.setmetatable(u, nil)
    debug.setmetatable(v, tm or nil)
    print(eq(u, u))
    print(eq(v, u))
    print(eq(u, v))
    print(eq(v, u), eq(u, v))
end
debug.setmetatable(u, {__eq = function() return true end})
debug.setmetatable(v, {__eq = function() return false end})
print(eq(u, v))
print(eq(v, u))
debug.setmetatable(u, original)
debug.setmetatable(v, original)
for _, tm in ipairs {{unrelated = true}, {__eq = function() end}, {__eq = function() return false end}} do
    local left, right = setmetatable({}, tm), setmetatable({}, {unrelated = true})
    print(eq(left, right))
    print(eq(left, right), eq(right, left))
end

local length = compile("#a")
local plain = setmetatable({1, 2}, {})
print(length(plain), length(plain))
print(pcall(length, 42))
debug.setmetatable(0, {__len = function() return 42 end})
print(length(0))
debug.setmetatable(0, nil)

local get = compile("a[b], a[1]")
local set = assert(load("local a,b,v=...; a[b]=v; a[1]=v; return a[b]", "=index"))
local target = {3, [256] = 4, field = 5}
local proxy = setmetatable({}, {__index = target, __newindex = target})
for _, k in ipairs {1, 256, 1.0, "field", object} do
    print(get(proxy, k))
    print(set(proxy, k, 17))
end
collectgarbage("generational")
collectgarbage("collect")
set(proxy, 256, target)
print(target[256] == target)
local fresh = {}
set(proxy, 256, fresh)
print(target[256] == fresh)
local invalid = setmetatable({}, {__index = false, __newindex = false})
print(pcall(get, invalid, 1))
print(pcall(set, invalid, 1, 2))
for _, source in ipairs {"return field", "field = 42"} do
    for _, env in ipairs {invalid, false} do
        print(pcall(assert(load(source, "=index", "t", env))))
    end
end
debug.setmetatable(0, {__index = {}})
print(pcall(set, 42, 1, 2))
debug.setmetatable(0, {__newindex = {}})
print(pcall(get, 42, 1))
debug.setmetatable(0, nil)
print(pcall(compile("a[1]"), false))
local raw = assert(load("local a,b,v=...; a[b]=v; return a[b]", "=index"))
print(raw({3}, 1, 4), raw({}, "field", 5))
print(pcall(raw, false, "field", 5))
local array = {nil, 3}
setmetatable(array, {__newindex = function(t, k, v) rawset(t, k, v) end})
print(raw(array, 2, 4), raw(array, 1, 5))
local fixed = assert(load("local a=...; a[1]=42; return a[1]", "=index"))
print(fixed({1}), fixed({[1] = 1}), pcall(fixed, false))
assert(load("global fresh = 42", "=global", "t", {}))()
do local guard <close> = nil end
debug.sethook()
print(compile("a ^ 2, a ~ 2, ~a")(4))

local function resume_all(f)
    local thread = coroutine.create(f)
    print(coroutine.resume(thread))
    print(coroutine.resume(thread, "resumed"))
end
local concat = setmetatable({}, {__concat = function() return coroutine.yield("concat") end})
resume_all(function() return "x" .. concat end)
local close = setmetatable({}, {__close = function() coroutine.yield("close") end})
resume_all(function()
    do local resource <close> = close end
    return 42
end)
