local trace = ""
local function mark(tag, value)
    trace = trace .. tag
    return value, "extra"
end
local function f() return mark("f", 2) end
local function g() return mark("g", 3) end
local x
x = f() + g()
assert(x == 5 and trace == "fg")
local t = {}
t[f()] = g()
assert(t[2] == 3 and trace == "fgfg")
local function args(a, b, c)
    assert(a == 2 and b == 3 and c == nil)
    return a + b
end
local init = args(f(), (g())) + 1
assert(init == 6 and trace == "fgfgfg")

if mark("i", false) then
    error("false branch")
elseif mark("j", true) then
    assert(trace == "fgfgfgij")
else
    error("skipped true branch")
end
local n = 0
while mark("w", n < 1) do
    n = n + 1
    assert(trace == "fgfgfgijw")
end
repeat
    n = n + 1
until mark("r", n >= 3)
for i = mark("a", 1), mark("b", 1), (mark("c", 1)) do
    assert(i == 1 and trace == "fgfgfgijwwrrabc")
end
print(trace)
