local function constants(flag)
    local yes <const> = true
    local no <const> = false
    local hole <const> = nil
    local fraction <const> = 1.5
    local copy <const> = fraction
    local integer <const> = 5
    local guarded <const> = flag and 3
    return yes, no, hole, copy, guarded, (flag and 2) + integer
end
print(constants(true))

local function first_jump()
    goto done
    ::done::
    return 42
end
print(first_jump())

local function named(..._ENV)
    global function marker() return 42 end
    return marker()
end
print(named())

local function operands(a)
    return a - 128, 8 << a, a >> 128, 2.5 * a, a[1]
end
local obj = setmetatable({42}, {
    __sub = function(a, b) return b end,
    __shl = function(a, b) return a end,
    __shr = function(a, b) return b end,
    __mul = function(a, b) return a end,
})
print(operands(obj))

for _, expr in ipairs {"1.5 & 1", "1 & 1.5", "2 // 0", "2 / 0.0"} do
    print(pcall(assert(load("return " .. expr, "=code"))))
end

local function expressions(t, x)
    local y
    y = x
    t.answer = y
    t[true] = x
    return "value" == t.name, t[x and "answer"], t[x > 0], not (x == 1),
        ("a" .. "b") .. "c", x << 128, 129 << x, x >> x,
        (x and 0.5) + 1, (x and "a") .. "b", t[(x and 1)], -(x and 2),
        1 + (x and 2), x - (x and 128), x >> (x and 2), x >> 129, x + 129,
        (x and 2) == 2, (x and 2) .. "b", (x and 2) << x, x | (x and 2),
        (x and 2) * (x and 2), 1.5 * (x and 2), t:method(), (t or {}):method()
end
print(expressions({name = "value", [1] = 42, method = function() return 42 end}, 0))

local list = assert(load("return {" .. ("1,"):rep(1050) .. "42}"))()
print(#list, list[1051])

-- Force constants past both the R/K operand and the LOADK index limits.
local code = {"local call, x = ...; if call then "}
for i = 1, 131072 do code[#code + 1] = ("call'%d';"):format(i) end
code[#code + 1] = "end; global answer = 500000; return answer + x, 500001 + x, 500002 & x"
local f = assert(load(table.concat(code), "=constants", "t", {}))
print(f(nil, 42))
