local function edited(...values)
    local saved = values
    assert(debug.setlocal(1, 1, {41, 42, n=2}))
    local a, b = ...
    do
        local values = "shadow"
        assert(values == "shadow" and (...) == 41)
    end
    return saved[1], values[1], a, b, ...
end
local a, b, c, d, e, f = edited(5, 6)
assert(a == 5 and b == 41 and c == 41 and d == 42 and e == 41 and f == 42)

local function suspended(...values)
    local saved = values
    coroutine.yield()
    return saved[1], values[1], ...
end
local co = coroutine.create(suspended)
assert(coroutine.resume(co, 7, 8))
assert(debug.setlocal(co, 1, 1, {21, 22, n=2}))
collectgarbage()
local ok, original, current, x, y = coroutine.resume(co)
assert(ok and original == 7 and current == 21 and x == 21 and y == 22)

local function malformed(replacement, ...values)
    local saved = values
    debug.setlocal(1, 2, replacement)
    return saved, ...
end
for _, replacement in ipairs({{}, {n=-1}, {n=0.5}, {n=2.0}, {n="2"}, {n=1073741824}, setmetatable({}, {__index={n=2}})}) do
    local success, message = pcall(malformed, replacement, 5)
    assert(not success and message:match("vararg table has no proper 'n'$"))
end

local function scalar(replacement, ...values)
    local saved = values
    debug.setlocal(1, 2, replacement)
    return saved[1], (...)
end
local first, second = scalar({33, n=1073741823}, 9)
assert(first == 9 and second == 33)
assert(not pcall(scalar, {n=1073741824}, 1))

local function weak(...values)
    local w = setmetatable({values}, {__mode="v"})
    debug.setlocal(1, 1, {n=1, 64})
    collectgarbage()
    collectgarbage()
    return w[1] == nil, values[1], ...
end
local released, visible, expanded = weak(5, 6)
assert(released and visible == 64 and expanded == 64)

-- A suspended named-arg frame must release both the replaced table
-- and values that used to be in its argument list.
local function wait(...values)
    local w = setmetatable({values, values[1]}, {__mode="v"})
    coroutine.yield(w)
    return values[1], ...
end
local function check_wait(fn)
    local co = coroutine.create(fn)
    local ok, w = coroutine.resume(co, {})
    assert(ok and w[1] and w[2])
    assert(debug.setlocal(co, 1, 1, {45, 46, n=2}))
    collectgarbage()
    collectgarbage()
    assert(w[1] == nil and w[2] == nil)
    local resumed, shown, a, b = coroutine.resume(co)
    assert(resumed and shown == 45 and a == 45 and b == 46)
end
check_wait(wait)

-- The call-hook replacement must survive until entry, but must not
-- remain a root after another replacement in the function body.
local function after_hook(...values)
    collectgarbage()
    assert(values[1] == 33 and (...) == 33)
    local w = setmetatable({values}, {__mode="v"})
    debug.setlocal(1, 1, {n=1, 64})
    collectgarbage()
    collectgarbage()
    return w[1] == nil, values[1], ...
end
debug.sethook(function()
    if debug.getinfo(2, "f").func == after_hook then
        assert(debug.setlocal(2, 1, {n=1, 33}))
        debug.sethook()
        collectgarbage()
    end
end, "c")
local released, visible, expanded = after_hook(5, 6)
assert(released and visible == 64 and expanded == 64)

-- A huge valid n must never cause an open expansion in a fixed list.
local function fixed(...values)
    values.n = 1073741823
    local a, b, c = ...
    assert(a == 31 and b == 32 and c == nil)
    a, b = 99, ...
    assert(a == 99 and b == 31)
    a = 77, ...
    assert(a == 77)
    values[1] = function() end
    for _ in ... do error("unexpected iteration") end
end
fixed(31, 32)

local function discarded(...values)
    values.n = -1
    local function first()
        error("prefix wins", 0)
    end
    local a = first(), ...
    return a
end
local ok, err = pcall(discarded, 1)
assert(not ok and err == "prefix wins")

local function zero(...values)
    values.n = -1
    local a = 3, ...
    return a
end
local valid, reason = pcall(zero, 1)
assert(not valid and reason:match("vararg table has no proper 'n'$"))

local effects = 0
local function during_prefix(...values)
    values.n = 0
    local function invalidate()
        effects = effects + 1
        values.n = false
        return 9
    end
    local x = invalidate(), ...
    return x
end
local passed, message = pcall(during_prefix, 1)
assert(not passed and effects == 1 and message:match("vararg table has no proper 'n'$"))

local function open(width, ...values)
    values.n = width
    return ...
end
for _, width in ipairs({1000000, 1000001, 1073741823}) do
    local success, failure = pcall(open, width, 1)
    assert(not success and failure:match("stack overflow$"))
end

-- Hidden varargs relocate the function. The abandoned function slot
-- and cleared parameters are still mutable through the caller. Its
-- last temporary and the callee's negative position share one cell.
local function relocated(a, b, ...)
    coroutine.yield()
    return a, b, ...
end
local function caller(...)
    local x, y, z = relocated(...)
    return x, y, z
end
local function check_prefix(f)
    local thread = coroutine.create(f)
    assert(coroutine.resume(thread, 11, 22, 33))
    local function read(i)
        local label, value = debug.getlocal(thread, 2, i)
        assert(label == "(temporary)")
        return value
    end
    assert(read(2) == relocated and read(3) == nil and read(4) == nil)
    assert(read(5) == 33 and debug.getlocal(thread, 2, 6) == nil)
    assert(debug.setlocal(thread, 2, 2, {42}) == "(temporary)")
    assert(debug.setlocal(thread, 2, 3, {43}) == "(temporary)")
    assert(debug.setlocal(thread, 2, 5, 44) == "(temporary)")
    collectgarbage()
    assert(read(2)[1] == 42 and read(3)[1] == 43)
    assert(select(2, debug.getlocal(thread, 1, -1)) == 44)
    assert(debug.setlocal(thread, 1, -1, 45) == "(vararg)")
    assert(read(5) == 45)
    local ok, x, y, z = coroutine.resume(thread)
    assert(ok and x == 11 and y == 22 and z == 45)
end
check_prefix(caller)
for _, strip in ipairs({false, true}) do
    local dumped = assert(load(string.dump(caller, strip)))
    assert(debug.setupvalue(dumped, 1, relocated))
    check_prefix(dumped)
end
