-- A named vararg stays in the hidden argument list until there is
-- an actual use of the table. Inner locals have independent slots.
local function inspect()
    local _, visible = debug.getlocal(2, 1)
    local _, arg = debug.getlocal(2, -1)
    assert(visible == nil and arg == 9)
    assert(debug.setlocal(2, -1, 41))
end

local function unrelated(...v)
    local function no_capture() return 7 end
    local other = function() return no_capture() end
    local t = {}
    t[1] = v[1]
    inspect()
    return t[1], other(), v[1], ...
end
local a, b, c, d = unrelated(9)
assert(a == 9 and b == 7 and c == 41 and d == 41)

local function shadow(...v)
    local original = v[1]
    do
        local v = {v[1] + 1}
        local function inner() return v[1] end
        assert(inner() == 10 and v[1] == 10)
        v[1] = 7
        assert(v[1] == 7)
    end
    inspect()
    return original, v[1], ...
end
local e, f, g = shadow(9)
assert(e == 9 and f == 41 and g == 41)

local function captured(...v)
    local function outer()
        return function() return v[1] end
    end
    local _, t = debug.getlocal(1, 1)
    assert(type(t) == "table" and debug.getlocal(1, -1) == nil)
    t[1] = 33
    return outer()(), ...
end
local h, i = captured(9)
assert(h == 33 and i == 33)

local function written(...v)
    v[1] = 52
    assert(debug.getlocal(1, -1) == nil)
    return v[1], ...
end
local j, k = written(9)
assert(j == 52 and k == 52)

-- A captured parameter and ... see the same replacement. Neither the
-- discarded table nor its former payload belongs to the caller anymore.
local function acquire(...v)
    local weak = setmetatable({v, v[1]}, {__mode="v"})
    local function read() return v end
    local function edit()
        assert(debug.setlocal(2, 1, {{code=57}, n=1}))
    end
    edit()
    collectgarbage()
    collectgarbage()
    assert(weak[1] == nil and weak[2] == nil and read() == v)
    return read, (...)
end
local get, result = acquire({code=91})
collectgarbage()
assert(get()[1] == result and result.code == 57)
local previous = setmetatable({get()[1]}, {__mode="v"})
result = nil
collectgarbage()
assert(previous[1] ~= nil)
get = nil
collectgarbage()
collectgarbage()
assert(previous[1] == nil)

-- Implicit globals read the lexical _ENV parameter. A pure lookup
-- uses hidden varargs, including when the key is supplied implicitly.
local function inspect_env(real)
    local label, v = debug.getlocal(2, 1)
    local neg = debug.getlocal(2, -1)
    if real then
        assert(type(v) == "table" and neg == nil)
    else
        assert(v == nil and neg ~= nil)
    end
    return label
end
local function identity()
    local info = debug.getinfo(1, "n")
    return info.name, info.namewhat
end
local function implicit(..._ENV)
    local label = inspect_env(false)
    local name, kind = _ENV[1]()
    return n, _ENV.n, _ENV._ENV, _ENV[2], name, kind, label
end
local count, explicit, nested, number, name, kind, label = implicit(identity, 71)
assert(count == 2 and explicit == 2 and nested == nil and number == 71)
assert(name == "?" and kind == (label == "_ENV" and "global" or "field"))

local function assign(..._ENV)
    n = 1
    inspect_env(true)
    return n, ...
end
local a, b, c = assign(13, 14)
assert(a == 1 and b == 13 and c == nil)

local function capture(..._ENV)
    local function inner() return n end
    inspect_env(true)
    return inner
end
local read = capture(1, 2, 3)
collectgarbage()
assert(read() == 3)

local mt = {__index = {fallback=23}}
local set = setmetatable
local function alias(..._ENV)
    local saved = _ENV
    inspect_env(true)
    set(saved, mt)
    return fallback, saved[1]
end
local x, y = alias(19)
assert(x == 23 and y == 19)

local function shadow_env(..._ENV)
    inspect_env(false)
    local before = n
    do
        local _ENV = {n=31, [1]=13}
        before = before + n + _ENV[1]
    end
    return before, n
end
local prior, after = shadow_env(6, 7)
assert(prior == 46 and after == 2)

local function missing(..._ENV) return unknown() end
local ok, message = pcall(missing, 1)
assert(not ok and message:find("attempt to call a nil value", 1, true))
local loaded = assert(load([[
return function(..._ENV)
    local first = _ENV[1]
    local count = n
    return first, count
end
]], "=env-lines"))()
local lines = {}
debug.sethook(function(event, line)
    if debug.getinfo(2, "f").func == loaded then
        lines[#lines+1] = event..(line or "")
    end
end, "clr")
local first, total = loaded(71, 72)
debug.sethook()
assert(first == 71 and total == 2)
assert(table.concat(lines, ",") == "call,line2,line3,line4,return")
local readonly, why = load("return function(..._ENV) _ENV={} end")
assert(not readonly and why:find("attempt to assign to const variable '_ENV'", 1, true))

-- Only normalized integral keys are argument positions. The raw byte
-- string "n" is a separate count key, including after concatenation.
local function choose()
    assert(debug.setlocal(2, -1, 63))
    return 1.0
end
local function key_types(...v)
    local _, first = debug.getlocal(1, -1)
    assert(first == 15 and v[1] == first and v[1.0] == first and v[2.0] == 22)
    assert(v.n == 2 and v["" .. "n"] == 2 and v[string.char(110)] == 2)
    assert(v["n\0"] == nil and v["\0n"] == nil and v["\255"] == nil)
    assert(v[0] == nil and v[-0.0] == nil and v[-1] == nil and v[3] == nil)
    assert(v[1.5] == nil and v["1"] == nil and v["1.0"] == nil)
    assert(v[nil] == nil and v[false] == nil and v[{}] == nil)
    assert(v[math.mininteger] == nil and v[math.maxinteger] == nil)
    assert(v[0x1p63] == nil and v[-0x1p63] == nil and v[0x1p53] == nil)
    assert(v[0/0] == nil and v[math.huge] == nil and v[-math.huge] == nil)
    return v[choose()], v[1], ...
end
local changed, again, left, right = key_types(15, 22)
assert(changed == 63 and again == 63 and left == 63 and right == 22)
