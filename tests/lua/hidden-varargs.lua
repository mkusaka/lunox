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
