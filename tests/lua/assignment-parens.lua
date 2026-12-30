-- Parentheses preserve a literal key, but force an upvalue receiver
-- into a temporary. A local receiver can keep using its own register.
local k <const> = "x"
local t, b = {}, {}
local a = t
local function swap() t = b; return 42 end
local function reset() a.x, b.x, t = nil, nil, a end
local function captured()
    t[(("x"))] = swap()
    assert(a.x == nil and b.x == 42)
    reset()
    t[(k)] = swap()
    assert(a.x == nil and b.x == 42)
    reset()
    ;(t)[(k)] = swap()
    assert(a.x == 42 and b.x == nil)
    reset()
end
captured()
;(t)[("x")] = swap()
assert(a.x == nil and b.x == 42)
reset()
local ordinary = "x"
local function dynamic()
    -- Ordinary upvalue keys are loaded before the right side.
    t[(ordinary)] = swap()
    assert(a.x == 42 and b.x == nil)
end
dynamic()

-- A key which falls through to the right operand without emitting a
-- conditional jump retains its literal identity or its local register.
local function constant_keys()
    reset()
    t[true and k] = swap()
    assert(a.x == nil and b.x == 42)
    reset()
    t[false or "x"] = swap()
    assert(a.x == nil and b.x == 42)
    reset()
    t[(not 0) or k] = swap()
    assert(a.x == nil and b.x == 42)
    reset()
    t[1 + 2 and "x"] = swap()
    assert(a.x == nil and b.x == 42)
    reset()
    t[true and true and true and true and true and true and k] = swap()
    assert(a.x == nil and b.x == 42)
    reset()
    t["x" or "y"] = swap()
    assert(a.x == 42 and b.x == nil)
    reset()
    t[false and 2 or k] = swap()
    assert(a.x == 42 and b.x == nil)
end
constant_keys()

local function live_keys()
    local dst, key = {}, "x"
    local function change()
        key = "y"
        return 19
    end
    dst[true and key] = change()
    assert(dst.x == nil and dst.y == 19)
    dst[false or key], key = 20, "z"
    assert(dst.y == 20 and dst.z == nil and key == "z")
    local weak = setmetatable({}, {__mode = "v"})
    key = {}
    weak[1] = key
    local function release()
        key = "visible"
        collectgarbage()
        assert(weak[1] == nil)
        return 23
    end
    dst[true and key] = release()
    assert(dst.visible == 23)
end
live_keys()

local function local_receivers()
    local first, second = {x=1}, {x=2}
    local r = first
    local function change()
        r = second
        return 7
    end
    ;(true and r).x = change()
    assert(first.x == 1 and second.x == 7)
    r = first
    ;(false or r).x, r = 12, second
    assert(first.x == 12 and second.x == 7)
    r = first
    local function index()
        r = second
        return "x"
    end
    assert((nil or r)[index()] == 7)
    r = first
    ;(false and r or r).x = change()
    assert(first.x == 7)
    r = first
    local function captured_receiver()
        ;(true and r).x = index()
    end
    captured_receiver()
    assert(first.x == "x" and second.x == 7)
end
local_receivers()

local function local_operands()
    local n = 1
    local function replace() n = 11; return 5 end
    assert((true and n) + replace() == 16)
    n = 1
    assert((false or n) > replace())
    n = 1
    local t = {[nil or n] = replace()}
    assert(t[11] == 5 and t[1] == nil)
    n = 1
    assert((false and 3 or n) + replace() == 6)
    n = 1
    assert((true and n) .. replace() == "15")
end
local_operands()
