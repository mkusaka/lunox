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
