for _, source in ipairs {
    "local resource <close> = {}",
    "for v in function() end, nil, nil, {} do end",
} do
    local invalid = assert(load(source, "=nonclosable"))
    print(pcall(invalid))
    print(pcall(assert(load(string.dump(invalid, true)))))
end

local function captures()
    local a = 1
    local function first() return a end
    local second
    do
        local b = 2
        second = function() return b end
    end
    return first() + second()
end
print(captures())

-- Both upvalues remain open when the suspended thread dies.
local weak = setmetatable({}, {__mode = "v"})
do
    local thread = coroutine.create(function()
        local a, b = 1, 2
        coroutine.yield(function() return a + b end)
    end)
    local ok, f = coroutine.resume(thread)
    assert(ok and f() == 3)
    weak[1], weak[2] = thread, f
end
collectgarbage("collect")
print(weak[1], weak[2])

local closed = 0
local object = setmetatable({}, {__close = function() closed = closed + 1 end})
local function descend(n)
    -- Enough live slots to cross the reference's 65535-slot delta limit
    -- without depending on the implementation's maximum frame count.
    local a, b, c, d, e, f, g, h, i, j, k, l, m = n
    local o, p, q, r, s, t, u, v, w, x, y, z
    if n > 0 then
        descend(n - 1)
    else
        local resource <close> = object
    end
    return a
end
print(descend(2800), closed)
