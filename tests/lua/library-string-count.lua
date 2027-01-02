local gc, rep, setlocal = collectgarbage, string.rep, debug.setlocal
local width, size = 257, 290
local warmed, aliased = false, false
gc("stop")

local function count()
    gc("collect")
    return gc("count") * 1024
end

local function check(slot)
    local before = count()
    assert(setlocal(3, slot, false))
    local removed = count()
    assert(setlocal(3, slot, rep("y", width)))
    local replaced = count()
    assert(setlocal(3, slot, false))
    local after = count()
    if warmed then
        assert(before - removed == (aliased and 0 or size), before - removed)
        assert(replaced - removed == size, replaced - removed)
        assert(replaced - after == size, replaced - after)
    end
end

local pairable = setmetatable({}, {__pairs = function()
    check(2)
    return next, nil, nil
end})
local indexable = setmetatable({}, {__index = function()
    check(3)
    return false
end})
local ordered = setmetatable({}, {__lt = function()
    check(2)
    return false
end})
local iterator = ipairs({})

local function run()
    pairs(pairable, rep("x", width))
    iterator(indexable, 0, rep("x", width))
    math.min(ordered, rep("x", width))
    math.max(ordered, rep("x", width))

    local retained = rep("x", width)
    aliased = true
    pairs(pairable, retained)
    assert(#retained == width)
    aliased = false
end

run()
warmed = true
run()

warmed = false
local thread = coroutine.create(function()
    run()
    coroutine.yield()
    warmed = true
    run()
end)
assert(coroutine.resume(thread))
assert(coroutine.resume(thread))
