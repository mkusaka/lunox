local retained
local function close_with(callback)
    return setmetatable({}, {__close = callback})
end

do
    local captured = "before"
    local resource <close> = close_with(function() captured = "closed" end)
    retained = function() return captured end
    goto outside
end
::outside::
local captured = "new slot"
assert(retained() == "closed" and captured == "new slot")

local token = {}
local ok, result = pcall(function()
    do
        local resource <close> = close_with(function() error(token, 0) end)
        goto unreachable
    end
    ::unreachable::
    error("goto resumed after a failed CLOSE")
end)
assert(not ok and result == token)

local trips, closed = 0, 0
::again::
do
    local resource <close> = close_with(function() closed = closed + 1 end)
    trips = trips + 1
    if trips < 3 then goto again end
end
assert(trips == 3 and closed == 3)

do
    do
        goto destination
        local skipped = true
        ::destination::
    end
    trips = trips + 1
end
::destination::
assert(trips == 4)

repeat
    local done = trips == 6
    trips = trips + 1
    if not done then goto continue end
    ::continue::
until done
assert(trips == 7)

local round, order, saved_outer, saved_inner = 0, ""
::back::
do
    local outer_value = round
    local outer <close> = close_with(function()
        order = order .. "o"
        outer_value = outer_value + 10
    end)
    do
        local inner_value = round
        local inner <close> = close_with(function()
            order = order .. "i"
            inner_value = inner_value + 20
        end)
        if round == 0 then
            saved_outer = function() return outer_value end
            saved_inner = function() return inner_value end
            round = 1
            goto back
        end
    end
end
assert(order == "ioio" and saved_outer() == 10 and saved_inner() == 20)

local exit_value, iterator_closed = 0, 0
local function next_index(_, i) return i + 1 end
for i in next_index, nil, 0, close_with(function() iterator_closed = iterator_closed + 1 end) do
    if i == 2 then
        exit_value = i
        goto after_iterator
    end
end
::after_iterator::
assert(exit_value == 2 and iterator_closed == 1)

local counted_closed = 0
for i = 1, 3 do
    local resource <close> = close_with(function() counted_closed = counted_closed + i end)
    if i == 2 then goto after_counted end
end
::after_counted::
assert(counted_closed == 3)

local repeats, tests, repeat_closed = 0, 0, 0
local function tested() tests = tests + 1; return false end
repeat
    local resource <close> = close_with(function() repeat_closed = repeat_closed + 1 end)
    repeats = repeats + 1
    if repeats == 2 then goto after_repeat end
until tested()
::after_repeat::
assert(repeats == 2 and tests == 1 and repeat_closed == 2)

local function skip_to_return()
    goto last
    local skipped = error("ran skipped initializer")
    ::last::
end
assert(select('#', skip_to_return()) == 0)
local main = assert(load('goto last; local skipped = error("ran skipped initializer"); ::last::'))
assert(select('#', main()) == 0)

local function separate_edges(named)
    local closed = 0
    while true do
        local resource <close> = close_with(function() closed = closed + 1 end)
        if named then goto outside_loop end
        break
    end
    assert(not named)
    ::outside_loop::
    return closed
end
assert(separate_edges(true) == 1 and separate_edges(false) == 1)

local condition_closed = 0
repeat
    local captured = 42
    local function read() return captured end
    do
        local resource <close> = close_with(function() condition_closed = condition_closed + 1 end)
        goto condition
    end
    error("did not jump to the repeat condition")
    ::condition::
until read() == 42 and condition_closed == 1

local check = assert
do
    global lunox_goto_frontier_value = 17
    do goto read_global end
    ::read_global::
    check(lunox_goto_frontier_value == 17)
end
