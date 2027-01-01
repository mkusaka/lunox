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
