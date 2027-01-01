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
