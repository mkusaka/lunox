local function fixed_and_extra(fixed, ...)
  print(fixed, select('#', ...), (...), select(256, ...))
end
fixed_and_extra('fixed', table.unpack({[256] = 7}, 1, 256))

local close = assert(load([[
  local mt = {__close = function() print('unexpected close') end}
  local resource <close> = setmetatable({}, mt)
  mt.__close = nil
]], '=removed-close'))
local ok, err = pcall(close)
print(ok, err)
