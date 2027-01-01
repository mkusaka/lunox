assert(load([[
local function fixed(first, second) return first, second end
local function variadic(first, ...) return first, ... end
local seen = {}
debug.sethook(function(event)
  local info = debug.getinfo(2, 'fr')
  if info.func == fixed or info.func == variadic then
    local name, value = debug.getlocal(2, info.ftransfer)
    seen[#seen + 1] = table.concat({event, info.ntransfer, name, value}, ':')
  end
end, 'c')
fixed('fixed')
variadic('variadic', 'extra')
debug.sethook()
print(table.concat(seen, ','))
]], '=debug-transfer'))()
