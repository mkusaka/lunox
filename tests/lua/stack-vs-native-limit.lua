local source = [[collectgarbage('stop')
local meta = setmetatable({}, {__add = function() return 42 end})
local reached, failure = 0, nil
local function dive()
  reached = reached + 1
  if reached < 0 then local PADDING end
  if reached == 197 then return meta + 1 end
  local ok, why = pcall(dive)
  if not ok and not failure then failure = why end
end
local co = coroutine.create(function(...args) dive(); return args.n end)
print(coroutine.resume(co, table.unpack({}, 1, 999345)))
print(reached, failure)]]
-- Force a wide frame without changing the recursive call's live window.
local names = {}
for i = 1, 60 do names[i] = 'p' .. i end
assert(load((source:gsub('PADDING', table.concat(names, ','))), '=depth'))()
