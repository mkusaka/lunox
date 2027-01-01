collectgarbage('stop')
local work = assert(load('return function(...a) a.n = 1000001; return ... end', '=stack'))()
local handler = assert(load([[
  local visit = ...
  return function(...a) a.n = 1000001; return visit(...) end
]], '=handler'))(function(...args)
  collectgarbage('collect')
  return args.n
end)
print(xpcall(work, handler))
