local chunk = assert(load('return function(a, ...)\n\nreturn a end', '=closure-line'))
local active = debug.getinfo(chunk, 'L').activelines
print(active[1], active[2], active[3], chunk()(42))

local declaration = assert(load([[
_ENV = 1
global function f()
  return 1
end
]], '=closure-store'))
print(pcall(declaration))
