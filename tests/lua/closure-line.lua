local chunk = assert(load('return function(a, ...)\n\nreturn a end', '=closure-line'))
local active = debug.getinfo(chunk, 'L').activelines
print(active[1], active[2], active[3], chunk()(42))
