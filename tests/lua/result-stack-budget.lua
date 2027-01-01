assert(load([[
  local text = ('x'):rep(1000000)
  local ok, value = pcall(string.byte, text, 1, -1)
  print(ok, value)
  print(pcall(string.byte, text, math.maxinteger, -1))
  print(string.byte(text, -2, -1))
  local proxy = setmetatable({}, {
    __len = function() print('length'); return 0 end,
    __index = function() error('index after stack refusal') end,
  })
  print(pcall(table.unpack, proxy, 1, 999999))
  print(table.unpack({10, 20, 30}, 2, 3))
]], '=result-stack'))()
