assert(load([[
  local function reader() error('reader failed', 0) end
  local function test(...)
    local ok, value, reason = pcall(load, ...)
    print(ok, value, reason)
  end
  test('return 1', {})
  test(reader, '=reader', {})
  test('return 1', '=mode', 23)
  test(reader, '=reader')
  test(function() return false end, '=reader')
  test(function() return '\27end' end, '=reader', 't')
]], '=vm-load'))()
