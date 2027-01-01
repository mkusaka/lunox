assert(load([[
  for _, name in ipairs{'minormul', 'majorminor', 'minormajor', 'stepsize'} do
    local current = collectgarbage('param', name)
    collectgarbage('param', name, current)
    print(name, collectgarbage('param', name) == current)
  end
  for _, name in ipairs{'invalid', false} do
    local ok, why = pcall(collectgarbage, 'param', name)
    print(ok, why)
  end
  collectgarbage('incremental')
  collectgarbage('param', 'stepsize', 0)
  collectgarbage('param', 'stepmul', 0)
  collectgarbage('step', 4096)
  print(collectgarbage('isrunning'))
]], '=gc-coverage'))()
