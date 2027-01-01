local function run(fail_at)
  local i = 0
  repeat
    i = i + 1
    local value = i
    local guard <close> = setmetatable({}, { __close = function()
      print('close', value)
      if fail_at == value then error('close ' .. value, 0) end
    end })
  until (function()
    print('test', value)
    return value == 2
  end)()
  print('after', i)
end

run(nil)
print(pcall(run, 1))
print(pcall(run, 2))

repeat
  local guard <close> = setmetatable({}, { __close = function() print('break close') end })
  do break end
until error('unreachable test')
