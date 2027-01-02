local function guard(tag, fail)
  return setmetatable({}, { __close = function()
    print('close', tag)
    if fail then error(tag, 0) end
  end })
end

local function run(mode)
  local i = 0
  local readers = {}
  while i < 2 do
    i = i + 1
    local value = i
    readers[i] = function() return value end
    local outer <close> = guard('outer' .. i)
    if mode ~= 'normal' and i == 2 then
      local inner <close> = guard('inner' .. i, mode == 'fail')
      break
    end
  end
  print(readers[1](), readers[2]())
end

run('normal')
run('break')
print(pcall(run, 'fail'))
