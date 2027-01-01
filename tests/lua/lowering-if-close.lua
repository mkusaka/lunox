local function closer(tag)
  return setmetatable({}, { __close = function()
    print('close', tag)
    if tag == 'failed' then error(tag, 0) end
  end })
end

local function test(tag, answer)
  print('test', tag)
  return answer
end

local function branch(mode)
  if test('if', mode == 1) then
    local guard <close> = closer('first')
  elseif test('elseif', mode == 2) then
    local guard <close> = closer('second')
  else
    local guard <close> = closer('failed')
  end
  print('after')
end

branch(1)
branch(2)
print(pcall(branch, 3))
