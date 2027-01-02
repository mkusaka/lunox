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

local n = 0
local function bump()
  n = n + 1
  return n == 2
end
repeat
  local before = n
  assert(before < 2)
until bump()
assert(n == 2)

local retained = {}
local function remember(get)
  retained[#retained + 1] = get
  return #retained == 2
end
n = 0
repeat
  n = n + 1
  local per_iteration = n
until remember(function() return per_iteration end)
assert(retained[1]() == 1 and retained[2]() == 2)
