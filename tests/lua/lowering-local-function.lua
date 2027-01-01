local f = function() return 'outer' end
local outer = f
do
  local function f(n)
    if n == 0 then
      return f
    end
    return f(n - 1)
  end
  print(f(3) == f, f ~= outer)
  local original = f
  f = function() return 'replacement' end
  print(original(0) == f, original(0)(), outer())
end
