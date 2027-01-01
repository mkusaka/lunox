local function values()
  return 7, nil, 9
end

local function show(...)
  print(select('#', ...), ...)
end

local function local_return(x)
  do
    if x then return x end
  end
  return
end

local function while_return()
  local n = 0
  while n < 3 do
    n = n + 1
    if n == 2 then return n, values() end
  end
  error('continued after return')
end

local function repeat_return()
  repeat
    return values()
  until error('tested after return')
end

local function for_return()
  for i = 1, 3 do
    if i > 1 then return (values()) end
  end
  error('continued after return')
end

local function close_return()
  local x <close> = setmetatable({}, { __close = function() print('closed') end })
  return values()
end

show(local_return(false))
show(local_return(42))
show(while_return())
show(repeat_return())
show(for_return())
show(close_return())
