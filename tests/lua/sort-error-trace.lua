local body = assert(load([[
  local function comparator(a, b)
    return a < nil
  end
  local function sort()
    table.sort({2, 1}, comparator)
  end
  print(xpcall(sort, debug.traceback))
]], '=sort-error-trace'))
assert(coroutine.resume(coroutine.create(body)))
