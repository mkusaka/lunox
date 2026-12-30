-- A binary reader ends at its prototype without a trailing EOF call.
do
  local binary=string.dump(function() return 7 end)
  for _,step in ipairs({1, 7, #binary}) do
    local at=1
    local f=assert(load(function()
      assert(at<=#binary, "binary reader called past end")
      local block=binary:sub(at, at+step-1)
      at=at+#block
      return block
    end))
    assert(f()==7 and at==#binary+1)
  end
end

do
  local binary = string.dump(function() end)
  local function bad(data, label, expected)
    local f, message = load(data, label)
    assert(f == nil and message == expected, message)
  end
  bad(binary:sub(1, 2), nil, "binary string: bad binary format (truncated chunk)")
  bad(binary:sub(1, 4) .. "?", "@x", "x: bad binary format (version mismatch)")
  bad(binary:sub(1, 12) .. "?", "=y", "y: bad binary format (int size mismatch)")
  bad(binary:sub(1, 32) .. "12345678", "z\0more", "z: bad binary format (Lua number format mismatch)")
  local calls = 0
  local f, message = load(function()
    calls = calls + 1
    assert(calls <= 2)
    return calls == 1 and "\27?" or "??"
  end)
  assert(f == nil and calls == 2 and message == "(load): bad binary format (not a binary chunk)")
end

-- A reader error becomes load's second result. The protected call itself succeeds.
local original, replacement = {}, {}
local function reader()
  error(original, 0)
end
local ok, chunk, err = pcall(load, reader)
assert(ok and chunk == nil and err == original)
ok, chunk, err = pcall(load, function() error(nil, 0) end)
assert(ok and chunk == nil and err == "<no error object>")
ok, chunk, err = pcall(load, function() error(false, 0) end)
assert(ok and chunk == nil and err == false)

local calls = 0
local function handler(value)
  assert(value == original)
  calls = calls + 1
  collectgarbage()
  return replacement
end
ok, chunk, err = xpcall(load, handler, reader)
assert(ok and chunk == nil and err == replacement and calls == 1)
ok, chunk, err = xpcall(load, handler, function()
  local resource <close> = setmetatable({}, {
    __close = function(_, value) assert(value == replacement) end
  })
  reader()
end)
assert(ok and chunk == nil and err == replacement and calls == 2)

-- The transformed error is consumed by load. A later error is independent.
ok, err = xpcall(function()
  local f, problem = load(reader)
  assert(f == nil and problem == replacement)
  local inner, result, unhandled = pcall(load, reader)
  assert(inner and result == nil and unhandled == original)
  error(original, 0)
end, handler)
assert(not ok and err == replacement and calls == 4)

-- A bad reader result raises a runtime error, a parse failure does not.
ok, chunk, err = xpcall(load, function(message)
  assert(message:find("reader function must return a string", 1, true))
  return replacement
end, function() return {} end)
assert(ok and chunk == nil and err == replacement)
ok, chunk, err = xpcall(load, handler, "return @")
assert(ok and chunk == nil and type(err) == "string" and calls == 4)
-- Resumable protected calls expose the same handler after suspension.
local co = coroutine.create(function()
  return xpcall(function()
    coroutine.yield("ready")
    local inner, result, problem = pcall(load, reader)
    assert(inner and result == nil and problem == original)
    return load(reader)
  end, handler)
end)
local success, stage = coroutine.resume(co)
assert(success and stage == "ready")
success, ok, chunk, err = coroutine.resume(co)
assert(success and ok and chunk == nil and err == replacement and calls == 5)
assert(coroutine.status(co) == "dead")
print("reader errors", calls)
