-- A tail call to a native function keeps its Lua frame only when the next
-- RETURN starts at the called slot. Move it one register down in a chunk.
local code = string.dump(function(f, x) return f(x) end, true)
local call, ret = string.pack("<I4", 69 | 2 << 7 | 2 << 16), string.pack("<I4", 70 | 2 << 7)
local at = assert(code:find(call .. ret, 1, true), "unexpected tail call words")
code = code:sub(1, at + 3) .. string.pack("<I4", 70 | 1 << 7) .. code:sub(at + 8)
local tail = assert(load(code, "tail", "b"))
local marker, seen = {}, 0
local function handler(e)
  assert(e == marker)
  seen = seen + 1
  return "handled"
end
print(xpcall(tail, handler, math.abs, -42))
print(xpcall(tail, handler, error, marker))
print(pcall(tail, tostring, 7))
print(seen, coroutine.wrap(function() return tail(coroutine.yield, 5) end)())
