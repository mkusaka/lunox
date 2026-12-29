-- Exercise conversion before comparison, including integer keys whose
-- nearest float is not the same number. The third column is the ordering.
local cases = {
  {"-9223372036854775808", "-0x1.0000000000001p63", 1},
  {"-9223372036854775807", "-0x1p63", 1},
  {"-9223372036854774785", "-0x1.fffffffffffffp62", -1},
  {"-9007199254740995", "-9007199254740995.0", 1},
  {"-9007199254740993", "-9007199254740993.0", -1},
  {"0", "-0x1.0000000000000001p-1075", 1},
  {"0", "0x1p-1075", 0},
  {"0", "0x1.0000000000000001p-1075", -1},
  {"9007199254740993", "0x1.0000000000000801p53", -1},
  {"9007199254740994", "0x1.0000000000000801p53", 0},
  {"9007199254740995", "9007199254740995.0", -1},
  {"9223372036854774784", "0x1.fffffffffffffp62", 0},
  {"9223372036854774785", "0x1.fffffffffffffp62", 1},
  {"9223372036854775807", "0x1.fffffffffffff7ffp62", 1},
  {"9223372036854775807", "0x1.fffffffffffff8p62", -1},
}
for _, row in ipairs(cases) do
  local i, f, order = tonumber(row[1]), tonumber(row[2]), row[3]
  assert(math.type(i) == "integer" and math.type(f) == "float")
  assert((i < f) == (order < 0) and (f <= i) == (order >= 0))
  assert((i <= f) == (order <= 0) and (f < i) == (order > 0))
  assert((i == f) == (order == 0) and rawequal(f, i) == (order == 0))
  local keys = {[i] = "integer", [f] = "float"}
  assert(keys[i] == (order == 0 and "float" or "integer"))
  assert(math.type(math.min(i, f)) == (order <= 0 and "integer" or "float"))
  assert(math.type(math.max(f, i)) == (order <= 0 and "float" or "integer"))
  print(i, math.tointeger(f), order)
end

-- A source literal, a run-time conversion and a packed float must agree.
local up = 0x1.00000000000008000001p53
assert(math.tointeger(up) == 9007199254740994)
assert(tonumber("0x1.00000000000008000001p53") == up)
assert(string.pack(">d", 0x1.0000000000000001p-1075) == string.pack(">I8", 1))
assert(tonumber("0x1p2147483648") == math.huge)
assert(tonumber("0x1p-2147483649") == 0.0)
assert(tonumber("0x1.fffffffffffff8p1023") == math.huge)
assert(tonumber("0x1.fffffffffffff7ffp1023") < math.huge)
