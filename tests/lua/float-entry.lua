-- A failed strict entry comparison and a failed continuation comparison
-- are distinct for NaNs. Stop immediately even for infinite bounds.
local values = {
  0.0, -0.0, 0x1p-1074, -0x1p-1074, 0x1.fffffffffffffp1023,
  -0x1.fffffffffffffp1023, math.huge, -math.huge, 0/0,
  (string.unpack(">d", string.pack(">I8", 0x7ff0000000000001))),
  (string.unpack(">d", string.pack(">I8", -1)))
}
local function first(a, b, c)
  for i = a, b, c do return i end
end
for _, a in ipairs(values) do
  for _, b in ipairs(values) do
    for _, c in ipairs(values) do
      local ok, x = pcall(first, a, b, c)
      if c == 0 then
        assert(not ok and string.find(x, "'for' step is zero", 1, true))
      else
        assert(ok)
        local skip
        if c > 0 then skip = a > b else skip = b > a end
        if skip then
          assert(x == nil)
        else
          assert(string.pack(">d", x) == string.pack(">d", a))
        end
      end
    end
  end
end

