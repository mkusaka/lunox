local function visit(first, limit, step)
  local seen = {}
  for i = first, limit, step do
    assert(math.type(i) == 'float')
    seen[#seen + 1] = i
    if #seen == 5 then break end
  end
  print(#seen, table.unpack(seen))
end

visit(0.25, 1, 0.25)
visit(1, 0.25, -0.25)
visit(1.0, 0, 0.25)
visit(0.0, 0/0, 1)
-- A rounded candidate can equal its predecessor without ending the loop.
visit(0x1p53, 0x1p53, 0.5)
