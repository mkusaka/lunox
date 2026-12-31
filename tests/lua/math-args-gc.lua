-- An argument replaced by a comparison is no longer rooted by its caller.
local function probe(extreme)
  local freed = 0
  local function make()
    return setmetatable({}, {
      __gc = function() freed = freed + 1 end,
      __lt = function(a, b)
        assert(debug.setlocal(2, 1, 'edited'))
        a, b = nil, nil
        collectgarbage()
        assert(freed == 1, 'replaced argument is still rooted')
        return false
      end})
  end
  assert(extreme(make(), {}) == 'edited')
end
local dumped = load(string.dump(probe))
for _, f in ipairs {probe, dumped} do
  f(math.min)
  f(math.max)
end
print('ok')
