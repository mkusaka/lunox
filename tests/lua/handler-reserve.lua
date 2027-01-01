-- Near the ordinary C call limit, calls from an xpcall message handler
-- can reach the reserve. Keep the chain bounded even if a limit is missed.
local function mt(event, f) return setmetatable({}, {[event] = f}) end
local cases = {
  {'index', function(f) return mt('__index', f).x end},
  {'add', function(f) return mt('__add', f) + 1 end},
  {'concat', function(f) return mt('__concat', f) .. 'x' end},
  {'eq', function(f) return mt('__eq', f) == mt('__eq', f) end},
  {'len', function(f) return #mt('__len', f) end},
  {'iterator', function(f) for _ in f, nil, nil do end end},
  {'close', function(f) local c <close> = mt('__close', f) end},
  {'pcall', function(f) local ok, e = pcall(f) if not ok then error(e, 0) end end},
  {'resume', function(f)
    local ok, e = coroutine.resume(coroutine.create(f))
    if not ok then error(e, 0) end
  end},
  {'sort', function(f) table.sort({2, 1}, f) end},
  {'gsub', function(f) string.gsub('a', 'a', f) end},
  {'tostring', function(f) return tostring(mt('__tostring', f)) end},
  {'pairs', function(f) return pairs(mt('__pairs', f)) end},
}
local function nest(k, f)
  if k == 0 then return select(2, xpcall(error, f)) end
  return select(2, pcall(nest, k - 1, f))
end
for level = 190, 197 do
  for _, case in ipairs(cases) do
    local name, call = table.unpack(case)
    for _, limit in ipairs{1, 4, 16, 17, 18, 19, 20, 21} do
      local n = 0
      local function next_call()
        n = n + 1
        if n < limit and name ~= 'sort' then call(next_call) end
        -- No result ends iteration; string results are needed only by
        -- __tostring, and by concatenation if its result is used.
        if name == 'tostring' then return '' end
      end
      local result = nest(level, function()
        local ok, err = pcall(function()
          -- Use heap calls to reach the comparator's entry level; nested
          -- sorts also exercise the separate Rust evaluator limit.
          local function probe(left)
            if left == 0 then return call(next_call) end
            return mt('__index', function() return probe(left - 1) end).x
          end
          if name == 'sort' then return probe(limit - 1) end
          return call(next_call)
        end)
        if ok then return 'ok' end
        -- Chunk names can contain the source itself and stripped chunks
        -- have no line number. Only the ordinary overflow has a location.
        return (tostring(err):gsub('^.+:[%d?]+: C stack overflow$', 'C stack overflow'))
      end)
      print(level, name, limit, n, result)
    end
  end
end
