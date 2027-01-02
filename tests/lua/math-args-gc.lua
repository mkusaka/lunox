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
-- A return hook installed by __lt sees the argument cells used by the
-- scan. Editing the return value and dropping an argument both take effect.
local function late_hook(extreme)
    local returns, finalized = 0, 0
    local function compare()
        local replacement = setmetatable({}, {__gc = function() finalized = finalized + 1 end})
        assert(debug.setlocal(2, 1, "edited"))
        assert(debug.setlocal(2, 2, replacement))
        debug.sethook(function()
            local info = debug.getinfo(2, "fr")
            if info.func ~= extreme then return end
            returns = returns + 1
            assert(info.ftransfer == 3 and info.ntransfer == 1)
            assert(select(2, debug.getlocal(2, 1)) == "edited")
            assert(type(select(2, debug.getlocal(2, 2))) == "table")
            assert(select(2, debug.getlocal(2, 3)) == "edited")
            assert(debug.setlocal(2, 2, nil))
            collectgarbage("collect")
            assert(finalized == 1)
            assert(debug.setlocal(2, 3, "result"))
        end, "r")
        return false
    end

    local input = setmetatable({}, {__lt = compare})
    local result = extreme(input, {})
    debug.sethook()
    assert(result == "result" and returns == 1)
    return "done"
end

for _, extreme in ipairs{math.min, math.max} do
    assert(late_hook(extreme) == "done")
    assert(string.gsub("a", ".", function() return late_hook(extreme) end) == "done")
end
print("ok")
