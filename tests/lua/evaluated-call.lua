-- Every operand comes from a temporary. Collect during lookup, argument
-- evaluation and entry to the target, including a sparse open list.
local function spread()
    collectgarbage()
    return table.unpack({[1]={tag=2}, [257]={tag=3}}, 1, 257)
end
local function check(self, first, ...)
    collectgarbage()
    assert(self.tag == 0 and first.tag == 1)
    assert(select("#", ...) == 257)
    assert((...).tag == 2 and select(257, ...).tag == 3)
    return first
end
local function object()
    return setmetatable({tag=0}, {
        __index = function(_, k)
            collectgarbage()
            assert(k=="run")
            return function(...) return check(...) end
        end,
        __call = check,
    })
end
object():run({tag=1}, spread())
assert(object()({tag=1}, spread()).tag == 1)
local function forward(...)
    local callback = function(a, ...) return check({tag=0}, a, ...) end
    callback({tag=1}, ...)
end
forward(spread())
