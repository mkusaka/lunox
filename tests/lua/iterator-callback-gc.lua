local pairs_finalized, ipairs_finalized = 0, 0
local function pairs_source(yielding)
    return setmetatable({}, {
        __gc = function() pairs_finalized = pairs_finalized + 1 end,
        __pairs = function(self)
            local previous = pairs_finalized
            assert(debug.setlocal(2, 1, "edited receiver"))
            assert(debug.setlocal(2, 2, "edited extra"))
            collectgarbage("collect")
            assert(pairs_finalized == previous)
            self = nil
            collectgarbage("collect")
            assert(pairs_finalized == previous + 1)
            if yielding then coroutine.yield("pause") end
            local _, receiver = debug.getlocal(2, 1)
            local _, extra = debug.getlocal(2, 2)
            assert(receiver == "edited receiver" and extra == "edited extra")
            return next, {}, nil
        end,
    })
end

local function check_pairs(yielding)
    local generator, state, key, closer = pairs(pairs_source(yielding), "extra")
    assert(generator == next and type(state) == "table" and key == nil and closer == nil)
end

local function index_source()
    return setmetatable({}, {
        __gc = function() ipairs_finalized = ipairs_finalized + 1 end,
        __index = function(self, key)
            assert(key == 1 and debug.setlocal(2, 1, "edited state"))
            assert(debug.setlocal(2, 3, 42))
            local previous = ipairs_finalized
            collectgarbage("collect")
            assert(ipairs_finalized == previous)
            self = nil
            collectgarbage("collect")
            assert(ipairs_finalized == previous + 1)
            return "value"
        end,
    })
end

local function check_ipairs()
    local iterator = ipairs({})
    local key, value = iterator(index_source(), 0)
    assert(key == 42 and value == "value")
end

check_pairs(false)
check_ipairs()
local thread = coroutine.create(function()
    check_pairs(true)
    check_ipairs()
end)
local ok, value = coroutine.resume(thread)
assert(ok and value == "pause", value)
ok, value = coroutine.resume(thread)
assert(ok, value)
assert(pairs_finalized == 2 and ipairs_finalized == 2)
print("iterator callback GC OK")
