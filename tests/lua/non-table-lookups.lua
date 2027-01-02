local nan = 0 / 0

local function check(receiver)
    local old = debug.getmetatable(receiver)
    local writes = 0
    debug.setmetatable(receiver, {
        __index = function(object, key)
            assert(rawequal(object, receiver))
            if key == 'method' then
                return function(self, value)
                    assert(rawequal(self, receiver))
                    return value
                end
            end
            if key == nil then return 'nil' end
            assert(key ~= key)
            return 'nan'
        end,
        __newindex = function(object, key, value)
            assert(rawequal(object, receiver) and value == 7)
            if writes == 0 then assert(key == nil) else assert(key ~= key) end
            writes = writes + 1
        end,
    })
    assert(receiver[nil] == 'nil' and receiver[nan] == 'nan')
    receiver[nil] = 7
    receiver[nan] = 7
    assert(writes == 2 and receiver:method(9) == 9)
    debug.setmetatable(receiver, old)
end

check(nil)
check(false)
check(4)
check(4.5)
check('text')
check(print)
check(function() end)
check(coroutine.create(function() end))
check(io.stdout)
local n = 1
check(debug.upvalueid(function() return n end, 1))
assert(('text'):upper() == 'TEXT')
print('non-table lookups')
