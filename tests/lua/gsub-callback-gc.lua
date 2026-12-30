local function check_replacement_slots()
    local table_finalized, function_finalized = 0, 0
    local function table_replacement()
        return setmetatable({}, {
            __gc = function() table_finalized = table_finalized + 1 end,
            __index = function(self, key)
                local inner = string.gsub("x", ".", function()
                    assert(debug.setlocal(4, 3, {b = "B"}))
                    assert(debug.setlocal(4, 1, "other subject"))
                    assert(debug.setlocal(4, 2, "other pattern"))
                    assert(debug.setlocal(4, 4, 0))
                    collectgarbage("collect")
                    assert(table_finalized == 0)
                    return "X"
                end)
                self = nil
                collectgarbage("collect")
                assert(table_finalized == 1 and inner == "X" and key == "a")
                return "A"
            end,
        })
    end
    local output, count = string.gsub("ab", ".", table_replacement(), 3)
    assert(output == "AB" and count == 2)
    local function function_replacement()
        local lifetime = setmetatable({}, {
            __gc = function() function_finalized = function_finalized + 1 end,
        })
        return function(key)
            assert(lifetime)
            local inner = string.gsub("x", ".", function()
                assert(debug.setlocal(4, 3, function(next_key)
                    collectgarbage("collect")
                    assert(function_finalized == 1 and next_key == "b")
                    return "B"
                end))
                collectgarbage("collect")
                assert(function_finalized == 0)
                return "X"
            end)
            return "A" .. inner
        end
    end
    output, count = string.gsub("ab", ".", function_replacement())
    assert(output == "AXB" and count == 2)

    -- Clearing the two callback slots leaves an independent lexical owner.
    local alias_finalized = 0
    local alias = setmetatable({}, {
        __gc = function() alias_finalized = alias_finalized + 1 end,
        __index = function(self)
            assert(debug.setlocal(2, 3, {b = "B"}))
            self = nil
            collectgarbage("collect")
            assert(alias_finalized == 0)
            return "A"
        end,
    })
    output, count = string.gsub("ab", ".", alias)
    assert(output == "AB" and count == 2 and type(alias) == "table")
    alias = nil
    collectgarbage("collect")
    assert(alias_finalized == 1)
end

check_replacement_slots()
local resumed, error_value = coroutine.resume(coroutine.create(check_replacement_slots))
assert(resumed, error_value)
print("gsub callback GC OK")
