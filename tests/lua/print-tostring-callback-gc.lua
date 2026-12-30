local function check_callbacks()
    local finalized = 0
    local function object(aliased)
        return setmetatable({}, {
            __gc = function() finalized = finalized + 1 end,
            __tostring = function(self)
                local previous = finalized
                local nested = setmetatable({}, {__tostring = function()
                    assert(debug.setlocal(4, 1, "edited receiver"))
                    if debug.getlocal(4, 2) then
                        assert(debug.setlocal(4, 2, "edited later operand"))
                    end
                    collectgarbage("collect")
                    assert(finalized == previous)
                    return "nested"
                end})
                assert(tostring(nested) == "nested")
                self = nil
                collectgarbage("collect")
                assert(finalized == previous + (aliased and 0 or 1))
                return 42
            end,
        })
    end

    print(object(false), "previous")
    assert(tostring(object(false)) == "42")
    local alias = object(true)
    assert(tostring(alias) == "42" and finalized == 2)
    alias = nil
    collectgarbage("collect")
    assert(finalized == 3)
end

check_callbacks()
local ok, err = coroutine.resume(coroutine.create(check_callbacks))
assert(ok, err)
