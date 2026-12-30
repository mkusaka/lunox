local function check_format_slots(prefix)
    local receiver_finalized, operand_finalized = 0, 0
    local function old_operand()
        return setmetatable({}, {
            __gc = function() operand_finalized = operand_finalized + 1 end,
        })
    end
    local function receiver()
        return setmetatable({}, {
            __gc = function() receiver_finalized = receiver_finalized + 1 end,
            __tostring = function(self)
                local nested = setmetatable({}, {__tostring = function()
                    assert(debug.setlocal(4, 1, "unused format"))
                    assert(debug.setlocal(4, 2, 32))
                    assert(debug.setlocal(4, 3, 17))
                    assert(debug.setlocal(4, 4, setmetatable({}, {
                        __tostring = function() return "last" end,
                    })))
                    collectgarbage("collect")
                    assert(receiver_finalized == 0 and operand_finalized == 1)
                    return "nest"
                end})
                assert(string.format("%s", nested) == "nest")
                self = nil
                collectgarbage("collect")
                assert(receiver_finalized == 1)
                return "first"
            end,
        })
    end
    assert(string.format(prefix .. "%s:%d:%s", receiver(), old_operand(), false)
        == prefix .. "first:17:last")
end

check_format_slots("")
check_format_slots(string.rep("x", 1024))
local ok, err = coroutine.resume(coroutine.create(check_format_slots), "")
assert(ok, err)
print("format callback GC OK")
