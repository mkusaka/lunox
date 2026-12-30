-- On a protected failure the closer sees the transformed error. A
-- successful return whose closer raises must also use the live handler.
local function check(edit, fail)
    local calls, closed = 0
    local function old(e)
        calls = calls + 1
        return e + 1
    end
    local function target()
        local obj <close> = setmetatable({}, {__close = function(_, err)
            if err == nil then error(4, 0) end
            closed = err
        end})
        if edit then
            debug.setlocal(2, 2, function(e)
                calls = calls + 1
                return e + 2
            end)
            collectgarbage("collect")
        end
        if fail then error(7, 0) end
    end
    local ok, value = xpcall(target, old)
    local expected = (fail and 7 or 4) + (edit and 2 or 1)
    assert(not ok and calls == 1 and value == expected)
    assert(closed == (fail and expected or nil))
end
for _, fail in ipairs({true, false}) do
    check(false, fail)
    check(true, fail)
end
