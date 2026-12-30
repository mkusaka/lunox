local function check_unchanged(subject)
    local temporary_finalized, alias_finalized = 0, 0
    local alias = setmetatable({}, {
        __gc = function() alias_finalized = alias_finalized + 1 end,
    })
    local function temporary()
        return setmetatable({}, {
            __gc = function() temporary_finalized = temporary_finalized + 1 end,
        })
    end

    local seen = {}
    local result, count = string.gsub(subject, "[ab]", function(character)
        seen[#seen + 1] = character
        if #seen == 1 then
            assert(debug.setlocal(2, 1, temporary()))
            assert(debug.setlocal(2, 2, "z"))
            assert(debug.setlocal(2, 4, 0))
            collectgarbage("collect")
            assert(temporary_finalized == 0)
        else
            assert(debug.setlocal(2, 1, alias))
            collectgarbage("collect")
            assert(temporary_finalized == 1 and alias_finalized == 0)
        end
        return false
    end, 2)
    assert(result == alias and count == 2 and table.concat(seen) == "ab")
    result = nil
    collectgarbage("collect")
    assert(alias_finalized == 0)
    alias = nil
    collectgarbage("collect")
    assert(alias_finalized == 1)
end

check_unchanged("aba")
check_unchanged("a" .. string.rep("x", 1050) .. "ba")
print("gsub unchanged callback GC OK")
