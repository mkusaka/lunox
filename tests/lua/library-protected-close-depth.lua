local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local function check(invoke, nested)
    -- Keep the substitution callback live across the inner protected call.
    local base = probe()
    local result = string.gsub("a", ".", function()
        local marker, handled = {}, 0
        local closed = {}
        local guard = {__close = function(obj, err)
            assert(err == marker)
            assert(probe() == base - 2)
            closed[#closed + 1] = obj.index
        end}
        local ok, err = xpcall(function()
            local outer <close> = setmetatable({index = 1}, guard)
            local function fail()
                local inner <close> = setmetatable({index = 2}, guard)
                error(marker, 0)
            end
            if nested then
                return string.gsub("a", ".", function() return invoke(fail) end)
            end
            return invoke(fail)
        end, function(err)
            assert(err == marker and #closed == 0)
            assert(probe() == base - (nested and 5 or 4))
            handled = handled + 1
            return err
        end)
        assert(not ok and err == marker and handled == 1)
        assert(#closed == 2 and closed[1] == 2 and closed[2] == 1)
        assert(probe() == base - 1)
        return "b"
    end)
    assert(result == "b" and probe() == base)
end

for _, invoke in ipairs({
    function(callback) return table.sort({2, 1}, callback) end,
    function(callback)
        local v = setmetatable({}, {__lt = callback})
        return math.min(v, v)
    end,
}) do
    for _, nested in ipairs({false, true}) do
        check(invoke, nested)
        local co = coroutine.create(function()
            coroutine.yield()
            check(invoke, nested)
        end)
        assert(coroutine.resume(co))
        assert(coroutine.resume(co))
    end
end
print("protected library close depth OK")
