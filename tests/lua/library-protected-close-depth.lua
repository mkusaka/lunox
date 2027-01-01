local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local function check(invoke, nested, rethrow)
    -- Keep the substitution callback live across the inner protected call.
    local base = probe()
    local result = string.gsub("a", ".", function()
        local marker, replacement, closer_error = {}, {}, {}
        local handled = 0
        local closed = {}
        local guard = {__close = function(obj, err)
            assert(err == (rethrow and replacement or marker))
            assert(probe() == base - 2)
            closed[#closed + 1] = obj.index
            if rethrow then error(closer_error, 0) end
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
            if #closed == 0 then
                assert(err == marker)
                assert(probe() == base - (nested and 5 or 4))
            else
                assert(rethrow and err == closer_error)
                assert(probe() == base - 3)
            end
            handled = handled + 1
            return rethrow and replacement or err
        end)
        assert(not ok and err == (rethrow and replacement or marker))
        assert(handled == (rethrow and 3 or 1))
        assert(#closed == 2 and closed[1] == 2 and closed[2] == 1)
        assert(probe() == base - 1)
        return "b"
    end)
    assert(result == "b" and probe() == base)
end

local iter = ipairs({})
for _, invoke in ipairs({
    function(callback) return pairs(setmetatable({}, {__pairs = callback})) end,
    function(callback) return iter(setmetatable({}, {__index = callback}), 0) end,
    function(callback) return string.gsub("a", ".", callback) end,
    function(callback)
        return table.concat(setmetatable({}, {__index = callback}), "", 1, 1)
    end,
    function(callback) return table.sort({2, 1}, callback) end,
    function(callback)
        local v = setmetatable({}, {__lt = callback})
        return math.min(v, v)
    end,
}) do
    for _, nested in ipairs({false, true}) do
        for _, rethrow in ipairs({false, true}) do
            check(invoke, nested, rethrow)
            local co = coroutine.create(function()
                coroutine.yield()
                check(invoke, nested, rethrow)
            end)
            assert(coroutine.resume(co))
            assert(coroutine.resume(co))
        end
    end
end
print("protected library close depth OK")
