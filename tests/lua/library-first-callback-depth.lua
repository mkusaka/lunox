local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end
local function check(name, entry)
    local depth
    local function record(ok, result)
        assert(ok, result)
        depth = result
    end
    local co = coroutine.create(function()
        coroutine.yield()
        assert(pcall(entry, record, function() return depth == nil end))
    end)
    assert(coroutine.resume(co))
    assert(coroutine.resume(co))
    assert(depth == 193, name .. " callback depth: " .. tostring(depth))
end

check("sort", function(record, first)
    table.sort({3, 2, 1}, function(a, b)
        if first() then record(pcall(probe)) end
        return a < b
    end)
end)
check("gsub", function(record, first)
    return ("aba"):gsub("a", function()
        if first() then record(pcall(probe)) end
        return "x"
    end)
end)
check("ipairsaux", function(record, first)
    local iter = ipairs({})
    local state = setmetatable({}, {__index = function()
        if first() then record(pcall(probe)) end
        return "value"
    end})
    return iter(state, 0)
end)
check("pairs", function(record, first)
    local state = setmetatable({}, {__pairs = function()
        if first() then record(pcall(probe)) end
        return next, {}, nil
    end})
    return pairs(state)
end)
