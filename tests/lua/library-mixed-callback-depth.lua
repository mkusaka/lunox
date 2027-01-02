-- Exercise each known mixed recursion edge below the interpreter limit.
-- For the bounded chain, each library invocation makes one callback.
local iter = ipairs({})
local families = {
    function(descend)
        return iter(setmetatable({}, {__index = descend}), 0)
    end,
    function(descend)
        return table.sort({2, 1}, descend)
    end,
    function(descend)
        return table.concat(setmetatable({}, {__index = descend}), "", 1, 1)
    end,
    function(descend)
        local v = setmetatable({}, {__lt = descend})
        return math.min(v, v)
    end,
}
local function replace(descend)
    return string.gsub("a", ".", descend)
end

local function check(first, second, limit)
    local marker, replacement = {}, {}
    local entered, closed, handled = 0, 0, 0
    local weak = setmetatable({}, {__mode = "v"})
    local guard = {__close = function(obj, err)
        assert(err == replacement and obj.index == entered - closed)
        closed = closed + 1
    end}
    local function descend()
        entered = entered + 1
        local obj <close> = setmetatable({index = entered}, guard)
        weak[entered] = obj
        if entered == limit then
            error(marker, 0)
        end
        if entered % 2 == 1 then
            return second(descend)
        end
        return first(descend)
    end
    local ok, err = xpcall(first, function(err)
        assert(err == marker and entered == limit and closed == 0)
        handled = handled + 1
        collectgarbage("collect")
        for index = 1, limit do
            assert(weak[index] and weak[index].index == index)
        end
        return replacement
    end, descend)
    assert(not ok and err == replacement)
    assert(entered == limit and closed == limit and handled == 1)
    collectgarbage("collect")
    assert(next(weak) == nil)
end

for i, family in ipairs(families) do
    local depths = (i == 1 or i == 4) and {1, 2, 11, 12, 96} or {1, 2, 11, 12}
    for _, depth in ipairs(depths) do
        check(replace, family, depth)
        check(family, replace, depth)
        local co = coroutine.create(function()
            coroutine.yield()
            check(replace, family, depth)
            check(family, replace, depth)
        end)
        assert(coroutine.resume(co))
        assert(coroutine.resume(co))
    end
end
print("mixed library callback depth OK")
