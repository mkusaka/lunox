local function descend_to_overflow(extreme, mode, expected)
    local count = 0
    local compare, iterate
    local mt = {
        __lt = function()
            count = count + 1
            if mode == "gsub" or mode == "gsub-first" then
                return string.gsub("a", ".", iterate)
            end
            return compare()
        end,
    }
    local object = setmetatable({}, mt)
    compare = function() return extreme(object, object) end
    iterate = function()
        count = count + 1
        return compare()
    end

    if mode == "method" then
        local method = mt.__lt
        mt.__lt = setmetatable({}, {__call = function() return method() end})
    elseif mode == "native" then
        local callable = setmetatable({}, {__call = extreme, __lt = mt.__lt})
        compare = function() return callable(object) end
    end

    local ok, failure
    if mode == "gsub-first" then
        ok, failure = pcall(string.gsub, "a", ".", iterate)
    else
        ok, failure = pcall(compare)
    end
    assert(not ok and failure:find("C stack overflow", 1, true), failure)
    assert(count == expected, count)
    assert(extreme(4, 6) == (extreme == math.min and 4 or 6))
end

local function release_between_comparisons(extreme)
    local callbacks = 0
    local object = setmetatable({}, {__lt = function()
        callbacks = callbacks + 1
        return false, true
    end})
    local inputs = {}
    for i = 1, 250 do inputs[i] = object end

    -- Put the scan inside a second library callback. Every answer
    -- retires one charge before the next comparison can take it.
    local calls
    string.gsub("a", ".", function()
        assert(extreme(table.unpack(inputs)) == object)
        calls = callbacks
    end)
    assert(calls == 249)
end

for _, extreme in ipairs({math.min, math.max}) do
    for _, mode in ipairs({"plain", "method", "native", "gsub", "gsub-first"}) do
        descend_to_overflow(extreme, mode, 196)
        local co = coroutine.create(function()
            coroutine.yield()
            descend_to_overflow(extreme, mode, 195)
        end)
        assert(coroutine.resume(co))
        assert(coroutine.resume(co))
    end
    release_between_comparisons(extreme)
end
print("math callback depth OK")
