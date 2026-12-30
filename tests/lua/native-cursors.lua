-- Lua permits different hash orders. Check each VM against the traversal
-- it observed before removing the current field.
local function check()
    for _, lib in ipairs{math, string, utf8, table, debug, coroutine, io, package} do
        local order, saved = {}, {}
        for k, v in next, lib do
            order[#order + 1] = k
            saved[k] = v
        end
        assert(#order > 1)
        for i, k in ipairs(order) do
            lib[k] = nil
            assert(next(lib, k) == order[i + 1])
            lib[k] = saved[k]
            assert(lib[k] == saved[k])
        end
        for _, k in ipairs(order) do lib[k] = nil end
        for _, k in ipairs(order) do lib[k] = saved[k] end
        collectgarbage()
        for _, k in ipairs(order) do assert(lib[k] == saved[k]) end
    end
end
check()
assert(load(string.dump(check)))()
print("native cursors ok")
