-- Ordinary xpcall transforms an exception before the first close.
-- Later close errors start a new transformation, even across frames.
local history = {}
local function log(s) history[#history + 1] = s end
local function transform(e)
    log("handle " .. e)
    return {label = e}
end
local function guard(name, fail)
    return setmetatable({}, {__close=function(_, e)
        collectgarbage()
        assert(not pcall(error, "nested", 0))
        log(name .. " " .. e.label)
        if fail then error("replacement", 0) end
    end})
end
local function inner(fail)
    local a <close> = guard("inner", fail)
    error("original", 0)
end
local function outer(fail)
    local b <close> = guard("outer")
    inner(fail)
end
for _,fail in ipairs{false,true} do
    local ok, err = xpcall(outer, transform, fail)
    assert(not ok and err.label == (fail and "replacement" or "original"))
end
assert(table.concat(history, ",") ==
    "handle original,inner original,outer original," ..
    "handle original,inner original,handle replacement,outer replacement")
print(table.concat(history, ","))
