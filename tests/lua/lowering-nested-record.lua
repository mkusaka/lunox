local inner = "{" .. ("1,"):rep(10) .. "[1]=42}"
local function result(prefix, key, member)
    local env = { last = function(...) return (select(-1, ...))[member][1] end }
    local source = "return last(" .. ("0,"):rep(prefix) .. "{" .. key .. "=(" .. inner .. ")})"
    return assert(load(source, "=nested-record", "t", env))()
end

-- Both SETFIELD and SETI evaluate the value in the first free slot.
print(result(92, "short", "short"), result(93, "short", "short"))
print(result(92, "[17]", 17), result(93, "[17]", 17))
