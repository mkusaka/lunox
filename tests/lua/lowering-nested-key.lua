local inner = "{" .. ("1,"):rep(10) .. "[1]=42}"
local function result(prefix)
    local env = {
        last = function(...)
            local key, value = next(select(-1, ...))
            return key[1], value[1]
        end,
    }
    local source = "return last(" .. ("0,"):rep(prefix) .. "{[" .. inner .. "]=" .. inner .. "})"
    return assert(load(source, "=nested-key", "t", env))()
end

-- A computed key keeps its scratch slot live through the nested value.
print(result(92))
print(result(93))
