local values = {}
for i = 1, 310 do
    if i ~= 254 and i ~= 255 then values[i] = i end
end

local function hidden(...)
    return {"hidden", ...}
end

local function packed(...args)
    args[310] = "edited"
    return {"packed", ...}
end

local receiver = {}
function receiver:echo(...)
    assert(self == receiver)
    return ...
end

local function check(t, label, last)
    assert(t[1] == label and t[2] == 1 and t[254] == 253)
    assert(t[255] == nil and t[256] == nil and t[257] == 256)
    assert(t[311] == last and t[312] == nil)
end

check(hidden(table.unpack(values, 1, 310)), "hidden", 310)
check(packed(table.unpack(values, 1, 310)), "packed", "edited")
check({"method", receiver:echo(table.unpack(values, 1, 310))}, "method", 310)

local function empty() end
local t = {"empty", empty()}
assert(t[1] == "empty" and t[2] == nil)
-- The child's slot controls when its initial ten values get published.
-- The outer SETLIST must receive the child's table, not consume its spill.
local inner = "{" .. ("1,"):rep(10) .. "[1]=42,spread()}"
local env = {
    spread = function() return table.unpack(values, 1, 310) end,
    last = function(...)
        local outer = select(-1, ...)
        local child = outer[1]
        assert(child[11] == 1 and child[264] == nil and child[266] == 256)
        assert(child[320] == 310 and outer[311] == 310)
        return child[1]
    end,
}
local function nested(prefix)
    local source = "return last(" .. ("0,"):rep(prefix) .. "{(" .. inner .. "),spread()})"
    return assert(load(source, "=nested-open-list", "t", env))()
end
assert(nested(92) == 1 and nested(93) == 42)
print("open list spill OK")
