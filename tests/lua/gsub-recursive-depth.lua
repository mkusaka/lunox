local function overflow(as_table)
    local count = 0
    local replacement
    local function descend()
        count = count + 1
        string.gsub("a", ".", replacement)
    end
    replacement = as_table and setmetatable({}, {__index = descend}) or descend
    local ok, reason = pcall(string.gsub, "a", ".", replacement)
    assert(not ok and reason:find("C stack overflow", 1, true))
    return count
end

for _, as_table in ipairs{false, true} do
    assert(overflow(as_table) == 196)
    local thread = coroutine.create(overflow)
    local ok, depth = coroutine.resume(thread, as_table)
    assert(ok and depth == 195)
end

local function mixed_overflow()
    local count, state = 0
    local function descend()
        count = count + 1
        if count % 2 == 1 then
            return pairs(state)
        end
        return string.gsub("a", ".", descend)
    end
    state = setmetatable({}, {__pairs = descend})
    local ok, reason = pcall(string.gsub, "a", ".", descend)
    assert(not ok and reason:find("C stack overflow", 1, true))
    return count
end

assert(mixed_overflow() == 196)
local resumed = coroutine.create(function()
    coroutine.yield()
    return mixed_overflow()
end)
assert(coroutine.resume(resumed))
local success, depth = coroutine.resume(resumed)
assert(success and depth == 195)

local token, transformed = {}, {}
local entered, closed, seen = 0, 0, 0
local n = 96
local weak = setmetatable({}, {__mode = "v"})
local meta = {__close = function(_, err)
    assert(err == transformed)
    closed = closed + 1
end}
local function fail()
    local guard <close> = setmetatable({}, meta)
    entered = entered + 1
    if entered == n then
        error(token, 0)
    end
    string.gsub("a", ".", fail)
end

local function handle(err)
    assert(err == token and closed == 0)
    collectgarbage()
    local level = 2
    while true do
        local row = debug.getinfo(level, "f")
        if not row then break end
        if row.func == string.gsub then
            local name, subject = debug.getlocal(level, 1)
            assert(name == "(C temporary)" and subject == "a")
            if seen == 0 then
                weak[1] = {}
                assert(debug.setlocal(level, 1, weak[1]))
                collectgarbage()
                assert(weak[1] and select(2, debug.getlocal(level, 1)) == weak[1])
            end
            seen = seen + 1
        end
        level = level + 1
    end
    return transformed
end

local ok, err = xpcall(string.gsub, handle, "a", ".", fail)
assert(not ok and err == transformed)
assert(entered == n and closed == n and seen == n)
collectgarbage()
assert(weak[1] == nil)

local function repeated_overflow(subject, as_table)
    local first, second = 0, 0
    local replacement
    local function replace(key)
        if key == "a" then
            first = first + 1
            return "A"
        end
        assert(key == "b")
        second = second + 1
        -- Bound recursion even if the callback is missing its native charge.
        if second <= 205 then
            return string.gsub(subject, ".", replacement)
        end
        return "B"
    end
    replacement = as_table and setmetatable({}, {
        __index = function(_, key) return replace(key) end,
    }) or replace
    local ok, reason = pcall(string.gsub, subject, ".", replacement)
    assert(not ok and reason:find("C stack overflow", 1, true), tostring(reason))
    return first, second
end

local function check(as_table)
    local _, single = repeated_overflow("b", as_table)
    local first, second = repeated_overflow("ab", as_table)
    assert(single > 0 and first == single and second == single)
    local result, count = string.gsub("ab", ".", string.upper)
    assert(result == "AB" and count == 2)
end

for _, as_table in ipairs{false, true} do
    check(as_table)
    local thread = coroutine.create(check)
    local ok, why = coroutine.resume(thread, as_table)
    assert(ok, why)
end

print("gsub recursive depth OK")
