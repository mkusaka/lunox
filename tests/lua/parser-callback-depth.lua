-- Count the right-associative calls in Lua's parser without relying
-- on how deeply the host parser recurses for a concatenation chain.
local function boundary(first_failure)
    local function parse(n)
        return load("return " .. ("x.."):rep(n) .. "x", "=depth")
    end
    assert(parse(first_failure - 1))
    local chunk, message = parse(first_failure)
    assert(chunk == nil and message:find("C stack overflow", 1, true))
    assert(parse(first_failure - 1))
end

boundary(196)
local calls = 0
local function callback()
    calls = calls + 1
    boundary(195)
    assert(pcall(boundary, 194))
    boundary(195)
    return false
end
assert(load(function() callback() end))
table.sort({1, 2}, callback)
local mt = {__lt = callback}
local a, b = setmetatable({}, mt), setmetatable({}, mt)
assert(math.min(a, b) == a)
assert(calls == 3)
boundary(196)
