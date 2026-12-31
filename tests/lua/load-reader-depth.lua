local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local base = probe()
assert(base == 197)

local function check_reader(input, mode)
    local calls = 0
    local chunk = assert(load(function()
        calls = calls + 1
        if calls == 1 then
            assert(probe() == base - 1)
            return input
        end
    end, "=reader", mode))
    assert(chunk() == 42)
    return calls
end

local source = "return 42"
local binary = string.dump(assert(load(source)))
assert(check_reader(source, "t") == 2)
assert(check_reader(binary, "b") == 1)

local function overflow()
    local _, message = load(overflow, "=recursive reader")
    error(message, 0)
end
local ok, chunk, message = pcall(load, overflow, "=reader")
assert(ok and chunk == nil)
assert(message:find("C stack overflow", 1, true))
assert(probe() == base)
assert(check_reader(source, "t") == 2)
assert(check_reader(binary, "b") == 1)
