local weak = setmetatable({}, {__mode = "v"})
local function tracked()
    local root = {}
    weak.root = root
    return root
end

local calls = {}
local mt = {}
local operand = setmetatable({}, mt)
local function replacement(left, right)
    assert(left == operand and right == operand)
    calls[#calls + 1] = "replacement"
    assert(coroutine.yield("replacement") == 12)
    return "joined"
end

local proxy = setmetatable({}, {__pairs = function()
    assert(debug.setlocal(2, 2, tracked()) == "(C temporary)")
    assert(coroutine.yield("first") == 10)
    mt.__concat = replacement
    assert(coroutine.yield("second") == 11)
    local name, root = debug.getlocal(2, 2)
    assert(name == "(C temporary)" and root and root == weak.root)
    return "pairs result"
end})

mt.__concat = function(left, right)
    assert(left == operand and right == operand)
    calls[#calls + 1] = "original"
    local result = pairs(proxy, false)
    assert(result == "pairs result")
    return operand
end

local thread = coroutine.create(function()
    return operand .. operand .. operand
end)
local ok, value = coroutine.resume(thread)
assert(ok and value == "first" and #calls == 1)
collectgarbage("collect")
assert(weak.root)

ok, value = coroutine.resume(thread, 10)
assert(ok and value == "second" and #calls == 1)
collectgarbage("collect")
assert(weak.root)

ok, value = coroutine.resume(thread, 11)
assert(ok and value == "replacement")
assert(table.concat(calls, ",") == "original,replacement")
collectgarbage("collect")
assert(weak.root == nil)

ok, value = coroutine.resume(thread, 12)
assert(ok and value == "joined" and coroutine.status(thread) == "dead")
