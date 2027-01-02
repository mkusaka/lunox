local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

collectgarbage("stop")
local weak = setmetatable({}, {__mode = "v"})
local function tracked(name)
    local value = {}
    weak[name] = value
    return value
end

local failure, caught = {}, {}
local callback_depth, handler_depth
local lookups, handled = 0, 0
local function index(_, key)
    lookups = lookups + 1
    assert(lookups == key)
    if key == 1 then
        collectgarbage("collect")
        assert(weak.original == nil and weak.length ~= nil)
        -- Leave a partial result in the concatenation buffer for the failing lookup.
        return string.rep("x", 2048)
    end

    callback_depth = probe()
    assert(debug.setlocal(2, 5, tracked("index")) == "(C temporary)")
    collectgarbage("collect")
    assert(weak.length == nil and weak.index ~= nil)
    error(failure, 0)
end

local sequence = setmetatable({}, {
    __len = function()
        assert(debug.setlocal(2, 5, tracked("length")) == "(C temporary)")
        collectgarbage("collect")
        assert(weak.original == nil and weak.length ~= nil)
        return 2
    end,
    __index = index,
})

local function handle(err)
    assert(err == failure)
    handled = handled + 1
    handler_depth = probe()
    assert(debug.getinfo(3, "f").func == index)
    assert(debug.getinfo(4, "f").func == table.concat)
    collectgarbage("collect")
    local name, value = debug.getlocal(4, 5)
    assert(name == "(C temporary)" and value ~= nil and value == weak.index)
    return caught
end

local thread = coroutine.create(function()
    coroutine.yield("ready")
    local available = probe()
    local ok, err = xpcall(table.concat, handle, sequence, ":", 1, 2, tracked("original"))
    assert(not ok and err == caught and lookups == 2 and handled == 1)
    collectgarbage("collect")
    assert(next(weak) == nil and probe() == available)
    coroutine.yield("recovered")
    return table.concat({"a", "b"}, ":")
end)

local ok, result = coroutine.resume(thread)
assert(ok and result == "ready", result)
ok, result = coroutine.resume(thread)
assert(ok and result == "recovered", result)
ok, result = coroutine.resume(thread)
assert(ok and result == "a:b", result)
assert(callback_depth == 194 and handler_depth == 193)
print(callback_depth, handler_depth, result)
