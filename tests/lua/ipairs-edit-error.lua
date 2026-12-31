local iterator = ipairs({})
local weak = setmetatable({}, {__mode = "v"})
local function index()
    -- Replace the receiver, control value, extra argument, and next index.
    for slot = 1, 4 do
        local replacement = {}
        weak[slot] = replacement
        assert(debug.setlocal(2, slot, replacement))
    end
    error("sentinel", 0)
end
local state = setmetatable({}, {__index = index})

local thread = coroutine.create(function()
    coroutine.yield()
    local live = 0
    local ok, message = xpcall(iterator, function(err)
        if err ~= "sentinel" then return err end
        local level = 2
        local frame = debug.getinfo(level, "f")
        while frame and frame.func ~= iterator do
            level = level + 1
            frame = debug.getinfo(level, "f")
        end
        if not frame then return "missing iterator" end
        if level < 4
            or debug.getinfo(level - 2, "f").func ~= error
            or debug.getinfo(level - 1, "f").func ~= index
        then
            return "missing callback frames"
        end
        collectgarbage("collect")
        for slot = 1, 4 do
            local name, value = debug.getlocal(level, slot)
            if name == "(C temporary)" and value ~= nil and value == weak[slot] then
                live = live + 1
            end
        end
        return "caught"
    end, state, 0, "extra")
    assert(not ok and message == "caught")
    assert(live == 4)
    collectgarbage("collect")
    assert(next(weak) == nil)
    local key, value = iterator({"value"}, 0)
    assert(key == 1 and value == "value")
end)
assert(coroutine.resume(thread))
assert(coroutine.resume(thread))
