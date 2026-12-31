local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local sequences = {
    {table.concat, "__index", function(target, t) return target(t, "", 1, 1) end},
    {table.insert, "__len", function(target, t) return target(t, 1) end},
    {table.move, "__newindex", function(target, t) return target({1}, 1, 1, 1, t) end},
    {table.remove, "__len", function(target, t) return target(t) end},
    {table.unpack, "__index", function(target, t) return target(t, 1, 1) end},
}

for _, run in ipairs(sequences) do
    local target, event, invoke = table.unpack(run)
    for _, resumed in ipairs{false, true} do
        local callback_depth, handler_depth, seen
        local t = setmetatable({}, {[event] = function()
            callback_depth = probe()
            error("sentinel", 0)
        end})
        local function check()
            local ok, message = xpcall(invoke, function(err)
                handler_depth = probe()
                for level = 2, 8 do
                    local info = debug.getinfo(level, "f")
                    if not info then break end
                    if info.func == target then seen = true end
                end
                return err
            end, target, t)
            assert(not ok and message == "sentinel" and seen)
        end
        if resumed then
            local thread = coroutine.create(function()
                coroutine.yield()
                check()
            end)
            assert(coroutine.resume(thread))
            assert(coroutine.resume(thread))
        else
            check()
        end
        assert(callback_depth == (resumed and 194 or 195), callback_depth)
        assert(handler_depth == (resumed and 193 or 194), handler_depth)
    end
end
