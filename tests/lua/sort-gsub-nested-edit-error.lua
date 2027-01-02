local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local function check(outer, inner, resumed, deepest)
    local calls, frames, live = 0, 0, 0
    local outer_depth, inner_depth, deepest_depth, handler_depth
    local native_frames = deepest and 3 or 2
    local weak = setmetatable({}, {__mode = "v"})
    local function invoke(target, callback)
        if target == table.sort then
            return target({2, 1}, callback)
        end
        return target("abc", "a", callback)
    end
    local function edit(which)
        for slot = 1, 2 do
            local value = {}
            weak[which * 2 + slot] = value
            assert(debug.setlocal(3, slot, value))
        end
    end
    local function fail()
        inner_depth = probe()
        edit(1)
        error("sentinel", 0)
    end
    local function inner_callback()
        if not deepest then return fail() end
        inner_depth = probe()
        edit(1)
        local ignored = invoke(deepest, function()
            deepest_depth = probe()
            edit(2)
            collectgarbage()
            for index = 1, 6 do
                assert(type(weak[index]) == "table")
            end
            error("sentinel", 0)
        end)
        return ignored
    end
    local function callback()
        outer_depth = probe()
        edit(0)
        local ignored = invoke(inner, inner_callback)
        return ignored
    end
    local function run()
        local ok, message = xpcall(invoke, function(err)
            calls = calls + 1
            if err ~= "sentinel" then return err end
            handler_depth = probe()
            collectgarbage()
            local level = 2
            while true do
                local frame = debug.getinfo(level, "f")
                if not frame then break end
                if frame.func == inner or frame.func == outer then
                    local which = native_frames - 1 - frames
                    assert(frame.func == (which == 0 and outer or which == 1 and inner or deepest))
                    for slot = 1, 2 do
                        local name, value = debug.getlocal(level, slot)
                        if name == "(C temporary)" and value and value == weak[which * 2 + slot] then
                            live = live + 1
                        end
                    end
                    frames = frames + 1
                end
                level = level + 1
            end
            return "caught"
        end, outer, callback)
        assert(not ok and message == "caught" and calls == 1)
        assert(frames == native_frames and live == native_frames * 2,
               "unexpected native frames and live edits: " .. frames .. " and " .. live)
        collectgarbage()
        assert(next(weak) == nil)
    end
    if resumed then
        local thread = coroutine.create(function()
            coroutine.yield()
            run()
            coroutine.yield("recovered")
            return "done"
        end)
        assert(coroutine.resume(thread))
        local ok, checkpoint = coroutine.resume(thread)
        assert(ok and checkpoint == "recovered")
        local finished, result = coroutine.resume(thread)
        assert(finished and result == "done")
    else
        run()
    end
    local expected = resumed and 194 or 195
    assert(outer_depth == expected)
    assert(inner_depth == expected - 1)
    if deepest then assert(deepest_depth == expected - 2) end
    assert(handler_depth == expected - native_frames)
end

for _, resumed in ipairs{false, true} do
    check(table.sort, string.gsub, resumed, table.sort)
    for _, outer in ipairs{table.sort, string.gsub} do
        for _, inner in ipairs{table.sort, string.gsub} do
            check(outer, inner, resumed)
        end
    end
end
