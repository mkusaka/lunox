local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

collectgarbage("stop")
local weak = setmetatable({}, {__mode = "v"})
local function tracked(key)
    local value = {}
    weak[key] = value
    return value
end

local function check(resumed)
    local failure, caught = {}, {}
    local callbacks = {}
    local callback_depth, handler_depth, unexpected
    local sequence = setmetatable({}, {
        __len = function()
            callbacks[#callbacks + 1] = "length"
            assert(debug.setlocal(2, 3, tracked("length")) == "(C temporary)")
            collectgarbage("collect")
            assert(weak.original == nil and weak.length ~= nil, "length edit")
            return 1
        end,
        __index = function(_, key)
            callbacks[#callbacks + 1] = "read"
            assert(key == 1)
            return tracked("shifted")
        end,
        __newindex = function(t, key, value)
            callbacks[#callbacks + 1] = "write"
            if key == 2 then
                assert(value == weak.shifted)
                rawset(t, key, value)
                assert(debug.setlocal(2, 3, tracked("write")) == "(C temporary)")
                collectgarbage("collect")
                assert(weak.length == nil and weak.write ~= nil, "shift edit")
                return
            end
            assert(key == 1 and value == weak.write and t[2] == weak.shifted)
            callback_depth = probe()
            error(failure, 0)
        end,
    })

    local available = probe()
    local ok, err = xpcall(table.insert, function(reason)
        if reason ~= failure then
            unexpected = reason
            return reason
        end
        handler_depth = probe()
        assert(debug.getinfo(4, "f").func == table.insert)
        collectgarbage("collect")
        local name, value = debug.getlocal(4, 3)
        assert(name == "(C temporary)" and value ~= nil and value == weak.write)
        assert(weak.original == nil and weak.length == nil and weak.shifted == sequence[2])
        return caught
    end, sequence, 1, tracked("original"))
    assert(not ok and err == caught, unexpected)
    assert(table.concat(callbacks, ",") == "length,read,write,write")
    collectgarbage("collect")
    assert(weak.write == nil and weak.shifted ~= nil and probe() == available)
    rawset(sequence, 2, nil)
    collectgarbage("collect")
    assert(next(weak) == nil)
    assert(callback_depth == (resumed and 194 or 195))
    assert(handler_depth == (resumed and 193 or 194))
    print(callback_depth, handler_depth)
end

-- A direct call consumes its temporary argument but preserves a separate local.
local function check_append()
    local destination = {}
    local append = setmetatable({}, {
        __len = function()
            assert(debug.setlocal(2, 1, destination) == "(C temporary)")
            assert(debug.setlocal(2, 2, tracked("append edited")) == "(C temporary)")
            collectgarbage("collect")
            assert(weak["append original"] == nil and weak["append edited"] ~= nil, "append edit")
            return 0
        end,
    })
    table.insert(append, tracked("append original"))
    assert(destination[1] == weak["append edited"] and destination[1] ~= nil)
    destination[1] = nil
    collectgarbage("collect")
    assert(next(weak) == nil)

    local keep = tracked("aliased")
    local alias = setmetatable({}, {
        __len = function()
            assert(debug.setlocal(2, 1, destination) == "(C temporary)")
            assert(debug.setlocal(2, 2, {}) == "(C temporary)")
            collectgarbage("collect")
            assert(weak.aliased ~= nil)
            return 0
        end,
    })
    table.insert(alias, keep)
    assert(keep == weak.aliased and destination[1] ~= keep)
end

check(false)
check_append()
local thread = coroutine.create(function()
    coroutine.yield("ready")
    check(true)
    check_append()
end)
local ok, status = coroutine.resume(thread)
assert(ok and status == "ready", status)
assert(coroutine.resume(thread))
