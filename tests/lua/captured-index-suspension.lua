local function exercise(mode, expected)
    local events = {}
    local failure, outer_failure = {}, {}

    local function receiver(name)
        local target = setmetatable({}, {
            __index = function(_, key)
                assert(key == "slot")
                events[#events + 1] = name
                assert(coroutine.yield(name) == "fail")
                error(failure)
            end,
        })
        return setmetatable({}, {__index = target})
    end

    local original, replacement = receiver("original"), receiver("replacement")
    local captured = original

    local function key()
        events[#events + 1] = "key"
        captured = replacement
        return coroutine.yield("key")
    end

    local closer = setmetatable({}, {
        __close = function(_, err)
            assert(err == outer_failure)
            events[#events + 1] = "close"
        end,
    })

    local function direct()
        local guard <close> = closer
        return captured[key()]
    end
    local function relocated()
        local guard <close> = closer
        local keys = {slot = "slot"}
        return captured[keys[key()]]
    end
    local function local_receiver()
        local guard <close> = closer
        local saved = captured
        return saved[key()]
    end
    local function relocated_reply()
        local guard <close> = closer
        local keys = setmetatable({}, {
            __index = function(_, missing)
                assert(missing == "missing")
                events[#events + 1] = "lookup"
                return coroutine.yield("lookup")
            end,
        })
        return captured[keys[key()]]
    end
    local body = ({direct, relocated, local_receiver, relocated_reply})[mode]

    local co = coroutine.create(function()
        return xpcall(body, function(err)
            assert(err == failure)
            events[#events + 1] = "handler"
            local ok, value = pcall(function() return 42 end)
            assert(ok and value == 42)
            return outer_failure
        end)
    end)

    local ok, value = coroutine.resume(co)
    assert(ok and value == "key")
    local prefix = "key,"
    if mode == 4 then
        ok, value = coroutine.resume(co, "missing")
        assert(ok and value == "lookup")
        prefix = prefix .. "lookup,"
    end
    ok, value = coroutine.resume(co, "slot")
    assert(ok and value == expected)
    local protected, err
    ok, protected, err = coroutine.resume(co, "fail")
    assert(ok and not protected and err == outer_failure)
    assert(table.concat(events, ",") == prefix .. expected .. ",handler,close")
    assert(coroutine.status(co) == "dead")
end

local from_chunk = assert(load(string.dump(exercise)))
for _, run in ipairs({exercise, from_chunk}) do
    run(1, "replacement")
    run(2, "replacement")
    run(3, "original")
    run(4, "replacement")
end

local function complete(parenthesized)
    local captured = {slot = "original"}
    local yield = coroutine.yield
    local function read()
        if parenthesized then
            return captured[(yield("key"))]
        end
        return captured[yield("key")]
    end

    local co = coroutine.create(read)
    local ok, value = coroutine.resume(co)
    assert(ok and value == "key")
    local redirected
    redirected = setmetatable({}, {
        __index = function(t, key)
            assert(t == redirected and key == "slot")
            assert(yield("lookup") == "complete")
            return "replacement", "discarded lookup reply"
        end,
    })
    captured = setmetatable({}, {__index = redirected})
    ok, value = coroutine.resume(co, "slot", "discarded key reply")
    assert(ok and value == "lookup")
    local result = table.pack(coroutine.resume(co, "complete"))
    assert(result.n == 2 and result[1] and result[2] == "replacement")
    assert(coroutine.status(co) == "dead")
end

for _, run in ipairs({complete, assert(load(string.dump(complete, true)))}) do
    run(false)
    run(true)
end
print("captured index suspension ok")
