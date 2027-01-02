local function check(yielding, callable)
    local weak = setmetatable({}, {__mode = "v"})
    local calls, closed = 0, 0

    local function token(name)
        local value = {}
        weak[name] = value
        return value
    end

    local function make_closer()
        return setmetatable(token("closer"), {
            __close = function(self, err)
                assert(self == weak.closer)
                if err == nil then closed = closed + 1 end
            end,
        })
    end

    local generator
    local function iterator(state, control)
        calls = calls + 1
        assert(state == weak.state and control == weak.control)
        assert(select(2, debug.getlocal(2, 1)) == generator)
        assert(select(2, debug.getlocal(2, 2)) == weak.state)
        assert(select(2, debug.getlocal(2, 3)) == weak.closer)
        if yielding then
            coroutine.yield("iterator")
        else
            assert(debug.setlocal(1, 1, nil))
            assert(debug.setlocal(1, 2, nil))
        end
        assert(state == nil and control == nil)
        collectgarbage("collect")
        assert(weak.control == nil and weak.extra == nil)
        assert(weak.state and weak.closer and closed == 0)
        if calls == 1 then
            return token("control"), token("extra")
        end
    end

    generator = iterator
    if callable then
        generator = setmetatable({}, {
            __call = function(_, state, control) return iterator(state, control) end,
        })
    end

    local function loop()
        for control, extra in generator, token("state"), token("control"), make_closer() do
            assert(control == weak.control and extra == weak.extra)
        end
    end

    if yielding then
        local thread = coroutine.create(loop)
        for _ = 1, 2 do
            local ok, value = coroutine.resume(thread)
            assert(ok and value == "iterator", value)
            collectgarbage("collect")
            assert(weak.state and weak.closer and weak.control and weak.extra == nil)
            assert(debug.setlocal(thread, 1, 1, nil))
            assert(debug.setlocal(thread, 1, 2, nil))
            collectgarbage("collect")
            assert(weak.control == nil and weak.state and weak.closer)
        end
        local ok, message = coroutine.resume(thread)
        assert(ok, message)
        assert(coroutine.status(thread) == "dead")
    else
        loop()
    end
    assert(calls == 2 and closed == 1)
    collectgarbage("collect")
    assert(next(weak) == nil)
end

check(false)
check(false, true)
check(true)
print("generic iterator GC OK")
