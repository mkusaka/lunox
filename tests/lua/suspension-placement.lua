local function check_placement()
    -- A stripped chunk has no lines or names to compare.
    local stripped = debug.getinfo(1, "l").currentline < 0

    -- A new Lua frame must be able to charge on its first instruction.
    do
        local receiver = setmetatable({}, {__len = function() return 23 end})
        local ok, value = coroutine.resume(coroutine.create(function(x) return #x end), receiver)
        assert(ok and value == 23, value)
    end

    -- Named calls pay a level and the return does not leave that level outstanding.
    do
        local function depth()
            local ok, n = pcall(depth)
            return ok and n + 1 or 0
        end
        local co = coroutine.create(function()
            local caller = depth()
            local receiver = setmetatable({}, {__len = function()
                assert(depth() == caller - 1, "the named call did not take a native level")
                return 17
            end})
            for _ = 1, 3 do assert(#receiver == 17) end
            return "returned"
        end)
        local ok, value = coroutine.resume(co)
        assert(ok and value == "returned", value)
    end

    -- Synchronous recovery repays abandoned named calls before the closer.
    do
        local function depth()
            local ok, n = pcall(depth)
            return ok and n + 1 or 0
        end

        -- Enter xpcall inside the heap runner, not in the outer interpreter.
        local function check(n)
            if n > 0 then
                local result = check(n - 1)
                return result
            end
            local caller = depth()
            local closer
            local ok, why = xpcall(function()
                local guard <close> = setmetatable({}, {__close = function() closer = depth() end})
                local object = setmetatable({}, {__len = function() error("charged error", 0) end})
                return #object
            end, function(err) return err end)
            assert(not ok and why == "charged error", why)
            assert(closer == caller - 1, "recovery did not repay the discarded __len")
        end
        check(30)
    end

    -- The overflow from a normal close must keep the failing return site.
    do
        local closed = false
        local mt = {__close = function() closed = true; error("close called", 0) end}
        local function named(n)
            if n == 0 then local value <close> = setmetatable({}, mt); return 42 end
            local object = setmetatable({}, {__len = function() return named(n - 1) end})
            return #object
        end
        local close_line = debug.getinfo(named, "S").linedefined + 1
        local function heap(n)
            if n > 0 then local result = heap(n - 1); return result end
            local ok, err = xpcall(named, function(e) return e end, 196)
            assert(not ok and not closed)
            assert(stripped or tonumber(err:match(":(%d+): C stack overflow$")) == close_line, err)
        end
        heap(30)
    end

    -- At the physical stack limit, an xpcall return hook runs after repayment.
    do
        local function depth()
            local ok, n = pcall(depth)
            return ok and n + 1 or 0
        end

        local saw_handler, hook_depth
        local function handler()
            saw_handler = true
            return "handled"
        end
        local function body() error("C stack overflow", 0) end
        local function chain(n)
            if n == 0 then
                debug.sethook(function(event)
                    local info = debug.getinfo(2, "f")
                    if event == "return" and info and info.func == xpcall then
                        debug.sethook()
                        hook_depth = depth()
                    end
                end, "r")
                local ok, why = xpcall(body, handler)
                debug.sethook()
                return ok, why
            end
            local ok, why = chain(n - 1)
            return ok, why
        end
        local function pad(n)
            if n == 0 then return chain(4095 - 2 * 194) end
            local ok, a, b = pcall(pad, n - 1)
            assert(ok, a)
            return a, b
        end

        local resumed, ok, why = coroutine.resume(coroutine.create(pad), 194)
        assert(resumed and not ok and why == "handled" and saw_handler, why)
        assert(hook_depth and hook_depth > 0, "xpcall's return hook has no native level left")
    end

    -- Protection and failed Lua rows expose their actual arguments and registers.
    do
        local function handler(err) return err end
        local function body()
            local _, callable = debug.getlocal(2, 1)
            local _, message_handler = debug.getlocal(2, 2)
            assert(callable == body and message_handler == handler)
        end
        local ok, succeeded = coroutine.resume(coroutine.create(function()
            return xpcall(body, handler)
        end))
        assert(ok and succeeded)

        local failed = coroutine.create(function()
            local value, zero = 42, 0
            return value // zero
        end)
        assert(not coroutine.resume(failed))
        local name, value = debug.getlocal(failed, 0, 1)
        assert((stripped or name == "value") and value == 42)
    end

    -- A native-return hook still sees the protected call that owns the result.
    do
        local co = coroutine.create(function()
            local returned
            debug.sethook(function(event)
                if event == "return" and debug.getinfo(2, "f").func == pcall then
                    returned = true
                end
            end, "r")
            local ok, value = pcall(function() return 7 end)
            debug.sethook()
            assert(ok and value == 7 and returned)
        end)
        assert(coroutine.resume(co))
    end

    -- The synchronous wrapper restores its debugger rows when a call escapes.
    do
        local function recurse(n)
            if n == 0 then error('escape', 0) end
            local _ = recurse(n-1)
        end
        local function check()
            local function probe() local ok, d = pcall(probe); return ok and d+1 or 0 end
            local base=probe()
            for _=1,3 do
                local ok, err = pcall(recurse,80)
                assert(not ok and err=='escape',err)
                assert(debug.getinfo(1,'f').func==check,'stale debugger row')
                assert(probe()==base,'native depth changed')
            end
        end
        check()
    end

    -- Error closers still need the failing frame rooted while they run.
    do
        local weak = setmetatable({}, {__mode = "v"})
        local observed
        local function fail()
            local keep = {}
            weak[1] = keep
            local guard <close> = setmetatable({}, {__close = function()
                collectgarbage("collect")
                observed = weak[1] ~= nil
            end})
            error("close roots", 0)
        end
        local ok, reason = pcall(fail)
        assert(not ok and reason == "close roots", reason)
        assert(observed, "the failing frame must root its bindings during __close")
        collectgarbage("collect")
        assert(weak[1] == nil)
    end

    -- Collection visits the registers of parked activations.
    do
        local weak = setmetatable({}, {__mode = "v"})
        local co = coroutine.create(function()
            local value = {}
            weak[1] = value
            coroutine.yield()
            return value
        end)
        assert(coroutine.resume(co))
        collectgarbage("collect")
        assert(weak[1] ~= nil, "the stopped frame must retain its locals")
        local ok, value = coroutine.resume(co)
        assert(ok and value == weak[1])
    end

    -- A reset must remove the stopped frame from the debugger before its closer.
    do
        local body
        local closed
        local mt = {__close = function()
            for level = 1, 16 do
                local frame = debug.getinfo(level, "f")
                if not frame then break end
                assert(frame.func ~= body, "reset exposed a discarded row to its closer")
            end
            closed = true
        end}
        body = function()
            local resource <close> = setmetatable({}, mt)
            coroutine.yield()
        end
        local co = coroutine.create(body)
        assert(coroutine.resume(co))
        assert(coroutine.close(co))
        assert(closed)
    end

    -- The overflow location belongs to the failing instruction, not its caller.
    do
        local a, b = {}, {}
        local a_site, b_site, failing_site
        local function step_a()
            failing_site = a_site
            return #b
        end
        local function step_b()
            failing_site = b_site
            return #a
        end
        a_site = debug.getinfo(step_a, "S").linedefined + 2
        b_site = debug.getinfo(step_b, "S").linedefined + 2
        setmetatable(a, {__len = step_a})
        setmetatable(b, {__len = step_b})
        local resumed, err = coroutine.resume(coroutine.create(step_a))
        assert(not resumed and (stripped or tonumber(err:match(":(%d+): C stack overflow$")) == failing_site), err)
    end
end

check_placement()
assert(load(string.dump(check_placement)))()
