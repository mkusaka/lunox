-- A protected failure leaves its original success flag and error object
-- below the two returned values. xpcall also retains both functions.
local function protected_returns(resumable)
    local token, result, held = {}, {}, {}
    local function live(x)
        if resumable then assert(coroutine.yield(x) == x) end
        return x
    end
    local function failure(x)
        error(live(x), 0)
    end
    local function handle(e)
        assert(e == token)
        return result
    end
    local function bad()
        error("broken", 0)
    end
    local target, handler, expected, returned
    local function hook()
        local info = debug.getinfo(2, "fr")
        if info.func ~= xpcall and info.func ~= pcall then return end
        local offset = info.func == xpcall and 2 or 0
        if offset > 0 then
            assert(select(2, debug.getlocal(2, 1)) == target)
            assert(select(2, debug.getlocal(2, 2)) == handler)
        end
        if expected ~= token then
            assert(select(2, debug.getlocal(2, offset + 1)) == true)
            assert(select(2, debug.getlocal(2, offset + 2)) == expected)
            offset = offset + 2
        end
        assert(info.ftransfer == offset + 1 and info.ntransfer == 2)
        assert(select(2, debug.getlocal(2, offset + 2)) == expected)
        -- The saved failure copy and returned copy are independent.
        if offset ~= 0 then assert(debug.setlocal(2, offset, held)) end
        assert(select(2, debug.getlocal(2, offset + 2)) == expected)
        returned = returned + 1
    end
    local function run()
        returned = 0
        debug.sethook(hook, "r")
        target, handler, expected = live, handle, token
        local ok, value = xpcall(live, handle, token)
        assert(ok and value == token)
        target, expected = failure, result
        ok, value = xpcall(failure, handle, token)
        assert(not ok and value == result)
        expected = held
        ok, value = pcall(failure, held)
        assert(not ok and value == held)
        if not resumable then
            handler, expected = bad, "error in error handling"
            ok, value = xpcall(failure, bad, token)
            assert(not ok and value == expected)
        end
        debug.sethook()
        assert(returned == (resumable and 3 or 4))
    end
    if resumable then
        local co = coroutine.create(run)
        local ok, next_value = coroutine.resume(co)
        for _, v in ipairs({token, token, held}) do
            assert(ok and next_value == v)
            collectgarbage("collect")
            ok, next_value = coroutine.resume(co, v)
        end
        assert(ok and coroutine.status(co) == "dead")
    else
        run()
    end
end
protected_returns(false)
protected_returns(true)
