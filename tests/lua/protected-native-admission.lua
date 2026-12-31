for _, resumed in ipairs{false, true} do
    local entries, handlers = 0, 0
    local function handler(reason)
        handlers = handlers + 1
        assert(reason == "C stack overflow", reason)
        return "handled"
    end
    local function recurse()
        entries = entries + 1
        local _, result = xpcall(recurse, handler)
        return result
    end
    local function run()
        assert(recurse() == "handled")
        assert(entries == (resumed and 197 or 198), entries)
        assert(handlers == 1, handlers)
    end
    if resumed then
        local ok, reason = coroutine.resume(coroutine.create(run))
        assert(ok, reason)
    else
        run()
    end
end
