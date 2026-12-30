-- Native result slots start after any arguments retained by the C
-- function. Lua's own hook table is visible just past the transfer.
local function native_slots()
    local registry = debug.getregistry()
    local function check(fn, prefix, count, ...)
        local arguments = table.pack(...)
        local calls, returns = 0, 0
        debug.sethook(function(event)
            local info = debug.getinfo(2, "fr")
            if info.func ~= fn then return end
            local n = arguments.n
            if event == "call" then
                calls = calls + 1
                assert(info.ftransfer == 1 and info.ntransfer == n)
            else
                returns = returns + 1
                assert(info.ftransfer == prefix + 1 and info.ntransfer == count)
                n = prefix
            end
            for j = 1, n do
                local key, v = debug.getlocal(2, j)
                assert(key == "(C temporary)" and v == arguments[j])
            end
            local slot = info.ftransfer + info.ntransfer
            local key, t = debug.getlocal(2, slot)
            assert(key == "(C temporary)" and t == registry._HOOKKEY)
            assert(debug.getlocal(2, slot + 1) == nil)
            assert(debug.setlocal(2, slot, "changed") == key)
            if fn == math.abs then collectgarbage("collect") end
            local _, changed = debug.getlocal(2, slot)
            assert(changed == "changed" and t == registry._HOOKKEY)
        end, "cr")
        local values = table.pack(fn(...))
        debug.sethook()
        assert(calls == 1 and returns == 1 and values.n == count)
        return values
    end
    assert(check(math.abs, 2, 1, -12, 47)[1] == 12)
    assert(check(type, 2, 1, 1, nil)[1] == "number")
    assert(check(math.floor, 0, 1, 5, 7)[1] == 5)
    assert(check(math.ceil, 1, 1, 5.5)[1] == 6)
    assert(check(math.modf, 0, 2, 6, 8)[2] == 0)
    assert(check(math.modf, 1, 2, 6.5)[2] == 0.5)
    local t = {42, 21}
    assert(check(table.unpack, 1, 2, t)[1] == 42)
    assert(check(table.unpack, 2, 1, t, 2)[1] == 21)
    assert(check(table.unpack, 4, 2, t, nil, 2, 99)[2] == 21)
    check(table.unpack, 3, 0, t, 1, 0)
    check(table.unpack, 1, 0, {})
end
native_slots()
assert(load(string.dump(native_slots)))()
assert(load(string.dump(native_slots, true)))()
-- Inspect a register frame, including its protected area after an open
-- return. Replacing the hook dispatcher's table must not edit arguments.
local function inspect_registers(binary)
    local registry = debug.getregistry()
    local function var(first, ...)
        return first + 1, ...
    end
    local function fixed(first)
        return first + 1
    end
    if binary then
        var = assert(load(string.dump(var)))
        fixed = assert(load(string.dump(fixed)))
    end
    local seen = {}
    local function nested(index, event)
        local thread = coroutine.running()
        local name, cell = debug.getlocal(thread, 3, index)
        assert(name == "(temporary)" and cell.tag == event)
        assert(debug.setlocal(3, index, {nested=event}) == name)
    end
    debug.sethook(function(event)
        local info = debug.getinfo(2, "fr")
        if info.func ~= fixed and info.func ~= var then return end
        local last, value = 0
        for i = 1, 24 do
            local name, v = debug.getlocal(2, i)
            if not name then break end
            last, value = i, v
        end
        assert(value == registry._HOOKKEY and last > 1, event)
        if event == "call" and info.func == fixed then
            assert(last > 7 and select(2, debug.getlocal(2, 7)) == 15)
        end
        if event == "call" or event == "return" then
            assert(last >= info.ftransfer + info.ntransfer)
        end
        assert(debug.setlocal(2, last, {tag=event}) == "(temporary)")
        if not seen[event] then collectgarbage("collect") end
        nested(last, event)
        local _, replacement = debug.getlocal(2, last)
        assert(replacement.nested == event)
        seen[event] = true
    end, "crl", 1)
    local result = fixed(9, 10, 11, 12, 13, 14, 15)
    local a, b, c = var(12, 13, 14)
    debug.sethook()
    assert(result == 10 and a == 13 and b == 13 and c == 14)
    assert(seen.call and seen["return"] and seen.count and seen.line)
end
inspect_registers(false)
inspect_registers(true)
print("native hook slots ok")
