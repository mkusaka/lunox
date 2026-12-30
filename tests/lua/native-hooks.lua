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
    assert(check(math.randomseed, 2, 2, 1, 2)[2] == 2)
    assert(check(math.random, 2, 1, 1, 1)[1] == 1)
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
    local weak = setmetatable({}, {__mode='v'})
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
        weak[1] = replacement
        seen[event] = true
    end, "crl", 1)
    local result = fixed(9, 10, 11, 12, 13, 14, 15)
    local a, b, c = var(12, 13, 14)
    debug.sethook()
    assert(result == 10 and a == 13 and b == 13 and c == 14)
    assert(seen.call and seen["return"] and seen.count and seen.line)
    collectgarbage("collect")
    assert(weak[1] == nil)
end
inspect_registers(false)
inspect_registers(true)
-- The variable part is exposed under negative local numbers before
-- the first instruction, separately from the fixed transfer prefix.
local function extra_arguments(fn)
    local hits = 0
    debug.sethook(function()
        local info = debug.getinfo(2, "fr")
        if info.func ~= fn then return end
        hits = hits + 1
        assert(info.ftransfer == 1 and info.ntransfer == 1)
        local k, x = debug.getlocal(2, -1)
        assert(k == "(vararg)" and x == 3)
        assert(debug.getlocal(2, -3) == nil)
        assert(debug.setlocal(2, -1, {v=81}) == k)
        assert(debug.setlocal(2, -2, 52) == k)
        collectgarbage("collect")
    end, "c")
    local a, b = fn(1, 3, nil)
    debug.sethook()
    assert(hits == 1 and a.v == 81 and b == 52)
end
for _, f in ipairs({
    function(first, ...) return ... end,
    function(first, ...v) return v[1], v[2] end,
}) do
    extra_arguments(f)
    extra_arguments(assert(load(string.dump(f))))
    extra_arguments(assert(load(string.dump(f, true))))
end
local function mutable_entry(fn, replace)
    local called, captured = false
    debug.sethook(function()
        local info = debug.getinfo(2, "fr")
        if info.func ~= fn then return end
        called = true
        local name, args = debug.getlocal(2, 2)
        assert(info.ftransfer == 1 and info.ntransfer == 1)
        assert(name == "values" or name == "(temporary)")
        assert(args.n == 2 and args[1] == 3 and args[2] == 5)
        assert(debug.getlocal(2, -1) == nil)
        if replace then
            captured = {81, 52, n=2}
            assert(debug.setlocal(2, 2, captured) == name)
        else
            captured = args
            args[1], args[2] = 81, 52
        end
        debug.sethook()
        collectgarbage("collect")
    end, "c")
    local t, a, b = fn(1, 3, 5)
    debug.sethook()
    assert(called and t == captured and a == 81 and b == 52)
end
local function named(first, ...values)
    return values, ...
end
for _, f in ipairs({named, assert(load(string.dump(named))), assert(load(string.dump(named, true)))}) do
    mutable_entry(f, false)
    mutable_entry(f, true)
end
-- Writing nil is distinct from leaving the prepared table untouched.
local function named_nil(f)
    local calls = 0
    debug.sethook(function()
        if debug.getinfo(2, "f").func ~= f then return end
        calls = calls + 1
        assert(debug.setlocal(2, 2, nil))
        debug.sethook()
    end, "c")
    local t = f(1, 2)
    debug.sethook()
    assert(calls == 1 and t == nil)
end
local function return_table(x, ...v)
    return v
end
named_nil(return_table)
named_nil(assert(load(string.dump(return_table))))
named_nil(assert(load(string.dump(return_table, true))))
print("native hook slots ok")
