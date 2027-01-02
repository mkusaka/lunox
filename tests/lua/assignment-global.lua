local collect = collectgarbage
local check, raw, put, meta = assert, rawget, rawset, setmetatable
local short, long = ("s"):rep(40), ("l"):rep(41)
do
    local original, replacement = {}, {}
    local _ENV = original
    meta(original, {__index = function() _ENV = replacement end})
    global first, lllllllllllllllllllllllllllllllllllllllll = 1, 2
    check(raw(original, long) == nil and replacement[long] == 2)
    check(replacement.first == 1)
end
do
    local original, during, after = {}, {}, {}
    local _ENV = original
    local function init()
        _ENV = during
        return 11, 22
    end
    meta(original, {__index = function() check(false) end})
    meta(during, {__index = function(_, k)
        check(k == long)
        _ENV = after
        collect()
    end})
    local function declare()
        global ssssssssssssssssssssssssssssssssssssssss, lllllllllllllllllllllllllllllllllllllllll = init()
    end
    declare()
    check(raw(original, long) == 22)
    check(raw(during, long) == nil and raw(during, short) == nil)
    check(raw(after, short) == 11)
end
do
    local original, replacement = {}, {}
    local _ENV = original
    local function change() _ENV = replacement; return 30, 40 end
    local function write()
        ssssssssssssssssssssssssssssssssssssssss, lllllllllllllllllllllllllllllllllllllllll = change()
    end
    write()
    check(original[long] == 40 and replacement[short] == 30)
end
do
    local original, replacement, t = {}, {}, {}
    local _ENV = original
    meta(original, {__index = function() _ENV = replacement end})
    meta(replacement, {__newindex = function(receiver, key, value)
        check(receiver == replacement)
        put(t, key, value)
    end})
    local function declare()
        global value = "new"
    end
    declare()
    check(raw(original, "value") == nil and t.value == "new")
end
do
    local old = debug.getmetatable(0)
    local t, set = {}, debug.setmetatable
    set(0, {__index = t, __newindex = t})
    do
        local _ENV = 42
        global result = 17
    end
    set(0, old)
    check(t.result == 17)
end


-- The definition check and the setter see the same pending RHS cells.
-- GET overwrites its scratch slot, not the value that will be stored.
do
    local first, second, final = {}, {}, {}
    local function produce() return first, 22 end
    local checks, stores = 0, 0
    local function inspect(_, name)
        checks = checks + 1
        local label, value = debug.getlocal(2, 1)
        local other, n = debug.getlocal(2, 2)
        assert(label == "(temporary)" and other == label and n == 22)
        if name == "right" then
            assert(value == first and debug.setlocal(2, 1, second))
        else
            assert(name == "left" and value == final)
        end
    end
    local function store(_, name, value)
        stores = stores + 1
        if name == "right" then
            local label, v = debug.getlocal(2, 1)
            assert(value == 22 and v == second)
            assert(debug.setlocal(2, 1, final) == label)
            collectgarbage()
        else
            assert(name == "left" and value == final)
            local label, scratch = debug.getlocal(2, 2)
            assert(label == "(temporary)" and scratch == nil)
        end
    end
    local check = assert
    local _ENV = setmetatable({}, {__index = inspect, __newindex = store})
    local function run() global left, right = produce() end
    run()
    check(checks == 2 and stores == 2)
end

-- Wide names have receiver and key slots for the eventual store.
-- Edits affect the write but the lookup checks the declared name.
do
    local original, redirect = {}, {}
    local name = string.rep("w", 41)
    local seen = false
    local function init()
        local lb, base = debug.getlocal(2, 1)
        local lk, key = debug.getlocal(2, 2)
        assert(lb == "(temporary)" and lk == lb and base == original and key == name)
        assert(debug.setlocal(2, 1, redirect))
        assert(debug.setlocal(2, 2, "edited"))
        return 9
    end
    local function check_name(_, key)
        assert(key == name)
        local _, value = debug.getlocal(2, 3)
        local _, check_base = debug.getlocal(2, 4)
        local _, check_key = debug.getlocal(2, 5)
        assert(value == 9 and check_base == original and check_key == name)
        assert(debug.setlocal(2, 3, 81))
        seen = true
    end
    local check, raw = assert, rawget
    local _ENV = setmetatable(original, {__index = check_name})
    local function declare()
        global wwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwwww = init()
    end
    declare()
    check(seen and redirect.edited == 81 and raw(original, name) == nil)
end

-- The current receiver decides whether the saved receiver is written.
do
    local protected = pcall
    local function probe(occupied)
        local saved, live = {}, {}
        local _ENV = saved
        local seen
        meta(saved, {__index = function() check(false) end})
        meta(live, {__index = function(receiver, key)
            check(key == long)
            seen = receiver
            if occupied then return 99 end
        end})
        local function init() _ENV = live; return 22 end
        local function declare()
            global lllllllllllllllllllllllllllllllllllllllll = init()
        end
        local ok, err = protected(declare)
        check(seen == live and raw(live, long) == nil)
        if occupied then
            local message = "global '" .. long .. "' already defined"
            check(not ok and raw(saved, long) == nil and err:sub(-#message) == message)
        else
            check(ok and raw(saved, long) == 22)
        end
    end
    probe(false)
    probe(true)
end
