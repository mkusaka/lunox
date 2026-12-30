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
