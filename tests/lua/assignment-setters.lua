-- The right-hand setter can edit a pending earlier store. Register
-- cells keep the replacement alive while a weak old value disappears.
local weak = setmetatable({}, {__mode = "v"})
local calls = 0
local receiver = setmetatable({}, {__newindex = function(_, k, v)
    calls = calls + 1
    if k == "first" then
        assert(v == weak[2] and v.changed)
        return
    end
    assert(k == "last" and v == 13)
    local edits = 0
    for i = 1, 12 do
        local label, old = debug.getlocal(2, i)
        if not label then break end
        if label == "(temporary)" and old == weak[1] then
            local replacement = {changed = true}
            weak[2] = replacement
            assert(debug.setlocal(2, i, replacement) == label)
            edits = edits + 1
        end
    end
    assert(edits == 1)
    collectgarbage()
    assert(weak[1] == nil and weak[2] ~= nil)
end})
local function pair()
    local value = {}
    weak[1] = value
    return value, 13
end
local function write()
    receiver.first, receiver.last = pair()
end
write()
assert(calls == 2)

local sparse = setmetatable({}, {__newindex = function(_, key, value)
    if key == "last" then
        assert(value == nil)
        assert(debug.setlocal(2, 1, 42) == "(temporary)")
    else
        assert(key == "first" and value == 42)
    end
end})
local function none() end
local function fill()
    sparse.first, sparse.last = none()
end
fill()

-- __newindex receives copies. Replacing any of the caller's computed
-- slots must not alter the arguments already passed to the callback.
do
    local receiver, redirect
    local seen = 0
    local function setter(t,k,v)
        assert(t==redirect and k==17 and v==23)
        local function read(i)
            local label, x = debug.getlocal(3,i)
            assert(label=="(temporary)")
            return x
        end
        assert(read(1)==receiver and read(2)==17 and read(3)==23)
        assert(debug.setlocal(2,1,{n=40}))
        assert(debug.setlocal(2,2,41))
        assert(debug.setlocal(2,3,42))
        collectgarbage()
        assert(read(1).n==40 and read(2)==41 and read(3)==42)
        assert(t==redirect and k==17 and v==23)
        seen=seen+1
    end
    redirect=setmetatable({}, {__newindex=setter})
    receiver=setmetatable({}, {__newindex=redirect})
    local function table_value() return receiver end
    local function key() return 17 end
    local function value() return 23 end
    local function store() table_value()[key()]=value() end
    store()
    assert(seen==1)
end
