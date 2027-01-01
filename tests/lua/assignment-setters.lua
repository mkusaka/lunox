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

local calls, token, marker = 0, {}, {}
local handler = setmetatable({}, {__newindex=function(_, key, value)
    calls = calls + 1
    assert(key == "right")
    assert(debug.setlocal(2, 1, marker))
    error(token, 0)
end})
local function results() return "initial", "last" end
local function attempt()
    handler.left, handler.right = results()
end
local function inspect(err)
    if err ~= token then return "wrong-error" end
    for depth = 1, 10 do
        local info = debug.getinfo(depth, "f")
        if not info then break end
        if info.func == attempt then
            local label, value = debug.getlocal(depth, 1)
            if value == marker and label == "(temporary)" then return marker end
            return value
        end
    end
    return "not-found"
end
local ok, err = xpcall(attempt, inspect)
assert(not ok and err == marker and calls == 1, tostring(err))

-- A call owns its result register. Relocatable keys leave the
-- receiver in the first slot even when their load is emitted first.
local original, replacement = {}, {}
local key = "before"
local function argument() return key end
local function pair2() return 33, 44 end
local key_first = false
local edit = setmetatable({}, {__newindex=function(_, k, v)
    assert(k == "last" and v == 44)
    local a, b = 1, 2
    if key_first then a, b = b, a end
    local la, base = debug.getlocal(2, a)
    local lb, index = debug.getlocal(2, b)
    assert(la == "(temporary)" and lb == la)
    assert(base == original and index == key)
    assert(debug.setlocal(2, a, replacement))
    assert(debug.setlocal(2, b, "after"))
    local label, value = debug.getlocal(2, 3)
    assert(label == la and value == 33)
    assert(debug.setlocal(2, 3, 55))
end})
local function test()
    original[key], edit.last = pair2()
    assert(original.before == nil and replacement.after == 55)
    replacement = {}
    key_first = true
    original[argument()], edit.last = pair2()
    assert(original.before == nil and replacement.after == 55)
end
test()

local alias, updated = {}, {}
local function switch()
    local label, base = debug.getlocal(2, 1)
    assert(label == "(temporary)" and base == alias)
    assert(debug.setlocal(2, 1, updated))
    return 1, 2, {}
end
local function conflict()
    alias.x, alias.y, alias = switch()
    assert(alias.x == nil and updated.x == 1 and updated.y == 2)
end
conflict()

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

-- Discharging a variable can invoke __index before a captured table
-- is read. The register slot of the key is nevertheless after the table.
do
    local before, after = {}, {}
    local t = before
    local env = setmetatable({}, {__index = function(_, name)
        assert(name == "missing")
        t = after
        return "selected"
    end})
    local function write()
        local _ENV = env
        t[missing] = 31
    end
    write()
    assert(after.selected == 31 and before.selected == nil)
end

-- An integer in [0,255] has no key register, including folded
-- expressions. A numerically equal float is still loaded separately.
do
    local t, expect = {}, nil
    local function inspect()
        local label, receiver = debug.getlocal(2, 1)
        local name, key = debug.getlocal(2, 2)
        assert(label == "(temporary)" and receiver == t)
        if expect == nil then
            assert(name == nil)
        else
            assert(name == label and key == expect and math.type(key) == math.type(expect))
        end
        return 17
    end
    local function fill()
        t[1+1] = inspect()
        t[1-1] = inspect()
        t[256-1] = inspect()
        t[true and (3*4)] = inspect()
        expect = 256
        t[255+1] = inspect()
        expect = -1
        t[1-2] = inspect()
        expect = 2.0
        t[1.0+1.0] = inspect()
    end
    fill()
    assert(t[2]==17 and t[0]==17 and t[255]==17 and t[12]==17 and t[256]==17 and t[-1]==17)
end

do
    local first, middle, last = {}, {}, {}
    local function base() return first end
    local env = setmetatable({}, {__index = function(_, key)
        local label, value = debug.getlocal(2,1)
        assert(label == "(temporary)")
        if key == "index" then
            assert(value == first)
            assert(debug.setlocal(2,1,middle))
            return "key"
        end
        assert(key == "rhs" and value == middle)
        local name, k = debug.getlocal(2,2)
        assert(name == label and k == "key")
        assert(debug.setlocal(2,1,last))
        assert(debug.setlocal(2,2,"updated"))
        collectgarbage()
        return 72
    end})
    local check = assert
    local _ENV = env
    local function store() base()[index] = rhs end
    store()
    check(last.updated == 72 and first.key == nil and middle.key == nil)
end

-- A relocated key's reply can replace the captured receiver before GETUPVAL.
do
    local before, after = {slot = "old"}, {slot = "new"}
    local base = before
    local function reply()
        base = after
        return "slot"
    end
    local key = setmetatable({}, {__index = reply, __add = reply})
    local function lookup(k) return base[k.value] end
    local function addition(k) return base[k + 1] end
    assert(lookup(key) == "new")
    base = before
    assert(addition(key) == "new")
end

-- A computed destination lives across later targets, the RHS and
-- setters. Nested writes must drain only their own operand suffix.
do
    local original, first, final = {}, {}, {}
    local function receiver() return original end
    local function key() return 7 end
    local function nested()
        local function cells() return first end
        local function pair()
            assert(select(2,debug.getlocal(2,3))==first)
            return 11,12
        end
        cells().x, cells().y = pair()
    end
    local later = setmetatable({}, {__newindex=function(_, name, v)
        assert(name=="last" and v==2)
        assert(select(2,debug.getlocal(2,1))==first)
        assert(select(2,debug.getlocal(2,2))==8)
        assert(debug.setlocal(2,1,final))
        assert(debug.setlocal(2,2,9))
        nested()
        collectgarbage()
        assert(select(2,debug.getlocal(2,1))==final)
        assert(debug.setlocal(2,3,42))
    end})
    local function rhs()
        assert(select(2,debug.getlocal(2,1))==original)
        assert(select(2,debug.getlocal(2,2))==7)
        assert(debug.setlocal(2,1,first))
        assert(debug.setlocal(2,2,8))
        return 1,2
    end
    local function store() receiver()[key()], later.last = rhs() end
    store()
    assert(next(original)==nil and first.x==11 and first.y==12 and final[9]==42)

    local function bad() error("stop",0) end
    local function abort() receiver()[key()],later.last=bad() end
    local function handler(message)
        assert(select(2,debug.getlocal(4,1))==original)
        assert(select(2,debug.getlocal(4,2))==7)
        assert(debug.setlocal(4,1,final))
        collectgarbage()
        assert(select(2,debug.getlocal(4,1))==final)
        return message
    end
    local ok,message=xpcall(abort,handler)
    assert(not ok and message=="stop")
    store()
end

-- Both indexed destinations reuse the one slot protecting i.
do
    local a,b={},{}
    local function edit()
        assert(select(2,debug.getlocal(2,4))==1)
        assert(debug.setlocal(2,4,4))
        return 10,20,3
    end
    local function assign(a,b)
        local i=1
        a[i],b[i],i=edit()
        return i
    end
    assert(assign(a,b)==3 and a[4]==10 and b[4]==20)
end

local callbacks = assert(load([==[

-- Arithmetic, lookup, unary and comparison callbacks run above the
-- full caller. CONCAT's second callback sees a shorter operand window.
do
    local a,b = {},{}
    local function outer(x,y) return x end
    local function inspect()
        assert(select(2,debug.getlocal(2,1))==outer)
        assert(select(2,debug.getlocal(2,2))==11)
        assert(debug.setlocal(2,2,42)=="(temporary)")
        collectgarbage()
        return 1
    end
    local count=0
    local function concat()
        count=count+1
        assert(select(2,debug.getlocal(2,1))==outer)
        if count==1 then
            assert(select(2,debug.getlocal(2,5))==a)
            assert(debug.setlocal(2,2,42))
        else
            assert(select(2,debug.getlocal(2,4))=="result")
            assert(debug.getlocal(2,5)==nil)
        end
        return "result"
    end
    setmetatable(a,{__add=inspect,__len=inspect,__index=inspect,
                    __unm=inspect,__lt=inspect,__concat=concat})
    local cases={
        function() return outer(11,a+b) end,
        function() return outer(11,#a) end,
        function() return outer(11,-a) end,
        function() return outer(11,a[1]) end,
        function() return outer(11,a.x) end,
        function() return outer(11,a<b) end,
        function() return outer(11,a..a..a) end,
    }
    for _,f in ipairs(cases) do
        count=0
        assert(f()==42)
    end
    assert(count==2)
end
]==], "=metamethod-frames"))
callbacks()
for _, strip in ipairs({false,true}) do
    assert(load(string.dump(callbacks,strip)))()
end
