collectgarbage("incremental")

local weak = setmetatable({}, {__mode = "v"})
local both = setmetatable({}, {__mode = "kv"})
local not_weak = setmetatable({}, {__mode = 123})
local long_mode = setmetatable({}, {__mode = ("x"):rep(60) .. "v"})
for i = 1, 8 do weak["key" .. i] = {} end
weak[("key"):rep(40)] = ("value"):rep(40)
both[{}] = {}
both[("retained"):rep(20)] = "text"
not_weak[1], long_mode[1] = {}, {}
collectgarbage("collect")
print(weak.key1, #weak[("key"):rep(40)], both[("retained"):rep(20)],
    type(not_weak[1]), long_mode[1])

local first = setmetatable({}, {__mode = "k"})
local second = setmetatable({}, {__mode = "k"})
local root = {}
do
    local intermediate, leaf = {}, {}
    first[root] = intermediate
    second[intermediate] = leaf
    second[{}] = root
    second[{}] = 42
    second.label = 42
    first[{}] = {}
    first[1], first[3] = {}, root
    weak[1], weak[2] = intermediate, leaf
end
local stable = setmetatable({named = root, scalar = 42, [{}] = 1, [false] = 2}, {__mode = "v"})
local own_key = {[{}] = 42}
do
    local deleted = {}
    stable[deleted], own_key[deleted] = 1, 1
    stable[deleted], own_key[deleted] = nil, nil
end
local array_keys = setmetatable({nil, false, root, {}}, {__mode = "k"})
collectgarbage("collect")
print(stable.named == root, own_key[next(own_key)])
print(first[root] == weak[1], second[weak[1]] == weak[2], type(weak[2]), type(first[1]),
    array_keys[2], array_keys[3] == root, type(array_keys[4]))

-- A closure can outlive the thread whose open upvalues it captures.
local captured, strong
do
    local co = coroutine.create(function()
        local x, n, already_marked = {42}, 7, {1}
        weak[3] = x
        coroutine.yield(function() return x[1], n, already_marked[1] end, already_marked)
    end)
    local ok
    ok, captured, strong = coroutine.resume(co)
    assert(ok)
end
collectgarbage("collect")
print(weak[3][1], strong[1], captured())
local next_char = string.gmatch("ab", ".")
local retained = string.gmatch("cd", ".")
assert(debug.setupvalue(retained, 1, 42) ~= nil)
collectgarbage("collect")
local _, scalar = debug.getupvalue(retained, 1)
print(next_char(), scalar)

-- Revoking a finalizer before collection skips its call. Replacing the
-- metatable twice before collection must not enqueue the object twice.
local finalized = 0
local removed = {__gc = function() finalized = finalized + 100 end}
local final = {__gc = function() finalized = finalized + 1 end}
do
    local a = setmetatable({}, removed)
    local b = setmetatable({}, final)
    setmetatable(b, final)
end
removed.__gc = nil
collectgarbage("collect")
print(finalized)

-- Reach a weak-value hash table for the first time while marking an
-- object that is pending finalization.
do
    local only = setmetatable({[{}] = {}}, {__mode = "v"})
    local owner = setmetatable({only}, {__gc = function(t) print(next(t[1]) == nil) end})
end
collectgarbage("collect")

-- Exercise minor collections with a remembered old table, then force
-- a major collection to finish any cycle already in progress.
collectgarbage("generational")
collectgarbage("param", "minormajor", 0)
local old = {false}
local remembered = setmetatable({false}, {__mode = "v"})
local newest = {}
collectgarbage("collect")
setmetatable(newest, final)
old[1] = {42}
remembered[1] = {}
old[2] = {}
for _ = 1, 2 do collectgarbage("step", 100000) end
setmetatable(old[2], final)
for _ = 1, 2 do collectgarbage("step", 100000) end
print(old[1][1], remembered[1] == nil, type(newest))
collectgarbage("param", "minormajor", 1)
local keep = {}
for i = 1, 200 do keep[i] = {i} end
collectgarbage("step", 100000)
collectgarbage("collect")
print(keep[200][1])
keep = nil

collectgarbage("incremental")
collectgarbage("param", "stepsize", 64)
collectgarbage("stop")
for _ = 1, 180 do collectgarbage("step", 0) end
collectgarbage("collect")
collectgarbage("step", 0)
collectgarbage("collect")
print(captured())

-- Replace an open slot during incremental marking, after its owning
-- coroutine is no longer reachable. Exercise several mark boundaries.
for boundary = 1, 24 do
    collectgarbage("collect")
    local fn
    do
        local thread = coroutine.create(function()
            local val = {}
            coroutine.yield(function() return val end)
        end)
        local ok
        ok, fn = coroutine.resume(thread)
        assert(ok)
    end
    for _ = 1, boundary do collectgarbage("step", 0) end
    debug.setupvalue(fn, 1, {42})
    for _ = 1, 80 do if collectgarbage("step", 0) then break end end
    assert(fn()[1] == 42)
end
print("retained open slot")

-- A finalizer installed during sweep can move the object immediately
-- before the sweep cursor. Leave a dead allocation behind it.
for boundary = 1, 100 do
    collectgarbage("collect")
    local dead = {}
    local live = {}
    dead = nil
    for _ = 1, boundary do collectgarbage("step", 0) end
    setmetatable(live, final)
end
collectgarbage("collect")

_G.gc_boundary = setmetatable({}, {__gc = function()
    setmetatable({}, {__gc = function() print("unexpected second finalizer") end})
    print("close finalizer")
end})
