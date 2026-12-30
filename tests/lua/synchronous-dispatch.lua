-- Named VM dispatch consumes a native level until the error handler
-- returns. Unwinding runs both closers at the protected caller's depth.
local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local base = probe()
assert(base == 197)
local function check_call() assert(probe() == base) end
local function check_meta() assert(probe() == base - 1) end
local t = setmetatable({}, {__call=check_call, __index=check_meta, __len=check_meta})
t()
local ignored = t.x
ignored = #t

for kind = 1, 4 do
    local log = {}
    local function record(name)
        log[#log + 1] = name .. probe()
    end
    local function guard(name)
        return setmetatable({}, {__close=function() record(name) end})
    end
    local function fail()
        local inner <close> = guard("inner")
        record("fail")
        error("bad", 0)
    end
    local function run()
        local outer <close> = guard("outer")
        local obj = setmetatable({}, {__add=fail, __close=fail})
        if kind == 1 then local sum = obj + obj
        elseif kind == 2 then for i in fail do end
        elseif kind == 3 then local closer <close> = obj
        else fail() end
    end
    local ok, msg = xpcall(run, function(err) record("handler") return err end)
    assert(not ok and msg == "bad")
    local expected = kind == 4 and "fail196,handler195" or "fail195,handler194"
    assert(table.concat(log, ",") == expected .. ",inner196,outer196")
    assert(probe() == base)
end
-- Cross the direct interpreter / heap stack boundary. The handler sees
-- all active __len calls. Error closers see none of the unwound calls.
local function nested(n)
    if n == 0 then
        local guard <close> = setmetatable({}, {
            __close=function() assert(probe() == base - 1) end
        })
        error("nested", 0)
    end
    local obj = setmetatable({}, {__len=function() return nested(n - 1) end})
    return #obj
end
for _, n in ipairs{0, 1, 10, 30, 75, 150} do
    local calls = 0
    local ok, msg = xpcall(nested, function(err)
        calls = calls + 1
        assert(probe() == base - 2 - n)
        return err
    end, n)
    assert(not ok and msg == "nested" and calls == 1)
    assert(probe() == base)
end
-- Retrying a failing message handler uses the active metamethod depth.
-- The overflow retry itself reaches the handler once before recovery.
local function retry_chain(n)
    if n == 0 then error("original", 0) end
    local receiver = setmetatable({}, {__len=function() return retry_chain(n - 1) end})
    return #receiver
end
for _, n in ipairs{0, 1, 7, 8, 9, 30, 150, 194, 195, 196, 197, 198} do
    local calls = 0
    local ok, value = xpcall(retry_chain, function(err)
        calls = calls + 1
        if err:find("C stack overflow", 1, true) then return "overflow" end
        error("retry", 0)
    end, n)
    assert(not ok and value == "overflow")
    assert(calls == math.max(1, base - n))
    assert(probe() == base)
end
print("synchronous dispatch ok")
