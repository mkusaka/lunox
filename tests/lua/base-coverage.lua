-- Base conversions distinguish missing digits, invalid digits and trailing bytes.
print(tonumber(" \t-Z ", 36), tonumber("+A", 16), tonumber("!1", 10),
      tonumber("b", 10), tonumber("1\0", 10), tonumber("1\0"), tonumber(false))
print(tonumber("18446744073709551617", 10), pcall(tonumber, "2", 37))

-- A binary function need not have an environment upvalue.
local dumped = string.dump(function() return 7 end)
print(assert(load(dumped, "=noenv", "b", {}))())
print(pcall(load, dumped, nil, "bB"))

local name = os.tmpname()
local function write(contents)
    local file = assert(io.open(name, "w"))
    assert(file:write(contents))
    assert(file:close())
end
write('return answer')
print(assert(loadfile(name))(), assert(loadfile(name, "t", {answer = 42}))())
write('coroutine.yield("from file"); return 43')
local co = coroutine.create(function() return dofile(name) end)
print(coroutine.resume(co))
print(coroutine.resume(co))
write('local =')
local ok, why = pcall(dofile, name)
local first, last = assert(why:find(name, 1, true))
print(ok, why:sub(1, first - 1) .. "<file>" .. why:sub(last + 1))
assert(os.remove(name))
local missing, detail = loadfile(name)
ok, why = pcall(dofile, name)
assert(not ok and missing == nil and why == detail)
first, last = assert(detail:find(name, 1, true))
print(detail:sub(1, first - 1) .. "<file>" .. detail:sub(last + 1))

-- All these operations call lua_gc while a finalizer is running.
local function finalize()
    for _, op in ipairs{"count", "step", "isrunning", "generational", "incremental", "stop"} do
        print(op, collectgarbage(op))
    end
end
setmetatable({}, {__gc = finalize})
collectgarbage()
