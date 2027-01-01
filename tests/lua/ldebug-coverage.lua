local function inspect(f)
    local d = debug.getinfo(f, "lnLurtS")
    local lines = {}
    for line in pairs(d.activelines or {}) do lines[#lines + 1] = line end
    table.sort(lines)
    print(d.what, d.currentline, d.istailcall, d.nparams, d.isvararg,
        d.nextraargs, d.ftransfer, d.ntransfer, d.namewhat, table.concat(lines, ","))
end
local padding = ("\n"):rep(200)
local f = assert(load("local x = 1;" .. padding .. "return x", "=lines"))
inspect(f)
inspect(assert(load("return function(a)" .. padding .. "return a end", "=lines"))())
inspect(assert(load(string.dump(f, true))))
inspect(print)
inspect(coroutine.wrap(function() end))
print(debug.getlocal(print, 1), debug.getlocal(1, 10000), debug.getlocal(0, 0))
print(debug.getinfo(0, "l").currentline)
print(assert(load("return debug.getinfo(1, 'l').currentline", "=line"))())
local function at_tail()
    local d = debug.getinfo(1, "nt")
    return d.istailcall, d.name, d.namewhat
end
local function tail() return at_tail() end
print(tail())

local function name()
    local d = debug.getinfo(2, "n")
    print(d.name, d.namewhat)
end
local meta = {}
for _, key in ipairs {"__newindex", "__concat", "__eq", "__lt", "__le"} do
    meta[key] = function() name(); return false end
end
local t = setmetatable({}, meta)
t.field = 1
local result = t .. "x"
result = t == {}
result = t < 4
result = 4 <= t

local hook_info
local function hook()
    debug.sethook()
    hook_info = debug.getinfo(1, "n")
end
assert(load("debug.sethook(...)\nreturn 1", "=hook"))(hook, "l")
print(hook_info.name, hook_info.namewhat)

do
    local finalizer = setmetatable({}, {__gc = function() name() end})
end
collectgarbage("collect")

local bad = {
    "return (1.25)()",
    "local q = ''; return q()",
    "return 'x' .. {}",
    "return setmetatable({}, {__index = false})[1]",
    "local a <close> = 1",
}
for _, code in ipairs(bad) do print(pcall(assert(load(code, "=symbol")))) end
local label = ("upvalue_"):rep(6)
local capture = assert(load(("local %s = nil; return function() return %s.field end")
    :format(label, label), "=symbol"))()
print(pcall(capture))
print(pcall(assert(load("return value", "=symbol", "t", false))))
print(pcall(assert(load(string.dump(capture, true), nil, "b", nil))))
local call = assert(load(("local %s = nil; return function() return %s() end")
    :format(label, label), "=symbol"))()
print(pcall(call))
print(pcall(assert(load(string.dump(call, true), nil, "b", nil))))
local down = assert(load("local a, b; a = b; return a()", "=move"))
print(pcall(assert(load(string.dump(down, true)))))
local read = assert(load(("local %s = ...; return function() %s.field() end")
    :format(label, label), "=symbol"))({field = function() name() end})
read()
local stripped = assert(load(string.dump(read, true), nil, "b", {field = function() name() end}))
stripped()
local function get_name() name() end
local via_upvalue = assert(load("local report = ...; return function() report() end", "=upcall"))(get_name)
via_upvalue()
assert(load(string.dump(via_upvalue, true), nil, "b", get_name))()

local handler_name
xpcall(assert(load("for x = {}, 1 do end", "=numeric")), function()
    handler_name = debug.getinfo(1, "n").namewhat
end)
print(handler_name)

local body = {"local sink, define = ...; if sink then "}
for i = 1, 131072 do body[#body + 1] = ("sink'%d';"):format(i) end
body[#body + 1] = "end; if define then global name = 1 else return ('wide constant')() end"
local wide = assert(load(table.concat(body), "=wide", "t", {name = true}))
debug.sethook(function() end, "", 10000)
print(pcall(wide, nil, true))
print(pcall(wide, nil, false))
debug.sethook()

local fail = assert(load("local x = 0; " .. ("x=x+1;"):rep(64) .. " error(0)"))
local function run_hooked()
    debug.sethook(function() end, "l")
    return pcall(fail)
end
local ok = run_hooked()
debug.sethook()
print(ok)

-- Turning hooks off inside a large count callback skips the return-time
-- oldpc update. The interrupted short frame still holds the line mask.
local disable = assert(load("return function(event) if event == 'count' then local x = 0; "
    .. ("x=x+1;"):rep(64) .. " debug.sethook() end end"))()
print(assert(load("debug.sethook(...)\nreturn 42", "=short"))(disable, "l", 1))
