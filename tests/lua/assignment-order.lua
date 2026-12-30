local weak = setmetatable({}, {__mode="v"})
local function pair()
    local a, b = {}, {}
    weak[1], weak[2] = a, b
    return a, b
end
local function replace()
    local edits = 0
    for i = 1, 20 do
        local name, v = debug.getlocal(2, i)
        if not name then break end
        if v == weak[1] then
            assert(debug.setlocal(2, i, 17))
            edits = edits + 1
        end
    end
    assert(edits == 1)
    collectgarbage()
    assert(weak[1] == nil and weak[2] == nil)
    return 23, 41
end
local function hidden(...)
    local a, b, c, d = pair(), replace(), ...
    assert(a == 17 and b == 23 and c == 31 and d == 37)
end
local function named(...args)
    local a, b, c, d
    a, b, c, d = pair(), replace(), ...
    assert(a == 17 and b == 23 and c == 31 and d == nil)
    args.n = 0
    a, b = pair(), replace(), ...
    assert(a == 17 and b == 23)
end
hidden(31, 37, 39)
named(31)
do
    local a, b, c = pair(), replace()
    assert(a == 17 and b == 23 and c == 41)
end

local trace = ""
local function key(k) trace = trace .. k; return k end
local function scalar() trace = trace .. "S"; return 11, 12 end
local function tail() trace = trace .. "T"; return 22, nil, 44, 55 end
local obj = setmetatable({}, {__newindex=function(t, k, v)
    trace = trace .. k .. tostring(v)
    if k == "stop" then error("stopped", 0) end
    rawset(t, k, v)
end})
obj[key("a")], obj[key("b")], obj[key("c")], obj[key("d")] = scalar(), tail()
assert(trace == "abcdSTd44cnilb22a11", trace)
trace = ""
local ok, err = pcall(function()
    obj[key("left")], obj[key("stop")], obj[key("right")] = tail()
end)
assert(not ok and err == "stopped" and trace == "leftstoprightTright44stopnil", trace)
assert(obj.left == nil and obj.right == 44)
trace = ""
local count = 0
local function none() count = count + 1 end
local x, y, z = scalar(), none()
assert(x == 11 and y == nil and z == nil and count == 1)
x, x, x = scalar(), tail()
assert(x == 11)
x, y = none(), 4, none()
assert(x == nil and y == 4 and count == 3)
x, y, z = scalar(), (tail())
assert(x == 11 and y == 22 and z == nil)
