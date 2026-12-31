local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

local function check(label, pieces, expected)
    local trace = {}
    local calls = 0
    local chunk, message = load(function()
        calls = calls + 1
        trace[calls] = probe()
        local piece = pieces[calls]
        if type(piece) == "function" then return piece() end
        return piece
    end, "=reader", "t")
    if chunk then assert(chunk() == expected) end
    print(label, calls, table.concat(trace, ","), message or "ok")
end

local source = ([===[--[==[ignored ]=] text]==]
local x = {a = 0x1p+2, [2] = "\u{41}\x42\z  C", 3}
local function f(y) return (y .. [==[D]==]) end
return f(x[2]) .. x.a .. x[1] -- end]===]):gsub("\n", "\r\n")
for i = 1, #source - 1 do
    check(i, {source:sub(1, i), source:sub(i + 1)}, "ABCD4.03")
end
local bytes = {}
for i = 1, #source do bytes[i] = source:sub(i, i) end
check("one byte", bytes, "ABCD4.03")
check("number at boundary", {"return 42"}, 42)
check("space at boundary", {"return 42 "}, 42)
check("punctuation at boundary", {"return 42;"}, 42)

local function unexpected() error("unexpected refill", 0) end
for _, bad in ipairs({"@ ", "1xyz ", '"\\q"', "[= ", ") ", "local = ", "return ; nil "}) do
    check("first " .. bad, {bad, unexpected})
    check("later " .. bad, {"do ", bad, unexpected})
end
check("raw at boundary", {"return @", " ", unexpected})
check("nil", {"return 42", nil, unexpected}, 42)
check("empty", {"return 42 ", "", unexpected}, 42)
check("non-string first", {false, unexpected})
check("non-string later", {"return ", {}, unexpected})
check("raises first", {function() error("reader failed", 0) end, unexpected})
check("raises later", {"return 42 ", function() error("refill failed", 0) end, unexpected})
check("numeric piece", {"return ", 42}, 42)
check("nested", {"return ", function()
    check("inner", {"return ", "42 "}, 42)
    return "42"
end}, 42)
local co = coroutine.create(function()
    check("cannot yield", {"return ", coroutine.yield, unexpected})
end)
assert(coroutine.resume(co) and coroutine.status(co) == "dead")
