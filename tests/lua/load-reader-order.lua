-- Protected loads keep source positions and tracebacks out of the output.
-- Report how often a reader runs, the native depth left at each call and
-- the outcome. Lua requests input only as the parser consumes it.
local function probe()
    local ok, depth = pcall(probe)
    if ok then return depth + 1 end
    assert(depth:find("C stack overflow", 1, true))
    return 0
end

-- Collapse runs of equal depths, so that one-byte pieces stay readable.
local function runs(trace)
    local out, i = {}, 1
    while i <= #trace do
        local first = i
        while trace[i + 1] == trace[first] do i = i + 1 end
        out[#out + 1] = trace[first] .. "x" .. i - first + 1
        i = i + 1
    end
    return table.concat(out, " ")
end

local depths = true
local function check(label, pieces, ...)
    local trace = {}
    local calls = 0
    local _, chunk, message = pcall(load, function()
        calls = calls + 1
        if depths then trace[calls] = probe() end
        local piece = pieces[calls]
        if type(piece) == "function" then piece = piece() end
        return piece
    end, "=reader", "t")
    print(label, calls, runs(trace), message or "ok")
    if chunk and select("#", ...) > 0 then print(pcall(chunk, ...)) end
end

local function unexpected() error("unexpected refill", 0) end

local function bytes(text)
    local pieces = {}
    for i = 1, #text do pieces[i] = text:sub(i, i) end
    return pieces
end

local valid = {
    ([===[--[==[ignored ]=] text]==]
local x = {a = 0x1p+2, [2] = "\u{41}\x42\z  C\100\
", 3; b = .5e-1}
local function f(y) return (y .. [==[
D]=]==]) end -- comment
return f(x[2]) .. x.a .. x[1]]===]):gsub("\n", "\r\n"),
    "local a, b, c = 1, 2 a, b, c = c, a, b; return a, b, c ",
    "local t = {f = function(s, ...) return ... end} t.x, t.y, t[1], t.z = 1, 2, 3 return t:f(t.x, t.y)",
    "return 1 .. 2 .. 3 .. 4, 2 ^ 3 ^ 2, - - 1, not not nil, #'abc' + 1 * 2 // 3 - ~4 ",
    "return 1 + 2 * 3 < 4 << 1 and 5 >= 6 or 7 ~= 8 == true, (((9))) ",
    "local n = 0 for i = 1, 3, 1 do n = n + i end for k, v in pairs{1} do n = n + v end return n ",
    "local n = 3 while n > 0 do n = n - 1 if n == 1 then break elseif n == 5 then else end end repeat local m = n until m == n return n ",
    "goto a; do local x <const> = 1 local y <close> = nil end ::a:: ::b:: ; ::c:: return (function() end)() ",
    "global print, load; global<const> * ; global function f() end local global = 1 global = 2 return global ",
    "local function f(...t) return t.n end return f(1, 2), type'x', #type{}, ('x'):rep(2) ",
    "return",
    "return;",
    "",
}
for i, source in ipairs(valid) do
    -- One-byte pieces below measure the depth at each of these boundaries.
    depths = false
    for at = 1, #source - 1 do
        check(i .. ":" .. at, {source:sub(1, at), source:sub(at + 1)})
    end
    depths = true
    check(i .. " bytes", bytes(source), "argument")
end

-- Each error is final in its own piece and also with one-byte pieces.
local invalid = {
    "@ ", "return @ ", "1xyz ", "return 0x ", "return 3..4 ", "return 1e+ ",
    "return '\\q' ", "return '\\300' ", "return '\\xg1' ", "return '\\u{110000000}' ",
    "return '\\u{} ' ", "return '\\u4' ", "return 'a\n' ", "return [=x ", "--[=[ open", "return [==[ open]=]", "return 'open",
    ") ", "local = ", "return ; nil ", "return 1 2 ", "x ", "x.y ", "x = = ", "x() = 1 ", "(x) ", "x: ", "x:y ", "x, y() = 1 ",
    "break ", "do break end ", "goto a ", "goto 1 ", "::a:: ::a:: ", "do goto a; local x ::a:: x = 1 end ",
    "if x do ", "if x then else elseif ", "while x then ", "for 1 ", "for a do ", "for a = 1 do ", "for a, b = 1 ", "for a in b, ",
    "repeat end ", "function 1 ", "function f.1 ", "function f( 1 ", "function f(a, ) ", "function f(...) end end ",
    "local x <const> = 1; x = 2 ", "local x <other> = 1 ", "local x <close>, y <close> = 1 ", "local function 1 ",
    "return {1 2} ", "return {[1] 2} ", "return {a = } ", "return {1,, 2} ", "return (1 ", "return f(1 ", "return f(1; ",
    "function f() return ... end ", "return function() end end ", "return not ", "return 1 + ", "return 1 .. ", "return a.1 ", "return a[1 ",
    "global x <close> ", "global x = 1 ", "global x; y = 1 ", "global <const> x; x = 1 ", "global function 1 ",
    "\nreturn (1,\n2 ", "do\n\nreturn 1\n) ", "f'x' 1 ", "f{} = 1 ",
}
for _, source in ipairs(invalid) do
    check("first " .. source, {source, unexpected})
    check("later " .. source, {"do ", source, unexpected})
    check("bytes " .. source, bytes(source))
end

check("raw at boundary", {"return @", " ", unexpected})
check("nil", {"return 42", nil, unexpected}, 1)
check("empty", {"return 42 ", "", unexpected}, 1)
check("empty first", {"", unexpected}, 1)
check("nil first", {nil, unexpected}, 1)
check("number", {"return ", 42}, 1)
check("non-string first", {false, unexpected})
check("non-string later", {"return ((", {}, unexpected})
check("raises first", {function() error("reader failed", 0) end, unexpected})
check("raises later", {"return ((42 ", function() error("refill failed", 0) end, unexpected})
check("raises object", {"return ", function() error(nil) end, unexpected})
check("nested", {"return ((", function()
    check("inner", {"return ", "42 "}, 1)
    check("inner error", {"return {", ") ", unexpected})
    return "42))"
end}, 1)
check("cannot yield", {"return ", function() print(coroutine.isyieldable()) return "1" end}, 1)

local co = coroutine.create(function()
    check("coroutine", {"return ((", function() print(coroutine.isyieldable()) return "1))" end}, 1)
    check("yield", {"return ", coroutine.yield, unexpected})
end)
assert(coroutine.resume(co) and coroutine.status(co) == "dead")

-- The message handler runs below the parser frames, too.
for _, last in ipairs{{}, function() error("raised", 0) end} do
    for _, prefix in ipairs{"", "return ", "return (((("} do
        local calls = 0
        print(prefix, xpcall(load, function(message) return message .. probe() end, function()
            calls = calls + 1
            if calls == 1 and prefix ~= "" then return prefix end
            local piece = last
            if type(piece) == "function" then piece = piece() end
            return piece
        end, "=reader"))
    end
end

-- Nested loads inside active parser frames share one native budget.
for _, prefix in ipairs{"return ", "return ((((", "return {function() do a = "} do
    local function descend(level)
        local calls = 0
        local chunk, message = load(function()
            calls = calls + 1
            if calls == 1 then return prefix end
            io.write(level, ":", probe(), " ")
            if level < 5 then descend(level + 1) end
        end, "=nested")
        io.write(chunk and "ok" or message, "\n")
    end
    descend(1)
    coroutine.wrap(descend)(1)
end
print(probe())

-- Every refill sees the environment slot that load finally installs.
do
    local calls = 0
    local chunk = assert(load(function()
        calls = calls + 1
        if calls == 1 then return "return marker " end
        assert(debug.setlocal(2, 4, {marker = "late"}))
    end, "=reader", "t", {marker = "early"}))
    print(chunk())
end
