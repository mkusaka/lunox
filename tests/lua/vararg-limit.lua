local params, args = {}, {}
for i = 1, 198 do
    params[i] = "p"..i
    args[i] = "nil"
end
local fixed = table.concat(params, ",")
local call = " end return f("..table.concat(args, ",")..",17,23)"
for _, case in ipairs({
    {"...", "(...)"},
    {"...v", "v[1]"},
    {"...v", "v"},
    {"..._ENV", "_ENV"},
}) do
    local head = "local function f("..fixed..","..case[1]..") local z <const> = 41; "
    local selected = (case[2] == "v" or case[2] == "_ENV") and "one[1]" or "one"
    local src = head.."local one = "..case[2].."; return z + 1, "..selected..", ..."..call
    local f = assert(load(src))
    for _, fn in ipairs({f, assert(load(string.dump(f))), assert(load(string.dump(f, true)))}) do
        local a,b,c,d = fn()
        assert(a == 42 and b == 17 and c == 17 and d == 23)
    end
    local rejected, why = load(head.."local one,two = z, (...) "..call)
    assert(not rejected and why:find("too many local variables (limit is 200)", 1, true))
end

-- The irreducible direct-call frame has 199 permanent slots. It can
-- hold 55 explicit arguments plus a function, or one fewer for SELF.
for _, rest in ipairs({"...", "...v", "..._ENV"}) do
    local head = "local function f("..fixed..","..rest..") local z <const> = 41; return "
    for _, method in ipairs({false, true}) do
        local target = method and "p1:m(" or "p1("
        local value = method and "{m=function(...) return ... end}" or "function(...) return ... end"
        local function make(argc)
            return load(head..target..string.rep("z,", argc-1).."z) end return f("..value..")", "=frame")
        end
        local max = method and 54 or 55
        local f = assert(make(max))
        for _, fn in ipairs({f, assert(load(string.dump(f))), assert(load(string.dump(f, true)))}) do
            assert(select("#", fn()) == 55)
        end
        local rejected, why = make(max + 1)
        assert(not rejected and why:find("too many registers", 1, true))
    end
end

local header = "local function f("..fixed..",...values)\n local z <const> = 1\n return p1("..string.rep("z,",55)
local function error_at(tail, expected)
    local chunk, why = load(header..tail, "=slot")
    assert(not chunk and why == "slot:"..expected, why)
end
local prefix = ": too many registers (limit is 255) in function at line 1 near "
error_at("42) end", "3"..prefix.."'end'")
error_at("42)\nend", "4"..prefix.."'end'")
error_at("42); end", "3"..prefix.."';'")
error_at("42, name) end", "3"..prefix.."'name'")
error_at("42, 'quoted') end", "3"..prefix.."''quoted''")
error_at('42, "quoted") end', "3"..prefix..[['"quoted"']])
error_at("42,\n5) end", "4"..prefix.."'5'")
error_at("42, ...) end", "3"..prefix.."'...'")
error_at("...) end", "3"..prefix.."')'")
error_at("p1()) end", "3"..prefix.."'('")
error_at("p1 + 1) end", "3"..prefix.."'end'")
error_at("p1[2]) end", "3"..prefix.."'end'")
error_at("{}) end", "3"..prefix.."'{'")
error_at("function() end) end", "3"..prefix.."')'")
error_at("42 end", "3: ')' expected near 'end'")

local function main_error(src, what, near)
    local chunk, why = load(src, "=main")
    local limit = " (limit is 255) in main function near "
    assert(not chunk and why == "main:1: too many "..what..limit..near, why)
end
main_error("return f("..string.rep("x,",254).."x)", "registers", "<eof>")
main_error("return "..string.rep("x,",254).."x", "returns", "<eof>")
main_error("return "..string.rep("x,",255).."x", "registers", "<eof>")
main_error("return "..string.rep("x,",256).."x", "registers", "'x'")

-- Only the outer call's live prefix occupies registers during a
-- nested argument. Siblings release their private arguments on return.
local base = "local function f("..fixed..",...v)\n local z <const> = 1\n return p1("
local function nested(used, tail)
    local src = base..string.rep("z,",used)..tail..") end return f(function(...) return select('#', ...) end)"
    return load(src, "=nested")
end
for _, row in ipairs({
    {52, "p1(z,z),p1(z),p1()", 55},
    {52, "p1(p1(p1()))", 53},
    {54, "p1()", 55},
    {54, "(function() return p1(z,z) end)()", 55},
}) do
    local chunk = assert(nested(row[1], row[2]))
    assert(chunk() == row[3])
    assert(assert(load(string.dump(chunk)))() == row[3])
    assert(assert(load(string.dump(chunk, true)))() == row[3])
end
for _, row in ipairs({
    {54, "p1(1)", ")"}, {54, "p1(1,2)", "2"},
    {54, "p1:m()", "("}, {54, "p1:m(1)", "("},
    {54, "p1({})", "{"}, {54, "p1{x}", "{"},
    {54, "p1 'str'", ")"}, {54, "p1(1,...)", "..."},
    {54, "p1(p1())", "("}, {54, "p1(p1(1))", "("},
    {53, "p1(p1(p1()))", "("},
}) do
    local chunk, why = nested(row[1], row[2])
    assert(not chunk and why == "nested:3"..prefix.."'"..row[3].."'", why)
end
