-- The 200-register local limit is checked as new locals enter scope.
local names = {}
for i = 1, 201 do names[i] = "v" .. i end
local function list(n) return table.concat(names, ",", 1, n) end
local function decl(n) return "local " .. list(n) .. "\n" end
local function bad(source, line, token, first)
    local fn, err = load(source, "=limit")
    assert(not fn)
    local scope = first and "function at line " .. first or "main function"
    assert(err == "limit:" .. line .. ": too many local variables (limit is 200) in "
        .. scope .. " near " .. token, err)
end
for _, source in ipairs{
    decl(200) .. "local c <const> = 1",
    "local c <const> = 1\n" .. decl(200),
    decl(197) .. "for v=1,1 do end",
    decl(196) .. "for v in f do end",
    "function f(...) " .. decl(199) .. " end",
    "function f(...v) " .. decl(199) .. " end",
    "function f(" .. list(200) .. ") end",
} do assert(load(source, "=limit")) end
bad(decl(201), 2, "<eof>")
bad(decl(200) .. "local c = 1\nreturn", 3, "'return'")
bad(decl(200) .. "local function f() end", 2, "'('")
bad(decl(198) .. "for v=1,1 do end", 2, "'end'")
bad(decl(199) .. "for v=1,1 do end", 2, "'do'")
bad(decl(197) .. "for v in f do end", 2, "'end'")
bad(decl(198) .. "for v in f do end", 2, "'do'")
bad(decl(196) .. "for v,w in f do end", 2, "'end'")
bad("function f(" .. list(200) .. ",...) end", 1, "')'", 1)
bad("function t:f(" .. list(200) .. ") end", 1, "')'", 1)
bad("\nfunction f(...) " .. decl(200) .. " end", 3, "'end'", 2)
bad("function f(...v) " .. decl(200) .. " end", 2, "'end'", 1)
