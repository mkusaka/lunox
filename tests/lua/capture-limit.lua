-- The environment and explicit outer bindings count once per function.
local names = {}
for i = 0, 255 do names[i + 1] = "v" .. i end
local function span(first, last)
    return table.concat(names, ",", first + 1, last + 1)
end
local prefix = "local " .. span(0,127) .. "\n"
    .. "return function() local " .. span(128,255) .. "\n"
    .. "return function() local t={v0,v63,v64," .. span(0,254) .. "}\n"
local factory = assert(load(prefix .. "return v254 end end", "=captures"))
assert(factory()()() == nil)
for _, case in ipairs{
    {"return v255\nend end", 5, "end"},
    {"return v255+1 end end", 4, "+"},
    {"return print(v0) end end", 4, "("},
    {"v255=9 end end", 4, "="},
    {"return {v255,v1} end end", 4, ","},
} do
    local fn, err = load(prefix .. case[1], "=captures")
    assert(not fn)
    assert(err == "captures:" .. case[2] ..
        ": too many upvalues (limit is 255) in function at line 3 near '" .. case[3] .. "'", err)
end
