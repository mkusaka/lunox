-- Run from fuzz/ with Lua 5.5.1. Compile named, project-owned text fixtures
-- without running them. Stable virtual source names keep chunks reproducible.
for _, name in ipairs({"closures", "numbers", "literals", "control"}) do
    local input = assert(io.open("corpus/source/" .. name .. ".lua", "rb"))
    local source = assert(input:read("a"))
    input:close()
    local fn = assert(load(source, "=" .. name, "t", {}))
    local output = assert(io.open("corpus/chunk/" .. name .. ".luac", "wb"))
    assert(output:write(string.dump(fn, name == "numbers")))
    assert(output:close())
end
