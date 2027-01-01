-- Run with both release binaries on the same host. Time compilation only.
local lines = {}
for i = 1, 10000 do
    -- Lua parses runs of adjacent labels recursively.
    lines[i] = "::label_" .. i .. ":: a = 0"
end
local source = "local a\n" .. table.concat(lines, "\n") .. "\nreturn a + 42"
assert(assert(load(source))() == 42)

local samples = {}
for i = 1, 7 do
    local start = os.clock()
    local chunk = assert(load(source))
    samples[i] = os.clock() - start
    assert(chunk() == 42)
end
table.sort(samples)
print(string.format("10000 labels: median %.3f ms CPU", samples[4] * 1000))
