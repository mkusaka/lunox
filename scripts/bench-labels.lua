-- Run with both release binaries on the same host. Time compilation only.
local function bench(with_gotos)
    local lines = {}
    for i = 1, 10000 do
        local name = "label_" .. i
        -- Lua parses runs of adjacent labels recursively.
        lines[i] = (with_gotos and "goto " .. name .. "; " or "") .. "::" .. name .. ":: a = 0"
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
    print(string.format("10000 labels%s: median %.3f ms CPU", with_gotos and " with gotos" or "", samples[4] * 1000))
end

bench(false)
bench(true)
