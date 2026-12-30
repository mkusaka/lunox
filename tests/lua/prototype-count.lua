-- An independently loaded closure owns a separate prototype. Compare
-- the last two loads so one-off stack growth and string interning cancel.
collectgarbage("stop")
local load, dump, collect = load, string.dump, collectgarbage
local function check(chunk, expected)
    local warm = assert(load(chunk, "=a"))
    collect("collect")
    collect("count")
    local first = assert(load(chunk, "=a"))
    collect("collect")
    local start = collect("count")
    local second = assert(load(chunk, "=a"))
    collect("collect")
    local delta = (collect("count") - start) * 1024
    assert(warm ~= first and first ~= second and delta == expected, delta)
end
local f = assert(load("", "=a"))
check("", 234)
check(dump(f), 234)
check(dump(f, true), 232)

-- Long source names are shared by nested prototypes, not interned
-- across independent decodes. The 64-byte source costs 32 + 64 + 1.
local body = "return function() return function() end end"
local long = string.rep("x", 64)
local short_dump = dump(assert(load(body, "=a")))
local long_dump = dump(assert(load(body, long)))
check(short_dump, 536)
check(long_dump, 633)
