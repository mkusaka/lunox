-- An independently loaded closure owns a separate prototype. Compare
-- the last two loads so one-off stack growth and string interning cancel.
collectgarbage("stop")
local load, dump, collect = load, string.dump, collectgarbage
local function amount(chunk)
    local warm = assert(load(chunk, "=a"))
    collect("collect")
    collect("count")
    local first = assert(load(chunk, "=a"))
    collect("collect")
    local start = collect("count")
    local second = assert(load(chunk, "=a"))
    collect("collect")
    local delta = (collect("count") - start) * 1024
    assert(warm ~= first and first ~= second)
    return delta
end
local function check(chunk, expected)
    local delta = amount(chunk)
    assert(delta == expected, delta)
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

-- Source names end at the first zero, including for nested prototypes.
for _,prefix in ipairs{"=chunk", "@foo", "", string.rep("x", 40), long} do
    local f = assert(load("return function() end", prefix .. "\0trailing"))
    for _,v in ipairs{f, f(), assert(load(dump(f)))} do
        assert(debug.getinfo(v, "S").source == prefix)
    end
end
local function hold()
 local label = string.rep("z",64)
 local keep={label}
 collectgarbage("collect")
 local function add()
   local a=collectgarbage("count")
   local f=assert(load("", label))
   collectgarbage("collect")
   local b=collectgarbage("count")
   return f, (b-a)*1024
 end
 local warm=assert(load("","=warm"))
 collectgarbage("collect")
 local f,n=add()
 local g,m=add()
 assert(f~=g and warm~=f and keep[1]==label)
 assert(n==331 and m==234, n..","..m)
end
hold()

-- A local, a nested upvalue and both equal literals use one scanner
-- owner. Changing only the identifier adds one live long string.
for _,width in ipairs{40,41,64,257} do
    local x = string.rep("x", width)
    local y = string.rep("y", width)
    local function measure(id)
        local code = "local "..id.."='"..x.."' return function() return "..id..",'"..x.."' end"
        return amount(code)
    end
    local extra = measure(y) - measure(x)
    assert(extra == (width <= 40 and 0 or width + 33), extra)
end

-- debug.getinfo pushes the complete source by length. Keep both
-- tables live while comparing string identities across calls.
for _,width in ipairs{40,41,64,257} do
    local label = string.rep("z", width)
    local outer = assert(load("return function() end", label))
    for _,fn in ipairs{outer, outer(), assert(load(dump(outer)))} do
        local a = debug.getinfo(fn, "S")
        local b = debug.getinfo(fn, "S")
        assert(a.source == label and b.source == label)
        local same = string.format("%p", a.source) == string.format("%p", b.source)
        assert(same == (width <= 40))
    end
end
