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

-- A decoded chunk may contain zero bytes in the stored source. The
-- abbreviated file name uses the full length before C-string conversion.
for _,prefix in ipairs{"", "@", "="} do
    for _,width in ipairs{11,59,60,61,73} do
        local label = prefix .. string.rep("q", width)
        local raw = dump(assert(load("", label)))
        local replacement = prefix .. "xy\0" .. string.rep("z", width - 3)
        local patched, count = raw:gsub(label, function() return replacement end)
        assert(count == 1)
        local info = debug.getinfo(assert(load(patched)), "S")
        local want = "xy"
        if prefix == "" then
            want = '[string "xy'
        elseif prefix == "@" and width > 59 then
            want = "..." .. string.rep("z", 56)
        end
        assert(info.source == replacement and info.short_src == want)
    end
end

-- The scanner and decoder retain the same owner for a captured name
-- and an equal parameter. Keep all returned names live before formatting.
for _,width in ipairs{40,41,64,127} do
    local name = string.rep("x", width)
    local text = "local "..name.."=4 return function() return "..name
        .." end,function("..name..") return "..name.." end"
    local root = assert(load(text, "=names"))
    for _,fn in ipairs{root, assert(load(dump(root)))} do
        local a, b = fn()
        local up = debug.getupvalue(a, 1)
        local written = debug.setupvalue(a, 1, 5)
        local param = debug.getlocal(b, 1)
        local again = debug.getlocal(b, 1)
        assert(a() == 5 and param == name and up == name)
        local id = string.format("%p", up)
        assert(id == string.format("%p", written))
        assert(id == string.format("%p", param))
        assert(id == string.format("%p", again))
    end
end

-- Register locals may have names that cannot be represented as UTF-8.
-- Reads and writes expose the same prefix as a function query.
do
    local raw = dump(assert(load("return function(zzz) local a=debug.getlocal(1,1) "
        .."local b=debug.setlocal(1,1,22) return a,b,zzz end", "=binary"))())
    for _,name in ipairs{"x\255Q", "\255\254x", "x\0Z", "A\194\162", "\239\191\189"} do
        local changed, count = raw:gsub("zzz", function() return name end)
        assert(count == 1)
        local fn = assert(load(changed, "=test", "b", _ENV))
        local want = name == "x\0Z" and "x" or name
        local a, b, value = fn(17)
        assert(debug.getlocal(fn, 1) == want and a == want and b == want and value == 22)
    end
end

-- For an inactive function PC zero selects the live declarations.
-- Changing one start PC leaves the instruction stream and arity intact.
for i,text in ipairs{
    "return function(zzz) return zzz end",
    "return function() local zzz=1 return zzz end",
} do
    local original = assert(load(text, "=meta"))()
    local raw = dump(original)
    local changed, count = raw:gsub("zzz\0.", function()
        return "zzz\0"..string.char(2-i)
    end)
    assert(count == 1)
    local fn = assert(load(changed))
    assert(debug.getlocal(original, 1) == (i==1 and "zzz" or nil))
    assert(debug.getlocal(fn, 1) == (i==2 and "zzz" or nil))
    assert(fn(81) == (i==1 and 81 or 1))
end

-- The active callee's name belongs to its caller. Reuse the local
-- descriptor's cache entry for repeated lookups from different calls.
for _,width in ipairs{40,41,127} do
    local id = string.rep("z", width)
    local code = "local function "..id.."() local a=debug.getinfo(1,'n') return a.name end "
        .."local a="..id.."() local b="..id.."() local c=debug.getlocal(1,1) return a,b,c"
    local root = assert(load(code, "=caller"))
    for _,fn in ipairs{root, assert(load(dump(root)))} do
        local a,b,c = fn()
        assert(a == id and b == id and c == id)
        local pointer = string.format("%p", a)
        assert(pointer == string.format("%p", b) and pointer == string.format("%p", c))
    end
end
