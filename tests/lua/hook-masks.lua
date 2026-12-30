local thread = coroutine.create(function() end)
local function handler() end
for _, mask in ipairs({"c\0rl", "lcrrc", "r", "unknown", "", 17, 3.5}) do
    for _, count in ipairs({-9, 0, 5, 0x80000000, 0x100000003}) do
        debug.sethook(thread, handler, mask, count)
        local f, m, n = debug.gethook(thread)
        print(f == handler, m, n)
    end
end
debug.sethook(thread)
assert(debug.gethook(thread) == nil)

for _, args in ipairs({
    {handler}, {false}, {false, "r"}, {handler, false},
    {handler, setmetatable({}, {__name="mask"})},
    {handler, "r", true}, {handler, "r", 1.2}, {handler, "r", "x"}
}) do
    print(pcall(debug.sethook, table.unpack(args)))
    print(pcall(debug.sethook, thread, table.unpack(args)))
end

-- lua_newthread copies the hook settings, but the weak registry table
-- holds a callback for the parent thread only.
debug.sethook(function() end, "r", 17)
local child = coroutine.create(function() end)
debug.sethook()
print(debug.gethook(child))
