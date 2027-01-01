-- A non-table can satisfy just the operations this library requires.
local proxy = coroutine.create(function() end)
local old = debug.getmetatable(proxy)
local backing = {"a", "b"}
debug.setmetatable(proxy, {})
print(pcall(table.concat, proxy))
debug.setmetatable(proxy, {__index = backing})
print(pcall(table.insert, proxy, "c"))
debug.setmetatable(proxy, {__index = backing, __newindex = backing})
print(pcall(table.insert, proxy, "c"))
local destination = {}
print(table.move(proxy, 1, 2, 1, destination) == destination, table.concat(destination))
debug.setmetatable(proxy, {__index = backing, __newindex = backing, __len = function() return #backing end})
table.insert(proxy, 2, "c")
print(table.concat(proxy), table.remove(proxy, 1), table.concat(proxy))
print(table.move({"dest"}, 1, 1, 5, proxy) == proxy, backing[5])
debug.setmetatable(proxy, old)
print(pcall(table.concat, false))
print(table.concat("string", "", 1, 0) == "")

-- Argument count, positions and interval lengths are checked before copying.
print(pcall(table.create, 1, -1))
print(pcall(table.insert, {}))
print(pcall(table.insert, {}, -1, "c"))
print(pcall(table.remove, {1}, 0))
print(pcall(table.move, {}, 0, math.maxinteger, 1))
print(table.move({[-1] = "negative"}, -1, -1, 1, {})[1])
print(pcall(table.unpack, {}, 0, math.maxinteger))
print(pcall(table.unpack, {}, 1, 1000000))

-- A nearly extreme first median gives the large sort an imbalanced partition.
local values = {}
for i = 1, 2049 do values[i] = i end
values[2], values[1025] = values[1025], values[2]
table.sort(values)
for i = 1, #values do assert(values[i] == i) end
print(#values, values[1025])
