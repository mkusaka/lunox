-- Current date contents are unspecified; compare the type and fixed dates.
print(type(os.date("!%Y")), os.date("!%Y", 0), os.date("%Y", 0))
print(pcall(os.date, "!*t", math.maxinteger))
local overflow = {year = 2147485547, month = 13, day = 1}
print(pcall(os.time, overflow))
print(type(os.getenv("PATH")), os.getenv("LUNOX_COVERAGE_UNSET"))

local from, to = os.tmpname(), os.tmpname()
local f = assert(io.open(from, "w"))
assert(f:write("rename contents"))
assert(f:close())
print(os.rename(from, to))
f = assert(io.open(to, "r"))
print(f:read("a"))
assert(f:close())
assert(os.remove(to))
print(os.rename(from, to))
local status, message, code = os.remove(from)
local first, last = message:find(from, 1, true)
if first then message = message:sub(1, first - 1) .. "<file>" .. message:sub(last + 1) end
print(status, message, code)
