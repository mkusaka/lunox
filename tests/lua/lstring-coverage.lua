-- Sized reads reserve the requested buffer before learning how many
-- bytes are available. Lua can return an external string even when the
-- actual contents fit in an interned short string.
local function buffered(text)
    local file = assert(io.tmpfile())
    assert(file:write(text))
    assert(file:seek("set", 0) == 0)
    local s = assert(file:read(10000))
    assert(file:close())
    return s
end

local function equal(a, b) return a == b end
local short = buffered("short\0key")
print(equal("short\0key", short), equal(short, "short\0key"), #short)
local short_keys = {[short] = 42}
print(short_keys["short\0key"], short_keys[buffered("short\0key")])
local long = buffered(("long\0key"):rep(20))
local long_keys = {[long] = 43}
print(long_keys[("long\0key"):rep(20)], long == ("long\0key"):rep(20), #long)
