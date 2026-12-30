local call = assert(load([[
return function(f, ...)
    local result = f(...)
    return result
end]], "=conversion"))()

local message = "'__tostring' must return a string"
local located = "conversion:2: " .. message

local invalid = {
    function() end,
    function() return nil end,
    function() return false end,
    function() return {} end,
    function() return function() end end,
    function() return coroutine.create(function() end) end,
}

local function check_error(f, ...)
    local ok, err = pcall(f, ...)
    assert(not ok and err == message, err)
    ok, err = pcall(call, f, ...)
    assert(not ok and err == located, err)
end

for _, method in ipairs(invalid) do
    local value = setmetatable({}, {__tostring = method})
    check_error(tostring, value)
    check_error(print, value)
    check_error(string.format, "%s", value)
    check_error(string.format, "%5s", value)
end

local old = debug.getmetatable(false)
debug.setmetatable(false, {__tostring = function() return {} end})
check_error(string.format, "%q", false)
debug.setmetatable(false, old)

local marker = {}
local value = setmetatable({}, {__tostring = function() error(marker, 0) end})
for _, f in ipairs{tostring, print, function(v) return string.format("%s", v) end} do
    local ok, err = pcall(call, f, value)
    assert(not ok and err == marker)
end

local partial = setmetatable({}, {__tostring = invalid[1]})
local ok, err = pcall(print, "partial", partial)
assert(not ok and err == message)
io.write(" line\n")

local function during_conversion(effect, result)
    return setmetatable({}, {__tostring = function()
        effect()
        return result
    end})
end

local printed = during_conversion(function() print("<nested>", "print") end, "converted")
local written = during_conversion(function() io.write("<nested write>") end, "converted")
print("before", printed, written, "after")

local caught = during_conversion(function()
    local inner = during_conversion(function() io.write("<inner write>") end, {})
    local success, err = pcall(print, "inner prefix", inner)
    assert(not success and err == message)
    io.write("<caught>")
end, "outer value")
print("outer prefix", caught, "outer suffix")

local failed = during_conversion(function()
    io.write("<write before failure>")
    print("<print before failure>")
end, false)
local success, err = pcall(print, "retained", failed, "skipped")
assert(not success and err == message)
io.write("<after failure>\n")
