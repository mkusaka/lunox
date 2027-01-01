local fail = assert(load([[
    local t = setmetatable({}, {__index = function()
        local missing
        return missing + 1
    end})
    local function tail() return t.x end
    return tail()
]], '@operand.lua'))
local stripped = assert(load(string.dump(fail, true)))
print(coroutine.resume(coroutine.create(stripped)))
print(pcall(stripped))

local explicit = assert(load(string.dump(function() error('attempt to stop', 0) end, true)))
print(pcall(explicit))
