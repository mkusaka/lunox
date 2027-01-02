local function read_local(env)
    local _ENV = env
    return answer
end
local function read_captured(env)
    local _ENV = env
    return function()
        return answer
    end
end

local function lookup(expected, value)
    return function(receiver, key)
        assert(receiver == expected and key == 'answer')
        return value
    end
end

local proxy = {}
setmetatable(proxy, {__index = lookup(proxy, 42)})
assert(read_local(proxy) == 42)
assert(read_captured(proxy)() == 42)

local userdata = io.stdout
assert(type(userdata) == 'userdata')
local saved = debug.getmetatable(userdata)
debug.setmetatable(userdata, {__index = lookup(userdata, 73)})
local local_value = read_local(userdata)
local captured_value = read_captured(userdata)()
debug.setmetatable(userdata, saved)
assert(local_value == 73 and captured_value == 73)
