-- A batched string loop must still reach collections. A finalizer that
-- replaces the library function affects the remaining iterations.
local text = [[
    local reverse, calls = string.reverse, 0
    local s = ("ab"):rep(64)
    collectgarbage("stop")
    collectgarbage()
    do
        local a, b, c, d
        local obj = setmetatable({}, {__gc = function()
            string.reverse = function(v) calls = calls + 1 return reverse(v) end
        end})
    end
    collectgarbage("restart")
    for i = 1, 20001 do s = string.reverse(s) end
    string.reverse = reverse
    return calls > 0 and s == ("ba"):rep(64)
]]
local f = assert(load(text))
assert(f())
assert(assert(load(string.dump(f)))())
