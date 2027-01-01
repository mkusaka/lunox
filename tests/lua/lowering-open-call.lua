local trace = {}
local function pair()
    trace[#trace + 1] = "pair"
    return 4, nil, 6
end
local function pass(...)
    trace[#trace + 1] = "pass"
    assert(select("#", ...) == 3)
    return ...
end
local function receive(...)
    trace[#trace + 1] = "receive"
    return table.pack(...)
end
local function empty()
    trace[#trace + 1] = "empty"
end
local several = receive(1, pass(pair()))
local none = receive(7, empty())
assert(several.n == 4 and several[1] == 1 and several[2] == 4 and several[3] == nil and several[4] == 6)
assert(none.n == 1 and none[1] == 7)

local object = setmetatable({}, {__index=function(receiver, key)
    trace[#trace + 1] = "lookup"
    assert(key == "a_method_name_wide_enough_to_require_a_register_key")
    return function(self, ...)
        assert(self == receiver)
        return receive(...)
    end
end})
local method = object:a_method_name_wide_enough_to_require_a_register_key(9, pair())
assert(method.n == 4 and method[1] == 9 and method[2] == 4 and method[3] == nil and method[4] == 6)
local order = table.concat(trace, ",")
assert(order == "pair,pass,receive,empty,receive,lookup,pair,receive")
print(order, several.n, none.n, method.n)
