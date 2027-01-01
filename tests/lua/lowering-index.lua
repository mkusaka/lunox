local trace = {}
local t = setmetatable({raw=1}, {__index=function(self, key)
    trace[#trace + 1] = tostring(key)
    self.last = key
    if key == "short" or key == "a_method_name_wide_enough_to_require_a_register_key" then
        return function(receiver, arg)
            assert(receiver == self and receiver.last == key)
            return arg
        end
    end
    return 4, "discarded"
end})
local function captured() return t.captured end
local function arg()
    trace[#trace + 1] = "argument"
    return 7
end
local key = "register"
assert(t.raw == 1 and t.field == 4 and t[2] == 4 and t[key] == 4 and captured() == 4)
assert(t:short(arg()) == 7)
assert(t:a_method_name_wide_enough_to_require_a_register_key(arg()) == 7)
local order = table.concat(trace, ",")
assert(order == "field,2,register,captured,short,argument,a_method_name_wide_enough_to_require_a_register_key,argument")
print(order)

local stores = {}
local dest = setmetatable({raw=1}, {__newindex=function(self, key, value)
    stores[#stores + 1] = key .. ":" .. value
    rawset(self, key, value * 2)
    return "ignored"
end})
local function slot() stores[#stores + 1] = "key"; return "slot" end
local function value() stores[#stores + 1] = "value"; return 5, 99 end
dest[slot()] = value()
dest.a, dest[3] = 2, 7
dest.raw = 9
assert(dest.slot == 10 and dest.a == 4 and dest[3] == 14 and dest.raw == 9)
local written = table.concat(stores, ",")
assert(written == "key,value,slot:5,3:7,a:2")
print(written)
