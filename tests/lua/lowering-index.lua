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
