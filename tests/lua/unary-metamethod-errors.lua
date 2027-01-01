local function length(value) return #value end
local function negate(value) return -value end
local function invert(value) return ~value end
local function logical_not(value) return not value end

local function unexpected()
    error("primitive unary operation called a metamethod")
end

local numbers = debug.getmetatable(0)
debug.setmetatable(0, {
    __unm = unexpected,
    __bnot = function(left, right)
        assert(left == 1.5 and right == left)
        return 17, 18
    end,
})
assert(negate(3) == -3 and negate(1.5) == -1.5)
assert(invert(3) == -4 and invert(3.0) == -4)
assert(invert(1.5) == 17)
debug.setmetatable(0, numbers)

local strings = debug.getmetatable("")
debug.setmetatable("", {__len = unexpected})
assert(length("a\0b") == 3)
debug.setmetatable("", strings)
assert(length({5, 6}) == 2)

local yes = setmetatable({}, {__not = unexpected})
assert(not logical_not(yes) and not logical_not(0))
assert(logical_not(false) and logical_not(nil))

local named = setmetatable({}, {__name = "operand\255"})
local missing = setmetatable({}, {__call = named})
local cycle = setmetatable({}, {})
getmetatable(cycle).__call = cycle

for _, case in ipairs{
    {length, "__len"}, {negate, "__unm"}, {invert, "__bnot"},
} do
    local operation, event = case[1], case[2]
    local mt = {}
    local operand = setmetatable({}, mt)
    local function check(method, suffix)
        mt[event] = method
        local function run()
            return xpcall(operation, function(message)
                local info = debug.getinfo(2, "fSl")
                assert(info and info.func == operation)
                if info.currentline > 0 then
                    assert(message == info.short_src .. ":" .. info.currentline .. ": " .. suffix, message)
                else
                    assert(message:sub(-#suffix) == suffix, message)
                end
                return true
            end, operand)
        end
        local ok, checked = run()
        assert(not ok and checked == true)
        ok, checked = coroutine.wrap(run)()
        assert(not ok and checked == true)
    end

    local label = " (metamethod '" .. event:sub(3) .. "')"
    check(false, "attempt to call a boolean value" .. label)
    check(missing, "attempt to call a operand\255 value" .. label)
    check(cycle, "'__call' chain too long")

    local callable
    callable = setmetatable({}, {__call = function(method, left, right)
        assert(method == callable and left == operand and right == operand)
        coroutine.yield(event)
        return 37, 38
    end})
    mt[event] = callable
    local co = coroutine.wrap(operation)
    assert(co(operand) == event)
    assert(co() == 37)
end
print("OK")
