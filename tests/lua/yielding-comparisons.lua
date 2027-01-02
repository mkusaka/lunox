local function check(compare, event, reversed, immediate)
    local calls = 0
    local left, right = {}, immediate or {}
    local failure = {}
    local callback
    callback = setmetatable({}, {
        __call = function(self, a, b)
            assert(rawequal(self, callback))
            calls = calls + 1
            local result, raise = coroutine.yield(a, b)
            if raise then error(failure, 0) end
            return result, not result
        end
    })
    local method = {[event] = callback}
    setmetatable(left, method)
    if not immediate then setmetatable(right, method) end

    local function trial(value, raise, expected)
        local previous = calls
        local handled = 0
        local co = coroutine.create(function()
            return xpcall(compare, function(err)
                assert(rawequal(err, failure))
                handled = handled + 1
                return err
            end, left, right)
        end)
        local ok, a, b = coroutine.resume(co)
        assert(ok and rawequal(a, reversed and right or left) and rawequal(b, reversed and left or right))
        if immediate then
            assert(math.type(reversed and a or b) == math.type(immediate))
        end
        assert(coroutine.status(co) == "suspended" and handled == 0)
        local resumed, success, result = coroutine.resume(co, value, raise)
        assert(resumed and success == (not raise) and rawequal(result, expected))
        assert(coroutine.status(co) == "dead" and calls == previous + 1)
        assert(handled == (raise and 1 or 0))
    end
    trial(nil, false, "F")
    trial(false, false, "F")
    trial(0, false, "T")
    trial(true, true, failure)
end

check(function(a, b) if a == b then return "T" end return "F" end, "__eq")
check(function(a, b) if a ~= b then return "F" end return "T" end, "__eq")
check(function(a, b) if a < b then return "T" end return "F" end, "__lt")
check(function(a, b) if a > b then return "T" end return "F" end, "__lt", true)
check(function(a, b) if a <= b then return "T" end return "F" end, "__le")
check(function(a, b) if a >= b then return "T" end return "F" end, "__le", true)
check(function(a) if a < 17 then return "T" end return "F" end, "__lt", false, 17)
check(function(a) if a >= 17.0 then return "T" end return "F" end, "__le", true, 17.0)
local function check_priority(compare, event, reversed, kind)
    local operand = {}
    local function method(winner)
        return function(a, b)
            assert(rawequal(reversed and b or a, operand))
            local immediate = reversed and a or b
            assert(immediate == 17 and math.type(immediate) == kind)
            if winner == "number" then return 0, false end
            return
        end
    end

    local old = debug.getmetatable(17)
    debug.setmetatable(17, {[event] = method("number")})
    local mt = {[event] = method("table")}
    setmetatable(operand, mt)
    assert(compare(operand) == reversed)
    mt[event] = nil
    assert(compare(operand))
    debug.setmetatable(17, old)

    mt[event] = false
    local ok, err = pcall(compare, operand)
    assert(not ok and err:match("attempt to call a boolean value"))
    mt[event] = nil
    ok, err = pcall(compare, operand)
    local types = reversed and "number with table" or "table with number"
    assert(not ok and err:match("attempt to compare " .. types))
end

check_priority(function(x) if x < 17 then return true end return false end, "__lt", false, "integer")
check_priority(function(x) if x <= 17.0 then return true end return false end, "__le", false, "float")
check_priority(function(x) if x > 17 then return true end return false end, "__lt", true, "integer")
check_priority(function(x) if x >= 17.0 then return true end return false end, "__le", true, "float")
print("yielding comparisons OK")
