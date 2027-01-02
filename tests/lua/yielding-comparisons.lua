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
local function right_eq()
    local left, right = {}, {}
    local method = {}
    setmetatable(right, method)
    local function branch()
        if left == right then return "T" end
        return "F"
    end
    method.__eq = assert
    assert(branch() == "T")
    method.__eq = rawequal
    assert(branch() == "F")

    method.__eq = coroutine.yield
    local ok, why = pcall(branch)
    assert(not ok and why:find("yield", 1, true))
    for _, reply in ipairs{table.pack(), table.pack(false, true), table.pack(0, false)} do
        local co = coroutine.create(branch)
        local ok, a, b = coroutine.resume(co)
        assert(ok and rawequal(a, left) and rawequal(b, right))
        local resumed, result = coroutine.resume(co, table.unpack(reply, 1, reply.n))
        assert(resumed and result == (reply[1] and "T" or "F"))
        assert(coroutine.status(co) == "dead")
    end

    local marker = {}
    local changed = "before"
    local function read_then_compare(raise)
        local witness = "before"
        method.__eq = function(a, b)
            assert(rawequal(a, left) and rawequal(b, right))
            witness = "after"
            changed = witness
            if raise then error(marker, 0) end
            return false, true
        end
        if left == right then return true, witness end
        return false, witness
    end
    local equal, witness = read_then_compare(false)
    assert(not equal and witness == "after")
    changed = "before"
    local ok, caught = pcall(read_then_compare, true)
    assert(not ok and rawequal(caught, marker) and changed == "after")
end
right_eq()
local function left_eq()
    local method = {}
    local left = setmetatable({}, method)
    local right = setmetatable({}, {__eq = assert})
    local calls = 0

    local function compare(reply)
        local witness = "before"
        method.__eq = function(a, b)
            assert(rawequal(a, left) and rawequal(b, right))
            calls = calls + 1
            witness = "after"
            return table.unpack(reply, 1, reply.n)
        end
        if left == right then return true, witness end
        return false, witness
    end

    for _, reply in ipairs{table.pack(), table.pack(false, true), table.pack(0, false)} do
        local before = calls
        local equal, witness = compare(reply)
        assert(equal == not not reply[1] and witness == "after")
        assert(calls == before + 1)
    end
    method.__eq = nil
    assert(left == right and calls == 3)
end
left_eq()
local function raw_miss()
    local probes = 0
    local meta = setmetatable({}, {
        __index = function()
            probes = probes + 1
            return assert
        end,
    })
    local left = setmetatable({}, meta)
    local right = setmetatable({}, meta)
    local function branch(a, b)
        if a == b then return "equal" end
        return "different"
    end
    assert(branch(left, right) == "different" and left ~= right)
    assert(branch(left, left) == "equal" and not (left ~= left))
    assert(probes == 0)
end
raw_miss()
local function userdata_identity()
    local file = io.stdout
    assert(type(file) == "userdata")
    local prior = debug.getmetatable(file)
    local calls = 0
    debug.setmetatable(file, {__eq = function()
        calls = calls + 1
        return false
    end})

    local function compare(left, right)
        if left ~= right then return false end
        return left == right
    end
    local equal = compare(file, file)
    debug.setmetatable(file, prior)
    assert(equal and calls == 0)
end
userdata_identity()
print("yielding comparisons OK")
