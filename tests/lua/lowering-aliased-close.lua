local a, b = 0, 0
local token = {}
local function capture()
    return function(delta)
        b = b + delta
        return b
    end
end
local bump = capture()
local function closer(label)
    return setmetatable({}, {__close = function(_, reason)
        print("close", label, reason == token, bump(10))
    end})
end
local function fail()
    bump(2)
    error(token)
end
local function run(failure)
    local first, second = a, b
    local outer <close> = closer("outer")
    for i = 1, 2 do
        a = first + second + i
        local inner <close> = closer(i)
        local value = bump(i)
        print("loop", i, value, a, b)
    end
    if failure then
        local never <close> = fail()
        print("unreachable", never)
    end
    return a, b
end

debug.upvaluejoin(run, 1, run, 2)
print("return", run(false))
local ok, err = pcall(run, true)
print("initializer", ok, err == token, bump(0))
