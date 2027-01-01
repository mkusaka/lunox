local fail = assert(load("local value = ...; return value + 1", "=tag"))
local file = io.stdout
local original = debug.getmetatable(file)
for _, meta in ipairs {{__name = ("custom-"):rep(7)}, {__name = 42}, false} do
    debug.setmetatable(file, meta or nil)
    print(pcall(fail, file))
end
debug.setmetatable(file, original)
print(pcall(fail, setmetatable({}, {__name = false})))

local function compare(result)
    local a = setmetatable({}, {__lt = function() return result end})
    return a < {}
end
print(compare(nil), compare(false), compare(0))

local function peek(key, ...args) return args[key] end
print(peek(("long-key"):rep(8), 1, nil, 3), peek("n", 1, nil, 3))

collectgarbage("incremental")
collectgarbage("param", "pause", 1)
collectgarbage("param", "stepsize", 1)
local function pack(...args) return args end
local input = {}
for i = 1, 1000 do input[i] = i end
local count = 0
for _ = 1, 20 do count = count + pack(table.unpack(input)).n end
print(count)
