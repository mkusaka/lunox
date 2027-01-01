print(pcall(coroutine.yield, 42))
local good = coroutine.create(function() return 42 end)
local bad = coroutine.create(function() error("bad", 0) end)
for _, co in ipairs {good, bad} do
    print(coroutine.resume(co))
    print(coroutine.resume(co))
end

local binary = string.dump(function() return 42 end)
for _, probe in ipairs {{"return 42", "b"}, {binary, "t"}} do
    local _, message = load(probe[1], "=mode", probe[2])
    print(message)
end

local function pass()
    coroutine.yield("paused")
    return table.unpack({}, 1, 60)
end
local co = coroutine.create(function()
    return select("#", pcall(pass))
end)
print(coroutine.resume(co))
print(coroutine.resume(co))

-- Long string buffers mark their C frame to close on return. Install
-- a return hook while one of these results is moved to the caller.
local seen = false
debug.sethook(function(event)
    local info = debug.getinfo(2, "f")
    if event == "return" and info.func == string.rep then seen = true end
end, "r")
local long = string.rep("p", 10000)
debug.sethook()
print(#long, seen)

-- Keep a large stack live during a collection, then let it shrink.
local function collect(...args)
    collectgarbage("collect")
    return args.n
end
print(collect(table.unpack({}, 1, 520000)))
collectgarbage("collect")
print(pcall(table.unpack, {}, 1, 1000001))

local overflow = assert(load("return function(n, ...args) args.n=n; return ... end", "=stack"))()
print(pcall(overflow, 999999))
print(pcall(overflow, 1000001))
local function recover(...args)
    local ok, message = xpcall(overflow, function(err)
        print(pcall(table.unpack, {}, 1, 1000001))
        collectgarbage("collect")
        return err
    end, 1000001)
    return ok, message, args.n
end
print(recover(table.unpack({}, 1, 520000)))

-- A second expansion beyond even the overflow reserve must fail in the handler.
local handler = assert(load("return function(...args) args.n=2000000; return ... end", "=handler"))()
collectgarbage("stop")
print(xpcall(overflow, handler, 1000001))
collectgarbage("restart")

-- Forwarding an open vararg range can fill the stack up to the limit;
-- resolving __call must reserve one additional slot for its receiver.
local callable = setmetatable({}, {__call = function(_, ...args) return args.n end})
local function regular(...)
    local count = callable(...)
    return count
end
local function tail(...) return callable(...) end
for _, f in ipairs {regular, tail} do
    local thread = coroutine.create(function()
        local function discard() end
        discard(table.unpack({}, 1, 1200))
        return f(table.unpack({}, 1, 1000))
    end)
    print(coroutine.resume(thread))
end
