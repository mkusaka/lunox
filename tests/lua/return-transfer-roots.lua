local weak = setmetatable({}, {__mode = 'v'})
local events = {}
local function producer()
    return {}, {}
end
local function install(index, key)
    local replacement = {tag = key}
    weak[key] = replacement
    assert(debug.setlocal(3, index, replacement))
end
local function hook()
    local info = debug.getinfo(2, 'fr')
    if info.func == producer then
        assert(info.ntransfer == 2)
        events[#events + 1] = 'producer'
        install(info.ftransfer, 'first')
        install(info.ftransfer + 1, 'last')
        -- Only the return hook's transfer cells hold the new objects.
        collectgarbage()
        assert(weak.first and weak.last)
    elseif info.func == pcall and info.ntransfer == 3 then
        events[#events + 1] = 'protected'
        -- The producer's return hook is gone. The protected return hook
        -- must keep both replacement objects live.
        collectgarbage()
        assert(weak.first and weak.last)
    end
end
local function check(first, last)
    collectgarbage()
    assert(first == weak.first and last == weak.last)
    assert(first.tag == 'first' and last.tag == 'last')
end

debug.sethook(hook, 'r')
check(producer())
debug.sethook()
assert(table.concat(events, ',') == 'producer')
collectgarbage()
assert(next(weak) == nil)

events = {}
local thread = coroutine.create(function()
    local ok, first, last = pcall(producer)
    assert(ok)
    check(first, last)
    coroutine.yield()
    return first, last
end)
debug.sethook(thread, hook, 'r')
assert(coroutine.resume(thread))
collectgarbage()
assert(weak.first and weak.last)
local ok, first, last = coroutine.resume(thread)
assert(ok, first)
check(first, last)
assert(table.concat(events, ',') == 'producer,protected')
first, last = nil, nil
collectgarbage()
assert(next(weak) == nil)
