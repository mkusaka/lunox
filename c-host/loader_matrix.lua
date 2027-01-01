-- The same C client runs this cross-product against both implementations.
collectgarbage('stop')

local function run(kind, depth, failure, protection, edit)
    print(('case %s/%d/%s/%s/%s'):format(kind, depth, failure, protection, edit))
    local ids = setmetatable({}, {__mode='k'})
    local weak = setmetatable({}, {__mode='v'})
    local issued, modules, data = {}, {}, {}
    local sequence, closed, caught = 0, 0, 0
    local marker, close_error = {}, {}
    ids[marker], ids[close_error] = 'explicit-error', 'closer-error'
    ids[require], ids[pcall], ids[error], ids[coroutine.yield] = 'require', 'pcall', 'error', 'yield'
    ids[matrix_c_loader] = 'C-loader'

    -- Keep aliases visible without recording machine-specific addresses or retaining objects.
    local function value(v)
        local t = type(v)
        if t == 'string' then return ('%q'):format(v) end
        if t == 'nil' or t == 'boolean' then return tostring(v) end
        if t == 'number' then return math.type(v)..':'..tostring(v) end
        if not ids[v] then
            sequence = sequence + 1
            ids[v] = t..'#'..sequence
        end
        return ids[v]
    end

    local mt = {__close=function(self, err)
        closed = closed + 1
        print('close', value(self), value(err))
        if self.throws then error(close_error, 0) end
    end}
    matrix_guard = function(name, throws)
        assert(weak[name] == nil)
        local g = setmetatable({name=name, throws=throws}, mt)
        ids[g], weak[name], issued[#issued+1] = 'guard:'..name, g, name
        return g
    end
    matrix_caught = function(err)
        caught = caught + 1
        print('caught', value(err))
    end

    -- Use the same debug operations on Lua and C frames, including C temporaries.
    local function slots(thread, dump, replace)
        local t = thread or coroutine.running()
        local level = thread and 0 or 2
        local changed = 0
        while true do
            local info = debug.getinfo(t, level, 'flS')
            if not info then break end
            if dump then print('frame', level, info.what, info.currentline, value(info.func)) end
            local slot = 1
            while true do
                local name, v = debug.getlocal(t, level, slot)
                if not name then break end
                if dump then print('slot', slot, name, value(v)) end
                -- Such a register may still hold the old guard. Clear it so
                -- the collection below only sees live references.
                if replace and thread and info.what == 'Lua' and name == '(temporary)'
                    and getmetatable(v) == mt then
                    assert(debug.setlocal(t, level, slot, nil) == name)
                end
                if replace and (name == 'guard' or name == 'meta_guard'
                    or info.func == matrix_c_loader and slot == 3) then
                    local newer = matrix_guard(v.name.."'")
                    assert(debug.setlocal(t, level, slot, newer) == name)
                    assert(select(2, debug.getlocal(t, level, slot)) == newer)
                    changed = changed + 1
                    print('edit', level, slot, name, value(v), value(newer))
                end
                slot = slot + 1
            end
            level = level + 1
        end
        return changed
    end

    local protected = protection == 'inner' or protection == 'outer'
    matrix_fail = function()
        if edit == 'replace' and protected then assert(slots(nil, false, true) == depth) end
        if failure == 'explicit' then error(marker, 0) end
        if failure == 'runtime' then return 1 // 0 end
        if failure == 'metamethod' then
            local obj = setmetatable({}, {__index=function(_, key)
                local meta_guard <close> = matrix_guard(key)
                error(marker, 0)
            end})
            return obj.missing
        end
        if failure == 'closer' then
            local closing <close> = matrix_guard('throwing', true)
            return 'not returned'
        end
        return coroutine.yield('not yieldable')
    end
    ids[matrix_fail] = 'leaf'
    local function lua_loader(name, config)
        local guard <close> = matrix_guard(name)
        if config.protect then
            local ok, err
            if config.next then ok, err = pcall(require, config.next)
            else ok, err = pcall(matrix_fail) end
            assert(not ok)
            matrix_caught(err)
            return err
        end
        if config.next then return require(config.next) end
        return matrix_fail()
    end
    ids[lua_loader] = 'Lua-loader'
    for i = 1, depth do modules[i] = 'module'..i end
    for i, name in ipairs(modules) do
        data[name] = {next=modules[i+1], protect=protection == 'inner' and i == math.max(1, depth-1)}
        ids[data[name]] = 'data:'..name
    end
    local searcher = function(name)
        local n = assert(tonumber(name:sub(7)))
        local native = kind == 'C' or kind == 'alternating' and n % 2 == 0
        return native and matrix_c_loader or lua_loader, data[name]
    end
    package.searchers = {searcher}
    ids[searcher] = 'searcher'
    local entry = function()
        if protection == 'outer' then
            local ok, err = pcall(require, modules[1])
            assert(not ok)
            matrix_caught(err)
            return err
        end
        local result = require(modules[1])
        return result
    end
    ids[entry] = 'entry'
    local function gc(phase)
        collectgarbage('collect')
        local alive = {}
        for _, name in ipairs(issued) do
            if weak[name] ~= nil then alive[#alive+1] = name end
        end
        print('gc', phase, table.concat(alive, ','))
        return #alive
    end

    local co = coroutine.create(entry)
    local status, n, err = matrix_resume(co)
    local extra = (failure == 'metamethod' or failure == 'closer') and 1 or 0
    local early = failure == 'closer' and 1 or 0
    print('resume', status, n, value(err), closed)
    assert(status == (protected and 0 or 2) and n >= 1)
    if protected then assert(n == 1) end
    if failure == 'explicit' or failure == 'metamethod' then assert(err == marker) end
    if failure == 'closer' then assert(err == close_error) end
    if failure == 'runtime' then assert(err:find('divide by zero', 1, true)) end
    if failure == 'yield' then assert(err == 'attempt to yield across a C-call boundary') end
    assert(caught == (protected and 1 or 0))
    assert(closed == (protected and depth + extra or early))
    if not protected then slots(co, true, false) end
    gc('resumed')
    if edit == 'replace' and not protected then
        assert(slots(co, false, true) == depth + (failure == 'metamethod' and 1 or 0))
        slots(co, true, false)
        gc('edited')
    end
    if protection == 'reset' then
        local reset_status, reset_error = matrix_reset(co)
        print('reset', reset_status, value(reset_error), closed)
        assert(reset_status == 2 and reset_error == err and closed == depth + extra)
        assert(gc('reset') == 0)
    end
    -- Dropping an unprotected failed coroutine does not run its pending closers.
    co = nil
    assert(gc('dropped') == 0)
    assert(closed == ((protected or protection == 'reset') and depth + extra or early))
    for _, name in ipairs(modules) do package.loaded[name] = nil end
end

local cases = 0
for _, kind in ipairs{'Lua', 'C', 'alternating'} do
    for _, depth in ipairs{1, 2, 3, 16} do
        for _, failure in ipairs{'explicit', 'runtime', 'metamethod', 'closer', 'yield'} do
            for _, protection in ipairs{'none', 'inner', 'outer', 'reset'} do
                for _, edit in ipairs{'keep', 'replace'} do
                    run(kind, depth, failure, protection, edit)
                    cases = cases + 1
                end
            end
        end
    end
end
assert(cases == 480)

-- A returned frame can leave an object at a physical position above the
-- next call's arguments. A collection there clears the inactive slots.
local function collect_inactive()
    local weak = setmetatable({}, {__mode='v'})
    local finalized = 0
    local mt = {__gc=function() finalized = finalized + 1 end}
    local function prepare()
        local a, b, c
        local item = setmetatable({}, mt)
        weak[1] = item
    end
    local function fail()
        if weak[1] == nil then return 1 // 0 end
        local a, b, c, d, e
        return a
    end
    local function loader()
        prepare()
        collectgarbage('collect')
        assert(weak[1] == nil and finalized == 1)
        local result = fail()
        return result
    end
    package.searchers = {function() return loader end}
    local co = coroutine.create(function()
        local result = require('collect-inactive')
        return result
    end)
    local status, _, err = matrix_resume(co)
    assert(status == 2 and err:find('divide by zero', 1, true))
    assert(weak[1] == nil and finalized == 1)
    local slot = 1
    while true do
        local name, value = debug.getlocal(co, 0, slot)
        if not name then break end
        assert(getmetatable(value) ~= mt)
        slot = slot + 1
    end
    assert(matrix_reset(co) == 2)
end
collect_inactive()

-- The shorter returned call leaves a gap below an older temporary.
local function prepare_window()
    local a,b,c,d,e,f
    local saved = "earlier window"
end
local function short_window()
    return 7
end
local function fail_window()
    if true then return 1 // 0 end
    local a,b,c,d,e,f,g,h
    return a
end
local function loader_window()
    prepare_window()
    short_window()
    local result = fail_window()
    return result
end
package.searchers = {function() return loader_window end}
local failed = coroutine.create(function()
    local result = require('return-windows')
    return result
end)
assert(matrix_resume(failed) == 2)
local name, value = debug.getlocal(failed, 0, 7)
assert(name == '(temporary)' and value == 'earlier window')
assert(matrix_reset(failed) == 2)
print('loader matrix ok', cases)
