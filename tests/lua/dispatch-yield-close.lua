-- A suspended __add must either write one result or enter protected
-- recovery. Editing the first closer's upvalue during the second closer
-- must keep the original close target and pass the replacement error.
local function trial(mode)
    local seen, calls = {}, 0
    local capture, read_answer
    local original, replacement = {}, {}
    local co = coroutine.create(function()
        return xpcall(function()
            local first <close> = setmetatable({tag = 'original'}, {__close=function(s, e)
                assert(s.tag == 'original')
                assert(e == (mode == 'fail' and replacement or nil))
                seen[#seen+1] = 'first'
            end})
            capture = function() return first end
            local second <close> = setmetatable({}, {__close=function(_, e)
                assert(e == (mode == 'fail' and original or nil))
                seen[#seen+1] = 'second'
                if mode ~= 'pass' then
                    assert(debug.setupvalue(capture, 1, {tag = 'edited'}))
                    collectgarbage()
                end
                if mode == 'fail' then error(replacement, 0) end
            end})
            local lhs = setmetatable({}, {__add=function(a, b)
                assert(b == 5)
                calls = calls + 1
                seen[#seen+1] = 'add'
                local resumed = coroutine.yield('park', a)
                assert(resumed == 17 and calls == 1)
                if mode == 'fail' then error(original, 0) end
                return resumed, 'unused'
            end})
            local answer = 'before'
            read_answer = function() return answer end
            answer = lhs + 5
            assert(answer == 17)
            seen[#seen+1] = 'store'
            return answer
        end, function(e)
            seen[#seen+1] = e == original and 'original' or 'replacement'
            assert(e == original or e == replacement)
            assert(read_answer() == 'before')
            return e
        end)
    end)
    local ok, park, lhs = coroutine.resume(co)
    assert(ok and park == 'park' and type(lhs) == 'table')
    assert(table.concat(seen, ',') == 'add' and read_answer() == 'before')
    collectgarbage()
    -- Reset abandons the pending addition and unwinds its caller.
    if mode == 'reset' then
        local closed, err = coroutine.close(co)
        assert(closed and err == nil and coroutine.status(co) == 'dead')
        assert(coroutine.close(co))
        assert(calls == 1 and read_answer() == 'before' and capture().tag == 'edited')
        local trace = table.concat(seen, ',')
        assert(trace == 'add,second,first')
        print(mode, trace)
        return
    end
    local resumed, success, result = coroutine.resume(co, 17)
    assert(resumed and success == (mode == 'pass'))
    assert(result == (mode == 'pass' and 17 or replacement),
        'protected call returned the wrong result')
    assert(coroutine.status(co) == 'dead' and calls == 1)
    assert(read_answer() == (mode == 'pass' and 17 or 'before'))
    assert(capture().tag == (mode == 'pass' and 'original' or 'edited'))
    local trace = table.concat(seen, ',')
    assert(trace == (mode == 'pass' and 'add,store,second,first' or
        'add,original,second,replacement,first'))
    print(mode, trace)
end
trial('pass')
trial('fail')
trial('reset')
