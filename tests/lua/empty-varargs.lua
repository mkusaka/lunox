local function check(...)
    assert(select("#", ...) == 0)
    assert((...) == nil)
    assert(debug.getlocal(1, -1) == nil)
    assert(debug.setlocal(1, -1, 9) == nil)
    local function anonymous(x, ...)
        local a, b = ...
        assert(a == nil and b == nil and select("#", ...) == 0)
        return x, ...
    end
    assert(select("#", anonymous(4)) == 1)
    local function indexed(...v)
        assert(v.n == 0 and v[1] == nil and v[0] == nil)
        return ...
    end
    assert(select("#", indexed()) == 0)
    local function mutable(...v)
        assert(v.n == 0)
        v.n, v[2] = 2, 42
        collectgarbage()
        return ...
    end
    local a, b = mutable()
    assert(a == nil and b == 42)
    local co = coroutine.create(function(...)
        coroutine.yield(select("#", ...))
        collectgarbage()
        return ...
    end)
    local ok, count = coroutine.resume(co)
    assert(ok and count == 0)
    assert(select("#", coroutine.resume(co)) == 1)
end
check()
assert(load(string.dump(check)))()
print("empty varargs")
