-- lua_compare invokes a callable table as __lt. The comparison cannot
-- yield across the C library call. The enclosing coroutine can still
-- yield and resume normally once the protected comparison has returned.
for _, maximum in ipairs({false, true}) do
    local extreme = maximum and math.max or math.min
    local calls = 0
    local compare, left, right
    compare = setmetatable({}, {__call=function(self,a,b)
        calls = calls + 1
        assert(self==compare)
        assert(a==(maximum and left or right))
        assert(b==(maximum and right or left))
        assert(debug.getinfo(2,'f').func==extreme)
        assert(not coroutine.isyieldable())
        assert(coroutine.status(coroutine.running())=='running')
        coroutine.yield('invalid')
    end})
    local mt = {__lt=compare}
    left, right = setmetatable({},mt), setmetatable({},mt)
    local co = coroutine.create(function()
        local ok, err = pcall(extreme,left,right,left)
        assert(not ok and err=='attempt to yield across a C-call boundary')
        assert(calls==1 and coroutine.isyieldable())
        local received = coroutine.yield('after')
        return extreme(received,8)
    end)
    local ok, value = coroutine.resume(co)
    assert(ok and value=='after' and coroutine.status(co)=='suspended')
    ok, value = coroutine.resume(co,7)
    assert(ok and value==(maximum and 8 or 7))
    assert(calls==1 and coroutine.status(co)=='dead')
end
