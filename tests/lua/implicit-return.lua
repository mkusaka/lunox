local function f(a)
    local x = {n=a + 1}
    local y = {n=x.n + 1}
end
local function check(fn)
    local stripped = debug.getinfo(fn, "S").source == "=?"
    local hits = 0
    debug.sethook(function(event)
        if event ~= "return" or debug.getinfo(2, "f").func ~= fn then return end
        collectgarbage()
        local nx,x = debug.getlocal(2, 2)
        local ny,y = debug.getlocal(2, 3)
        assert(nx == (stripped and "(temporary)" or "x") and x.n == 8)
        assert(ny == (stripped and "(temporary)" or "y") and y.n == 9)
        hits = hits + 1
    end, "r")
    fn(7)
    debug.sethook()
    assert(hits == 1)
end
check(f)
check(assert(load(string.dump(f))))
