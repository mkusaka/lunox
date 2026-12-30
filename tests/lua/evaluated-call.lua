-- Every operand comes from a temporary. Collect during lookup, argument
-- evaluation and entry to the target, including a sparse open list.
local function spread()
    collectgarbage()
    return table.unpack({[1]={tag=2}, [257]={tag=3}}, 1, 257)
end
local function check(self, first, ...)
    collectgarbage()
    assert(self.tag == 0 and first.tag == 1)
    assert(select("#", ...) == 257)
    assert((...).tag == 2 and select(257, ...).tag == 3)
    return first
end
local function object()
    return setmetatable({tag=0}, {
        __index = function(_, k)
            collectgarbage()
            assert(k=="run")
            return function(...) return check(...) end
        end,
        __call = check,
    })
end
object():run({tag=1}, spread())
assert(object()({tag=1}, spread()).tag == 1)
local function forward(...)
    local callback = function(a, ...) return check({tag=0}, a, ...) end
    callback({tag=1}, ...)
end
forward(spread())
-- The outer call owns its target and evaluated arguments while a
-- nested argument runs. Their temporary slots are live and writable.
do
    local function unused() error("stale target") end
    local function edit()
        local name, target = debug.getlocal(2, 1)
        assert(name == "(temporary)" and target == unused)
        assert(select(2, debug.getlocal(2, 2)) == 12)
        assert(debug.setlocal(2, 1, function(x, y, z) return x.n+y+z end))
        assert(debug.setlocal(2, 2, {n=40}))
        collectgarbage()
        return 1, 2
    end
    local function invoke()
        return unused(12, edit())
    end
    assert(invoke() == 43)

    local receiver = {n=12}
    function receiver:sum(x, y) return self.n+x+y end
    local function change()
        assert(select(2,debug.getlocal(2,1)) == receiver.sum)
        assert(select(2,debug.getlocal(2,2)) == receiver)
        assert(debug.setlocal(2,2,{n=40}))
        collectgarbage()
        return 1, 99
    end
    local function method()
        return receiver:sum(change(), 2)
    end
    assert(method() == 43)

    local function rewrite()
        assert(select(2,debug.getlocal(2,1)) == 4)
        assert(debug.setlocal(2,1,40))
        return 2
    end
    local function pair() return 4, rewrite() end
    local a,b = pair()
    assert(a==40 and b==2)
end

-- Parenthesized calls produce one value. The prefix is still live
-- when a later vararg expression has a fixed result count.
do
    local function change()
        assert(select(2, debug.getlocal(2, 2)) == 40)
        assert(debug.setlocal(2, 2, 41))
        return 2, 99
    end
    local function fixed(...)
        local x,y,z = 40, -change(), ...
        return x,y,z
    end
    local function closed(...)
        return 40, (change())
    end
    local x,y,z = fixed(3,4)
    assert(x==41 and y==-2 and z==3)
    x,y,z = closed()
    assert(x==41 and y==2 and z==nil)
end

-- Replacing a staged argument must also release its old GC root.
do
    local weak = setmetatable({}, {__mode = "v"})
    local function remember()
        local t = {}
        weak[1] = t
        return t
    end
    local function inspect()
        assert(debug.setlocal(2, 2, {tag=40}))
        collectgarbage()
        collectgarbage()
        assert(weak[1] == nil)
        return 2
    end
    local function add(t, n)
        collectgarbage()
        return t.tag+n
    end
    local function run()
        return add(remember(), inspect())
    end
    assert(run() == 42)
end
