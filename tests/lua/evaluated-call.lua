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
-- List fields are installed by SETLIST. A record in the same batch
-- runs first, while a record following a complete batch wins.
do
    assert(({1, [1]=2})[1] == 1)
    assert(({1, [1]=2, 3})[2] == 3)
    local function batch(n)
        local src = "return {" .. string.rep("1,", n) .. "[1]=2}"
        local make = assert(load(src))
        local expected = n < 50 and 1 or 2
        assert(make()[1] == expected)
        for _, strip in ipairs({false,true}) do
            assert(assert(load(string.dump(make,strip)))()[1] == expected)
        end
    end
    batch(49)
    batch(50)
    batch(51)
    local function edit()
        local label, t = debug.getlocal(2, 1)
        assert(label=="(temporary)" and t[1]==12 and t.k==3)
        assert(select(2,debug.getlocal(2,2))==11)
        assert(debug.setlocal(2,2,{n=40}))
        collectgarbage()
        return 2,3
    end
    local function make() return {11, [1]=12, k=3, edit()} end
    local t=make()
    assert(t[1].n==40 and t[2]==2 and t[3]==3)
end

-- A message handler sees uncommitted outer operands even though the
-- innermost argument failed. The restored prefix must remain mutable.
do
    local function fail(x,...) error("expected",0) end
    local function use(...) return ... end
    local function middle() return use({n=41}, use(39, fail(42,43))) end
    local function handler(message)
        local function read(i)
            local label, v = debug.getlocal(5,i)
            assert(label=="(temporary)")
            return v
        end
        assert(read(1)==use and read(2).n==41 and read(3)==use and read(4)==39)
        assert(read(5)==fail and read(6)==nil and read(7)==43)
        assert(debug.setlocal(4,2,{n=99}))
        assert(debug.setlocal(4,7,44))
        collectgarbage()
        assert(read(2).n==99 and select(2,debug.getlocal(3,-1))==44)
        return message
    end
    local ok,err=xpcall(middle,handler)
    assert(not ok and err=="expected")
end

assert(load([=[

-- The declaration runs on the first initializer line. Its hook's
-- spare slots must not hide the evaluated prefix at the next line.
do
    local function second() return 2 end
    local function pair()
        local a,b =
            40,
            second()
        return a,b
    end
    local function run(f)
        local first = debug.getinfo(f,"S").linedefined
        local seen = {}
        debug.sethook(function(_,line)
            if debug.getinfo(2,"f").func == f then
                seen[#seen+1] = line-first
                if line == first+3 then
                    local name, value = debug.getlocal(2,1)
                    assert(name=="(temporary)" and value==40)
                    assert(debug.setlocal(2,1,41))
                end
            end
        end,"l")
        local a,b = f()
        debug.sethook()
        assert(a==41 and b==2 and table.concat(seen,",")=="2,3,4")
    end
    run(pair)
    local binary = assert(load(string.dump(pair)))
    debug.setupvalue(binary,1,second)
    run(binary)
end
]=], "=initializer-edits"))()

-- Nested constructors share the caller's register order. A temporary
-- indexed table stays live while its computed key runs.
do
    local function outer(a,b) return a,b end
    local function items() return {1,2} end
    local function leaf()
        local function read(i) return select(2, debug.getlocal(3,i)) end
        assert(read(1)==outer and read(2)==30)
        assert(type(read(3))=="table" and read(4)==11)
        assert(type(read(5))=="table" and read(6)==22)
        assert(read(7)[2]==2)
        assert(debug.setlocal(2,2,40))
        assert(debug.setlocal(2,4,12))
        assert(debug.setlocal(2,6,23))
        assert(debug.setlocal(2,7,{1,42}))
        collectgarbage()
        return 2
    end
    local function run() return outer(30,{11,{22,items()[leaf()]}}) end
    local a,t=run()
    assert(a==40 and t[1]==12 and t[2][1]==23 and t[2][2]==42)
end

-- The index and RHS can both replace a saved assignment receiver.
-- A captured table is loaded after a call key, before a literal key.
do
    local original, middle, last = {}, {}, {}
    local function make() return original end
    local function key()
        assert(select(2,debug.getlocal(2,1))==original)
        assert(debug.setlocal(2,1,middle))
        return 1
    end
    local function rhs()
        assert(select(2,debug.getlocal(2,1))==middle)
        assert(select(2,debug.getlocal(2,2))==1)
        assert(debug.setlocal(2,1,last))
        assert(debug.setlocal(2,2,2))
        collectgarbage()
        return 42
    end
    local function assign() make()[key()]=rhs() end
    assign()
    assert(last[2]==42 and next(original)==nil and next(middle)==nil)

    local function computed() return 3 end
    local function edit()
        assert(select(2,debug.getlocal(2,1))==3)
        assert(select(2,debug.getlocal(2,2))==original)
        assert(debug.setlocal(2,1,4))
        assert(debug.setlocal(2,2,last))
        return 43
    end
    local function captured() original[computed()]=edit() end
    captured()
    assert(last[4]==43 and next(original)==nil)
    local function update()
        assert(select(2,debug.getlocal(2,1))==original)
        assert(select(2,debug.getlocal(2,2))==256)
        assert(debug.setlocal(2,1,last))
        assert(debug.setlocal(2,2,5))
        return 44
    end
    local function wide() original[256]=update() end
    wide()
    assert(last[5]==44 and next(original)==nil)
end

assert(load([=[
    local function child() return 1 end
    local function make()
        local a =
            {child()}
        return a
    end
    local function run(f)
        local first = debug.getinfo(f,"S").linedefined
        local seen = {}
        debug.sethook(function(_,line)
            if debug.getinfo(2,"f").func==f then
                seen[#seen+1]=line-first
            end
        end,"l")
        local t=f()
        debug.sethook()
        assert(t[1]==1 and table.concat(seen,",")=="1,2,3")
    end
    run(make)
    local binary=assert(load(string.dump(make)))
    debug.setupvalue(binary,1,child)
    run(binary)
]=], "=constructor-lines"))()
