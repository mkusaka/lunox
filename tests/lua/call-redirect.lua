local function check()
    local function chain(leaf,n)
        local receivers={}
        for i=1,n do
            leaf=setmetatable({}, {__call=leaf})
            receivers[i]=leaf
        end
        return leaf, receivers
    end
    local target, receivers
    local function tail() return target(21,22) end
    local function ordinary() local args=target(21,22) return args end
    local function ok(f)
        local values=f()
        assert(#values==17 and values[16]==21 and values[17]==22)
        for i=1,15 do assert(values[i]==receivers[i]) end
    end
    local function failure(f, message)
        local success,why=pcall(f)
        assert(not success and why:find(message,1,true))
        success,why=coroutine.resume(coroutine.create(f))
        assert(not success and why:find(message,1,true))
    end
    target,receivers=chain(function(...) return {...} end,15)
    ok(ordinary)
    ok(tail)
    target=chain({},15)
    failure(ordinary,"attempt to call a table value")
    failure(tail,"attempt to call a table value")
    target=chain(function() error('unreachable') end,16)
    failure(ordinary,"'__call' chain too long")
    failure(tail,"'__call' chain too long")
end
check()
assert(load(string.dump(check)))()
print('call redirect ok')
