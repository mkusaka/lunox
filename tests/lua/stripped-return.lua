local function f(a)
    local x = a+1
    local y = x+1
end
local stripped = assert(load(string.dump(f, true)))
local seen = 0
debug.sethook(function(ev)
    if ev == 'return' and debug.getinfo(2,'f').func == stripped then
        for i=1,3 do
            local key,value=debug.getlocal(2,i)
            assert(key=='(temporary)' and value==i+6)
        end
        seen=seen+1
    end
end,'r')
stripped(7)
debug.sethook()
assert(seen==1)
