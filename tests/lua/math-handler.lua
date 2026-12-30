-- A successful metamethod can make the next pair incomparable. The
-- handler must see the edited C arguments and the correct operand order.
for _, maximum in ipairs({false,true}) do
    local extreme = maximum and math.max or math.min
    local mt, token = {}, {}
    local target = setmetatable({},mt)
    local calls = 0
    function mt.__lt()
        calls = calls + 1
        debug.setlocal(2,2,10)
        debug.setlocal(2,3,false)
        return true
    end
    local function handler(reason)
        if debug.getinfo(2,'f').func~=extreme then return 'function' end
        local _,a = debug.getlocal(2,1)
        local _,b = debug.getlocal(2,2)
        local _,c = debug.getlocal(2,3)
        if a~=target or b~=10 or c~=false or debug.getlocal(2,4) then return 'window' end
        local expected = maximum and 'number with boolean' or 'boolean with number'
        if reason~='attempt to compare '..expected then return reason end
        debug.setlocal(2,2,token)
        collectgarbage()
        if extreme(5,9)~=(maximum and 9 or 5) then return 'nested' end
        local _, edited = debug.getlocal(2,2)
        return edited
    end
    local ok, err = xpcall(extreme,handler,target,target,target)
    assert(not ok and calls==1 and err==token,tostring(err))
end
