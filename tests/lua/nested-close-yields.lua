-- Each protected call starts inside a suspended close method.
-- Force a fresh error at one selected level after the inner calls finish.
local function trial(limit,fail)
    local calls,original,handled={},{},{}
    local function nested(i)
        local function transform(e)
            calls[i]=(calls[i] or 0)+1
            return {source=e,level=i}
        end
        original[i]={}
        local ok,e=xpcall(function()
            local x <close> = setmetatable({}, {__close=function(_,pending)
                assert(pending.level==i and pending.source==original[i])
                handled[i]=pending
                coroutine.yield(i,pending)
                if i<limit then nested(i+1) end
                assert(not pcall(error,{},0))
                coroutine.yield(-i,pending)
                if i==fail then error(pending,0) end
            end})
            error(original[i],0)
        end,transform)
        assert(not ok and calls[i]==(i==fail and 2 or 1))
        assert(i==fail or e==handled[i])
        if i==fail then assert(e.source==handled[i]) end
    end
    local co=coroutine.wrap(function() nested(1) return true end)
    for i=1,limit do
        local tag,p=co()
        assert(tag==i and p==handled[i])
        collectgarbage()
    end
    for i=limit,1,-1 do
        local tag,p=co()
        assert(tag==-i and p==handled[i])
        collectgarbage()
    end
    assert(co())
end
trial(6,0)
trial(6,1)
trial(6,3)
trial(6,6)

-- A handler result must survive a yield after dropping the method argument.
-- The observer holds weak values only.
local function weak_trial(limit)
    local errors=setmetatable({},{__mode="v"})
    local function nest(i)
        local ok,e=xpcall(function()
            local x <close> = setmetatable({}, {__close=function(_,pending)
                assert(pending==errors[i])
                pending=nil
                coroutine.yield(i)
                if i<limit then nest(i+1) end
                collectgarbage()
                assert(errors[i] and errors[i].level==i)
            end})
            error(i,0)
        end,function(reason)
            local fresh={level=reason}
            errors[i]=fresh
            return fresh
        end)
        assert(not ok and e==errors[i] and e.level==i)
    end
    local co=coroutine.wrap(function() nest(1) return true end)
    for i=1,limit do
        assert(co()==i)
        collectgarbage()
        for j=1,i do assert(errors[j] and errors[j].level==j) end
    end
    assert(co())
    co=nil
    collectgarbage()
    collectgarbage()
    assert(next(errors)==nil)
end
weak_trial(6)

-- Reset discards the suspended error and skips the prior message handler.
local function abandon(fail)
    local original, replacement, seen, calls={},{},{},0
    local function handler(e)
        calls=calls+1
        return {value=e}
    end
    local function guard(label)
        return setmetatable({}, {__close=function(_,e)
            seen[#seen+1]={label,e}
            if label=="head" then
                coroutine.yield(e)
                error("abandoned close resumed")
            elseif label=="middle" and fail then
                error(replacement,0)
            end
        end})
    end
    local thread=coroutine.create(function()
        xpcall(function()
            local a <close> = guard("tail")
            local b <close> = guard("middle")
            local c <close> = guard("head")
            error(original,0)
        end,handler)
    end)
    local ok,result=coroutine.resume(thread)
    assert(ok and result.value==original and result==seen[1][2])
    collectgarbage()
    local closed,e=coroutine.close(thread)
    assert(closed==not fail and (not fail or e==replacement))
    assert(calls==1 and #seen==3)
    assert(seen[2][1]=="middle" and seen[2][2]==nil)
    assert(seen[3][1]=="tail" and seen[3][2]==(fail and replacement or nil))
    assert(coroutine.close(thread) and #seen==3)
end
abandon(false)
abandon(true)
