local expected = debug.getinfo(1,"S").source == "=?" and "(temporary)" or "x"
        local weak=setmetatable({}, {__mode='v'})
        local function f()
            local x={}
            weak[1]=x
            local guard <close> = setmetatable({},{__close=function()
                collectgarbage()
                assert(weak[1]~=nil)
                assert(debug.setlocal(2,1,42)==expected)
                collectgarbage()
                collectgarbage()
                assert(weak[1]==nil)
            end})
            return x
        end
        assert(f()==42)
        assert(coroutine.wrap(f)()==42)
