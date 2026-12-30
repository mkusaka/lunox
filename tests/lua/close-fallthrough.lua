local expected = debug.getinfo(1,"S").source == "=?" and "(temporary)" or "x"
        local function implicit(x)
            local guard <close> = setmetatable({},{__close=function()
                x=11
                local name,v=debug.getlocal(2,1)
                assert(name==expected and v==1)
                assert(debug.setlocal(2,1,42)==expected and x==11)
            end})
        end
        implicit(1)
        local function scopes()
            local y=2
            do
                local x=1
                local guard <close> = setmetatable({},{__close=function()
                    x=11
                    y=22
                    assert(select(2,debug.getlocal(2,1))==22)
                    assert(select(2,debug.getlocal(2,2))==1)
                    debug.setlocal(2,1,42)
                    debug.setlocal(2,2,43)
                    assert(x==11 and y==42)
                end})
            end
            assert(y==42)
            ::retry::
            local x=1
            local guard <close> = setmetatable({},{__close=function()
                x=11
                assert(select(2,debug.getlocal(2,2))==1)
                debug.setlocal(2,2,43)
                assert(x==11)
            end})
            y=y+1
            if y==43 then goto retry end
        end
        scopes()
        local function rep()
            repeat
                local x=1
                local guard <close> = setmetatable({},{__close=function()
                    x=11
                    assert(select(2,debug.getlocal(2,1))==1)
                    debug.setlocal(2,1,43)
                    assert(x==11)
                end})
            until true
        end
        rep()
