-- The protected call, its callee and the outer callers have separate hooks.
for _,protect in ipairs{pcall,xpcall} do
  for _,action in ipairs{'delete','throw','return','tail','recover'} do
    local function rec(n)
      if n==0 then return n end
      if action=='tail' and n==5 then return rec(n-1) end
      local x
      if n==7 then
        local ok,v
        if protect==pcall then
          ok,v=pcall(rec,n-1)
        else
          ok,v=xpcall(rec,function(e) return e end,n-1)
        end
        if not ok and action~='recover' then error(v,0) end
        x=ok and v or 10
      else
        x=rec(n-1)
      end
      return x+1
    end
    local calls,returns,tails=0,0,0
    local function cb(ev)
      local f=debug.getinfo(2,'f').func
      if f==pcall or f==xpcall then print(f==pcall,ev) end
      if f~=rec then return end
      local _,n=debug.getlocal(2,1)
      if ev=='call' then calls=calls+1
      elseif ev=='return' then returns=returns+1
      else tails=tails+1 end
      if n==3 then
        if action=='delete' then debug.sethook()
        elseif (action=='throw' and ev=='call') or
               ((action=='return' or action=='recover') and ev=='return') then
          error('hook failed',0)
        end
      end
    end
    debug.sethook(cb,'cr')
    local ok,r=pcall(rec,35)
    debug.sethook()
    print(action,ok,r,calls,returns,tails,debug.getinfo(1,'S').what)
  end
end
