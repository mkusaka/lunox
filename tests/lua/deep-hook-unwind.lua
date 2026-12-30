for _,action in ipairs{'delete','throw','return','tail'} do
  local function rec(n)
    if n==0 then return n end
    if action=='tail' and n==5 then return rec(n-1) end
    local x=rec(n-1)
    return x+1
  end
  local calls,returns,tails=0,0,0
  local function cb(ev)
    if debug.getinfo(2,'f').func~=rec then return end
    local _,n=debug.getlocal(2,1)
    if ev=='call' then calls=calls+1
    elseif ev=='return' then returns=returns+1
    else tails=tails+1 end
    if n==3 then
      if action=='delete' then debug.sethook()
      elseif (action=='throw' and ev=='call') or (action=='return' and ev=='return') then error('hook failed',0) end
    end
  end
  debug.sethook(cb,'cr')
  local ok,r=pcall(rec,35)
  debug.sethook()
  print(action,ok,r,calls,returns,tails,debug.getinfo(1,'S').what)
end
