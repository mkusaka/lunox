for _,how in ipairs{'plain','custom','error'} do
  local function custom(t)
    if how=='error' then error('stop',0) end
    return next,t,nil
  end
  local t={42}
  if how~='plain' then setmetatable(t,{__pairs=custom}) end
  local function down(n)
    if n==0 then
      local iter,state,key=pairs(t)
      return iter(state,key)
    end
    local a,b=down(n-1)
    return a,b
  end
  debug.sethook(function(event)
    local f=debug.getinfo(2,'f').func
    if f==custom or f==pairs or f==next then
      print(how,event,f==custom and 'custom' or f==pairs and 'pairs' or 'next')
    end
  end,'cr')
  local ok,a,b=pcall(down,35)
  debug.sethook()
  print(ok,a,b)
end
