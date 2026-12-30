local function down(n)
  if n==0 then return 10 end
  local r=down(n-1)
  return r+1
end
local nret=0
debug.sethook(function()
  local info=debug.getinfo(2,'fr')
  if info.func~=down then return end
  local _,n=debug.getlocal(2,1)
  local _,value=debug.getlocal(2,info.ftransfer)
  print(nret,n,info.ftransfer,info.ntransfer,value)
  if n==0 then debug.setlocal(2,info.ftransfer,20) end
  nret=nret+1
end,'r')
local answer=down(30)
debug.sethook()
print(nret,answer)
