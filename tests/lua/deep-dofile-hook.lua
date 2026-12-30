local filename=os.tmpname()
local file=assert(io.open(filename,'w'))
file:write("return 40,2")
file:close()
local function down(n)
  if n==0 then
    local a,b=dofile(filename)
    return a+b
  end
  local r=down(n-1)
  return r
end
debug.sethook(function(ev)
  local info=debug.getinfo(2,'fS')
  if info.func==dofile then print(ev,'dofile') end
  if info.what=='main' then print(ev,'chunk') end
end,'cr')
local value=down(35)
debug.sethook()
os.remove(filename)
print(value)
