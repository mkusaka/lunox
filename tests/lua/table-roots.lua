local function check()
 for _, name in ipairs({'move','insert','remove','sort'}) do
  local weak = setmetatable({},{__mode='v'})
  local prev = 0
  local observed = {}
  local proxy=setmetatable({},{
    __len=function() return 4 end,
    __index=function(_,k)
       collectgarbage()
       observed[#observed+1] = weak[prev] and 'y' or 'n'
       local obj={k}
       weak[k]=obj
       prev=k
       return obj
    end,
    __newindex=function(_,k,v)
       if v then assert(v[1]) end
    end
  })
  if name=='move' then table.move(proxy,1,4,5)
  elseif name=='insert' then table.insert(proxy,1,{1})
  elseif name=='remove' then local t=table.remove(proxy,1); assert(t[1]==1)
  else table.sort(proxy,function(a,b)return a[1]<b[1] end) end
  -- Only the first removed element and active sort operands survive
  -- between reads. A completed copy does not keep its old value alive.
  local expected={move='nnnn',insert='nnnn',remove='nynn',sort='nynynnynynyny'}
  assert(table.concat(observed)==expected[name], name..' '..table.concat(observed))
 end
  local weak = setmetatable({}, {__mode='v'})
  local trace, data = '', {4,3,2,1}
  local function result(k,v)
    collectgarbage('collect')
    if weak[1] then trace = trace..k end
    local extra={}
    weak[1]=extra
    return v,extra
  end
  local proxy = setmetatable({}, {
    __len=function() return result('L',#data) end,
    __index=function(_,k) return result('R',data[k]) end,
    __newindex=function(_,k,v) data[k]=v;return result('W',{}) end
  })
  table.sort(proxy, function(a,b) return result('C',a<b) end)
  assert(trace=='', 'sort '..trace)
  trace=''
  table.move(proxy,1,4,5)
  assert(trace=='', 'move '..trace)
  trace=''
  table.unpack(proxy)
  assert(trace=='', 'unpack '..trace)
  trace=''
  table.remove(proxy,1)
  assert(trace=='', 'remove '..trace)
end
check()
assert(load(string.dump(check)))()
print('table roots ok')
