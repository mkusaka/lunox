-- The slots are positional so stripped dumps exercise the same edits.
local function edit(a,b,c,slot,x)
  local values={}
  for i=a,b,c do
    values[#values+1]=i
    if #values==1 then
      assert(debug.setlocal(1,slot,x))
    end
    if #values>6 then error("loop did not stop") end
  end
  return table.concat(values,",")
end
assert(edit(1,4,1,8,2)=="1,3,5,7")
assert(edit(1,4,1,8,0)=="1,1,1,1")
assert(edit(1,4,1,7,0)=="1")
assert(edit(1,4,1,7,1)=="1,2")
assert(edit(1,3,1,9,math.maxinteger)=="1,"..math.mininteger..","..(math.mininteger+1))
assert(edit(1.0,4.0,1.0,8,0.0)=="1.0")
assert(edit(1.0,4.0,1.0,8,2.0)=="1.0,3.0")
-- A debugger can inject an unordered bound, index or step after FORPREP.
for slot=7,9 do
  assert(edit(1.0,4.0,1.0,slot,0/0)=="1.0")
end
assert(edit(1.0,4.0,math.huge,9,-math.huge)=="1.0")
assert(edit(4.0,1.0,-math.huge,9,math.huge)=="4.0")
assert(edit(4.0,1.0,-1.0,7,3.0)=="4.0,3.0")
assert(not pcall(edit,1,4,0,7,2))
assert(not pcall(edit,1.0,4.0,0.0,7,2.0))

-- The suspended Lua frame is edited through a different thread.
local function suspended(a,b,c)
  local values={}
  for i=a,b,c do
    values[#values+1]=i
    coroutine.yield(i)
  end
  return table.concat(values,",")
end
local co=coroutine.create(suspended)
local function resume(expected,...)
  local ok,value=coroutine.resume(co,...)
  assert(ok and value==expected)
end
resume(1,1,4,1)
assert(debug.setlocal(co,1,6,2))
resume(3)
assert(debug.setlocal(co,1,7,10))
resume(12)
assert(debug.setlocal(co,1,5,0))
resume("1,3,12")
assert(coroutine.status(co)=="dead")

-- Only Lua's six C-locale whitespace bytes may surround a signed bound.
for _,space in ipairs{" ", "\t", "\n", "\v", "\f", "\r", "\r \t"} do
  local function endpoint(start, bound, step)
    local seen={}
    for i=start,bound,step do
      assert(math.type(i)=="integer")
      seen[#seen+1]=i
      if #seen>3 then error("unexpected bound") end
    end
    return table.concat(seen,",")
  end
  assert(endpoint(1,space.."+3"..space,1)=="1,2,3")
  assert(endpoint(-1,space.."-3"..space,-1)=="-1,-2,-3")
  assert(endpoint(math.mininteger,space.."-9223372036854775808"..space,1)==tostring(math.mininteger))
  assert(endpoint(math.maxinteger,space.."+9223372036854775807"..space,-1)==tostring(math.maxinteger))
  for _,bad in ipairs{"+","-","++2","- 2","3\0","\2552","\194\1603"} do
    assert(not pcall(endpoint,1,space..bad..space,1))
  end
end
