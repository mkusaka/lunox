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
assert(edit(4.0,1.0,-1.0,7,3.0)=="4.0,3.0")
assert(not pcall(edit,1,4,0,7,2))
assert(not pcall(edit,1.0,4.0,0.0,7,2.0))
