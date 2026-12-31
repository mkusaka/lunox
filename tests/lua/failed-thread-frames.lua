-- A failed coroutine keeps library callback frames until its reset.
if debug.getinfo(1,'l').currentline<0 then return end -- needs line data
local log
local function short(v)
 return type(v)=='table' and 'table' or (tostring(v):gsub('^.-:(%d+: )','%1'))
end
local function guard(n)
 return setmetatable({},{__close=function(_,e) log[#log+1]=n..'='..short(e) end})
end
local failures={
 explicit=function() error('x',0) end,
 runtime=function() local t;return t.field end,
 divide=function() return 1//0 end,
 meta=function() return setmetatable({},{__index=function() error({},0) end}).x end,
 closer=function()
  local g<close> =setmetatable({},{__close=function() error('late',0) end})
  local h<close> =guard'h'
  return 1
 end,
 forin=function()
  for i in function(_,i) return (i or 0)+1 end,nil,nil,guard'for' do error('loop',0) end
 end,
 caught=function()
  local ok,e=pcall(function() local g<close> =guard'caught';error('in',0) end)
  assert(not ok and e=='in' and #log==1)
  local ok2,e2=xpcall(function() error('h',0) end,function(m) return m..'!' end)
  assert(not ok2 and e2=='h!')
  error('after',0)
 end,
 reader=function()
  local f,e=load(function() error('read',0) end)
  assert(not f and e=='read')
  error('parsed',0)
 end,
 deep=function()
  local function down(n)
   local g<close> =n%100==0 and guard('d'..n) or nil
   if n==0 then error('deep',0) end
   local r=down(n-1);return r
  end
  local r=down(300);return r
 end,
}
local callers={
 direct=function(f) local r=f();return r end,
 sort=function(f) table.sort({3,2,1},f) end,
 gsub=function(f) local r=string.gsub('a','.',f);return r end,
 tostring=function(f) local r=tostring(setmetatable({},{__tostring=f}));return r end,
 pairs=function(f) local r=pairs(setmetatable({},{__pairs=f}));return r end,
 arith=function(f) local r=setmetatable({},{__add=f})+1;return r end,
 require=function() local r=require('m');return r end,
 nested=function(f)
  table.sort({2,1},function() local g<close> =guard'n';string.gsub('a','.',f) end)
 end,
}
local function wrap(f)
 return function() local mark='live';local g<close> =guard'inner';local r=f();return r,mark end
end
local function names(co)
 local rows={}
 for level=0,400 do
  local i=debug.getinfo(co,level,'Sln')
  if not i then break end
  local text=i.what=='Lua' and 'L'..i.currentline or 'C:'..tostring(i.name)
  local n=1
  while true do
   local k,v=debug.getlocal(co,level,n)
   if not k then break end
   if k:sub(1,1)~='(' then text=text..','..k..(type(v)=='table' and '' or '='..tostring(v):gsub('function.*','f')) end
   n=n+1
  end
  -- Leave out the middle of the deep recursion.
  if level<8 or level>300 or not text:find(',n=',1,true) then rows[#rows+1]=text end
 end
 return table.concat(rows,' | ')
end
-- Innermost frames, the error, and the guards closed before the reset
-- and by it, for each failure.
local frames={
 explicit={'C:error | L11','x','',''},
 runtime={'L12,t=nil',"12: attempt to index a nil value (local 't')",'',''},
 divide={'L13','13: attempt to divide by zero','',''},
 meta={'C:error | L14 | L14','table','',''},
 closer={'C:error | L16 | L18,g,h','late','h=nil',''},
 forin={'C:error | L21,i=1','loop','','for=loop'},
 caught={'C:error | L28,ok=false,e=in,ok2=false,e2=h!','after','caught=in',''},
 reader={'C:error | L33,f=nil,e=read','parsed','',''},
 deep={'C:error | L38,n=0,g | L39,n=1,g=nil | L39,n=2,g=nil | L39,n=3,g=nil | L39,n=4,g=nil'
  ..' | L39,n=5,g=nil | L39,n=6,g=nil | L39,n=300,g | L41,down=f','deep','',
  'd0=deep;d100=deep;d200=deep;d300=deep'},
}
local outer={
 direct='L45,f=f',sort='C:sort | L46,f=f',gsub='C:gsub | L47,f=f',tostring='C:tostring | L48,f=f',
 pairs='C:pairs | L49,f=f',arith='L50,f=f',require='C:require | L51',
 nested='C:gsub | L53,g | C:sort | L53,f=f',
}
local function join(...)
 local parts={}
 for _,v in ipairs{...} do if v~='' then parts[#parts+1]=v end end
 return table.concat(parts,';')
end
for _,binary in ipairs{false,true} do
 for c,tail in pairs(outer) do
  for k,want in pairs(frames) do
   log={}
   local body=wrap(failures[k])
   if binary then
    -- Binary chunks run in the register VM. Reattach the captures.
    local copy=load(string.dump(body))
    for i=1,3 do
     if debug.getupvalue(body,i) then debug.upvaluejoin(copy,i,body,i) end
    end
    body=copy
   end
   package.loaded.m=nil
   package.searchers={function() return body end}
   local co=coroutine.create(function() local g<close> =guard'outer';return callers[c](body) end)
   local ok,e=coroutine.resume(co)
   local tag=k..' in '..c
   assert(not ok and short(e)==want[2],tag)
   assert(table.concat(log,';')==want[3],tag)
   collectgarbage()
   local rows=want[1]..' | L57,mark=live,g | '..tail..' | L117,g'
   local got=names(co)
   assert(got==rows,tag..'\n'..got..'\n'..rows)
   local closed,last=coroutine.close(co)
   assert(not closed and short(last)==want[2],tag)
   local order=join(want[3],want[4],'inner='..want[2],c=='nested' and 'n='..want[2] or '','outer='..want[2])
   assert(table.concat(log,';')==order,tag..table.concat(log,';'))
  end
 end
end
