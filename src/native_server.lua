 -- The wire format carries data only. Never evaluate a request as Lua text.
local input, output = io.stdin, io.stdout
io.output(io.stderr)
local pack, unpack = string.pack, string.unpack
local handles, ids = {}, {}
local function encode(v, depth)
  if depth > 32 then error("native result is cyclic or too deep") end
  local t = type(v)
  if t == "nil" then return "n"
  elseif t == "boolean" then return v and "t" or "f"
  elseif t == "number" then
    if math.type(v) == "integer" then return "i"..pack("<i8",v) end
    return "d"..pack("<d",v)
  elseif t == "string" then return "s"..pack("<s4",v)
  elseif t == "function" then
    local id = ids[v]
    if not id then
      id = #handles+1
      handles[id], ids[v] = v, id
    end
    return "F"..pack("<I4",id)
  elseif t == "table" then
    local items = {"T"}
    for k,x in next,v do
      items[#items+1] = encode(k,depth+1)
      items[#items+1] = encode(x,depth+1)
    end
    return table.concat(items).."!"
  end
  error("unsupported native result: "..t)
end
local function scalar(s,p)
  local tag = s:sub(p,p)
  p = p+1
  if tag == "n" then return nil,p
  elseif tag == "t" then return true,p
  elseif tag == "f" then return false,p
  elseif tag == "i" then return unpack("<i8",s,p)
  elseif tag == "d" then return unpack("<d",s,p)
  elseif tag == "s" then return unpack("<s4",s,p) end
  error("invalid native argument")
end
local function call(s)
  local id,n,p = unpack("<I4I4",s,2)
  if n > 65535 then error("too many native arguments") end
  local args = {}
  for i=1,n do args[i],p = scalar(s,p) end
  return assert(handles[id])(table.unpack(args,1,n))
end
local function dispatch(s)
  if s == "?" then return _VERSION end
  local before = {}
  for k,v in next,_G do before[k] = v end
  local results
  if s:sub(1,1) == "L" then
    local path, symbol = unpack("<s4s4",s,2)
    results = table.pack(package.loadlib(path,symbol))
  else
    results = table.pack(call(s))
  end
  local parts = {"+"}
  for k,v in next,_G do
    if not rawequal(before[k],v) and type(k)=="string" then
      parts[#parts+1] = encode(k,0)..encode(v,0)
    end
  end
  for k in next,before do
    if _G[k]==nil and type(k)=="string" then parts[#parts+1] = encode(k,0).."n" end
  end
  parts[#parts+1] = "!"..pack("<I4",results.n)
  for i=1,results.n do parts[#parts+1] = encode(results[i],0) end
  return table.concat(parts)
end
while true do
  local header = input:read(4)
  if not header then break end
  local size = unpack("<I4",header)
  local ok,result = pcall(dispatch,assert(input:read(size)))
  if not ok then result = "-"..tostring(result) end
  output:write(pack("<s4",result))
  output:flush()
end
