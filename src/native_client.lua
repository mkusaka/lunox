-- Native RPC proxies for an explicitly installed trusted host.
local send = __lunox_request
__lunox_request = nil
local pack, unpack, sub = string.pack, string.unpack, string.sub
local concat, expand, select, kind = table.concat, table.unpack, select, type
local err, raw, globals, numeric = error, rawset, _G, math.type
local functions, request = {}, nil
local function scalar(x)
  local t = kind(x)
  if t == "nil" then return "n"
  elseif t == "boolean" then return x and "t" or "f"
  elseif t == "number" then
    if numeric(x) == "integer" then return "i"..pack("<i8",x) end
    return "d"..pack("<d",x)
  elseif t == "string" then return "s"..pack("<s4",x) end
  err("unsupported native argument: "..t)
end
local function proxy(id)
  return function(...)
    local n = select("#",...)
    local parts = {"C",pack("<I4I4",id,n)}
    for i=1,n do parts[i+2] = scalar(select(i,...)) end
    return request(concat(parts))
  end
end
local function decode(s,p,depth)
  if depth > 32 then err("native response too deep") end
  local tag = sub(s,p,p)
  p = p+1
  if tag == "n" then return nil,p
  elseif tag == "t" then return true,p
  elseif tag == "f" then return false,p
  elseif tag == "i" then return unpack("<i8",s,p)
  elseif tag == "d" then return unpack("<d",s,p)
  elseif tag == "s" then return unpack("<s4",s,p)
  elseif tag == "F" then
    local id
    id,p = unpack("<I4",s,p)
    functions[id] = functions[id] or proxy(id)
    return functions[id],p
  elseif tag == "T" then
    local t = {}
    while sub(s,p,p) ~= "!" do
      local k,v
      k,p = decode(s,p,depth+1)
      v,p = decode(s,p,depth+1)
      t[k] = v
    end
    return t,p+1
  end
  err("malformed native response")
end
request = function(frame)
  local s,p = send(frame),2
  if sub(s,1,1) ~= "+" then err(sub(s,2),2) end
  while sub(s,p,p) ~= "!" do
    local k,v
    k,p = decode(s,p,0)
    v,p = decode(s,p,0)
    raw(globals,k,v)
  end
  local n,values = 0,{}
  n,p = unpack("<I4",s,p+1)
  for i=1,n do values[i],p = decode(s,p,0) end
  return expand(values,1,n)
end
local pkg = package
local function loadlib(path,symbol)
  return request("L"..pack("<s4s4",path,symbol))
end
pkg.loadlib = loadlib
if pkg.cpath == "" then pkg.cpath = "./lib/lua/5.5/?.so;./?.so" end
local function search(name,root)
  local key = root and name:match("^([^.]+)%.") or name
  if root and key == name then return end
  local file,why = pkg.searchpath(key,pkg.cpath)
  if not file then return why end
  local mod = name:gsub("%.","_")
  local prefix,suffix = mod:match("^([^-]*)%-(.*)$")
  local f,msg,stage = loadlib(file,"luaopen_"..(prefix or mod))
  if not f and suffix and stage=="init" then
    f,msg,stage = loadlib(file,"luaopen_"..suffix)
  end
  if f then return f,file end
  if root and stage=="init" then return "no module '"..name.."' in file '"..file.."'" end
  err("error loading module '"..name.."' from file '"..file.."':\n\t"..msg)
end
pkg.searchers[3] = function(name) return search(name,false) end
pkg.searchers[4] = function(name) return search(name,true) end
