-- Close methods that recovery runs after a resume count as native levels.
local function tbc(tag) return setmetatable({}, {__close=function(_,e) print('ran', tag, (tostring(e):gsub('^.-:%d+: ',''))) end}) end
local function nest(k, f) if k==0 then return f() end local res={pcall(nest,k-1,f)} if not res[1] then error(res[2],0) end return table.unpack(res,2) end
for _, k in ipairs{0, 194, 195, 196, 197} do
  local co=coroutine.create(function() return pcall(function() local a <close> = tbc(k..' 1') local b <close> = tbc(k..' 2') coroutine.yield() error('late', 0) end) end) coroutine.resume(co)
  local res={pcall(nest, k, function() return coroutine.resume(co) end)} print('lua-err', k, res[1], res[2], res[3], res[4] and (tostring(res[4]):gsub('^.-:%d+: ','')))
end
