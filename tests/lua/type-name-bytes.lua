local a=setmetatable({},{__name="a\255\0ignored"})
local b=setmetatable({},{__name="a\254"})
local function check(test,body,label)
  for n,fn in ipairs{test,assert(load(string.dump(test))),assert(load(string.dump(test,true)))} do
    local ok,err=pcall(fn,a,b)
    local suffix=label and n<3 and debug.getlocal(test,1)=="x" and " (local 'x')" or ""
    assert(not ok and err:match("attempt .*")=="attempt to "..body..suffix,err)
  end
end
check(function(x,y) return x+2 end,"perform arithmetic on a a\255 value",true)
check(function(x,y) return x<y end,"compare a\255 with a\254")
check(function(x,y) return x<x end,"compare two a\255 values")
check(function(x,y) return -x end,"perform arithmetic on a a\255 value",true)
check(function(x,y) return x.."!" end,"concatenate a a\255 value",true)
check(function(x,y) return x() end,"call a a\255 value",true)
check(function(x,y) return x&1 end,"perform bitwise operation on a a\255 value",true)
