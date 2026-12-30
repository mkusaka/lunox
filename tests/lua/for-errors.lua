-- FORPREP keeps the original operand and the first failing conversion.
local body=assert(load("local a,b,c=...;for i=a,b,c do break end", "=loop"))
local kind={__name="x\255y\0hidden"}
local bad=setmetatable({},kind)
for n,fn in ipairs{body,assert(load(string.dump(body))),assert(load(string.dump(body,true)))} do
  local prefix=n==3 and "?:?: " or "loop:1: "
  local function check(text,...)
    local ok,msg=pcall(fn,...)
    assert(not ok and msg==prefix..text,msg)
  end
  local suffix=" (number expected, got x\255y)"
  check("bad 'for' initial value"..suffix,bad,1,1)
  check("bad 'for' limit"..suffix,bad,bad,bad)
  check("bad 'for' step"..suffix,bad,1,bad)
  check("'for' step is zero",1,bad,0)
  check("bad 'for' limit"..suffix,1,bad,0.0)
  check("bad 'for' initial value"..suffix,bad,1,0.0)
  check("'for' step is zero",1,1,-0.0)
end
