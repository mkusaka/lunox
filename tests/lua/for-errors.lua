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

-- Preserve which operand failed, including errors which share a type.
local function invalid(label)
    return setmetatable({}, {__name=label})
end
local function cases(label) return {invalid(label), 0, 1, -0.0, 1.0} end
local function expected(i,j,k)
    local function bad(which, label)
        return "bad 'for' "..which.." (number expected, got "..label..")"
    end
    if (i==2 or i==3) and k==2 then return "'for' step is zero" end
    if j==1 then return bad("limit","last") end
    if k==1 then return bad("step","step") end
    if i==1 then return bad("initial value","first") end
    if k==2 or k==4 then return "'for' step is zero" end
end
for n,fn in ipairs{body,assert(load(string.dump(body))),assert(load(string.dump(body,true)))} do
    local prefix=n==3 and "?:?: " or "loop:1: "
    for i,a in ipairs(cases("first")) do
        for j,b in ipairs(cases("last")) do
            for k,c in ipairs(cases("step")) do
                local ok,msg=pcall(fn,a,b,c)
                local why=expected(i,j,k)
                assert(ok==(why==nil),msg)
                if why then assert(msg==prefix..why,msg) end
            end
        end
    end
end
