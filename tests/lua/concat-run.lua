local parts = {"a", "", "b\0", "c", "d"}
local a,b,c,d,e = table.unpack(parts)
assert(a..b..c..d..e == table.concat(parts))
local events = {}
local boundary = setmetatable({}, {__concat = function(_, suffix)
  events[#events+1] = suffix
  coroutine.yield(suffix)
  return "!"..suffix
end})
local t = coroutine.create(function() return a..c..e..boundary..c..d..e end)
local ok, suffix = coroutine.resume(t)
assert(ok and suffix=="b\0cd")
local done, result = coroutine.resume(t)
assert(done and result=="ab\0d!b\0cd" and #events==1)
assert(a..c..e..(17)..c..d..e == "ab\0d17b\0cd")

-- Include empty operands on either side of the rightmost pair. Numeric
-- spellings are captured independently of the concatenation operation.
local samples = {"", "x", "a\0b", -17, 0.25, math.mininteger, math.maxinteger}
local function check_window(x, y, z)
  local guard = {}
  local before, body, after = guard, x..y..z..x..z, guard
  assert(before == guard and after == guard)
  assert(body == table.concat({tostring(x), tostring(y), tostring(z), tostring(x), tostring(z)}))
end
for _, x in ipairs(samples) do
  for _, y in ipairs(samples) do
    for _, z in ipairs(samples) do
      check_window(x, y, z)
    end
  end
end

-- A speculative numeric conversion must not change an operand passed
-- to __concat. A later resume must not restart a completed group.
local calls = 0
local function marker(label)
  return setmetatable({}, {__concat = function(_, right)
    calls = calls + 1
    local prefix = coroutine.yield(label, right)
    return prefix..right
  end})
end
local left, right = marker("left"), marker("right")
local co = coroutine.create(function()
  return "start"..left..(12)..right..(-3.5)
end)
local first, name, value = coroutine.resume(co)
assert(first and name=="right" and type(value)=="number" and value==-3.5)
local second, name2, value2 = coroutine.resume(co, "R")
assert(second and name2=="left" and value2=="12R-3.5")
local last, joined = coroutine.resume(co, "L")
assert(last and joined=="startL12R-3.5" and calls==2)
-- An evaluated prefix occupies live registers while the next operand
-- calls back. Its edits affect the eventual right-to-left reduction.
do
    local function pair_edit()
        local label, value = debug.getlocal(2, 1)
        assert(label == "(temporary)" and value == "old")
        assert(debug.setlocal(2, 1, "new"))
        return "!"
    end
    local function pair() return "old" .. pair_edit() end
    assert(pair() == "new!")

    local function edit()
        assert(select(2, debug.getlocal(2,1)) == tostring)
        assert(select(2, debug.getlocal(2,2)) == "a")
        assert(select(2, debug.getlocal(2,3)) == "b")
        assert(debug.setlocal(2, 2, "A"))
        assert(debug.setlocal(2, 3, 42))
        collectgarbage()
        return "c"
    end
    local function combine()
        return tostring("a" .. "b" .. edit() .. "d")
    end
    assert(combine() == "A42cd")
end

assert(load([=[

-- A line hook sees the copied left operand before the call on the
-- next line. It can replace both inputs and then the reduced result.
do
    local function next_value() return "B" end
    local function combine()
        return "A" ..
            next_value()
    end
    local progress = 0
    local start = debug.getinfo(combine, "S").linedefined
    debug.sethook(function(_, line)
        if debug.getinfo(2,"f").func ~= combine then return end
        if progress==0 and line==start+2 then
            assert(select(2,debug.getlocal(2,1))=="A")
            assert(debug.setlocal(2,1,"X")=="(temporary)")
            progress=1
        elseif progress==1 and line==start+1 then
            assert(select(2,debug.getlocal(2,1))=="X")
            assert(select(2,debug.getlocal(2,2))=="B")
            assert(debug.setlocal(2,2,"Y")=="(temporary)")
            progress=2
        elseif progress==2 and line==start+2 then
            assert(select(2,debug.getlocal(2,1))=="XY")
            assert(debug.setlocal(2,1,"result")=="(temporary)")
            progress=3
        end
    end, "l")
    local result = combine()
    debug.sethook()
    assert(result=="result" and progress==3)
end
]=], "=line-edits"))()
