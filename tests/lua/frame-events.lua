-- Order of events for the frame moves that verification/transitions.rs keeps
-- as its own copies, and for the message handler that a call restores.
-- Each section is named after its move. Compared with the reference.
local log = {}
local function note(...) log[#log + 1] = table.concat({...}, " ") end
local function flush(name) print(name, table.concat(log, ",")) log = {} end
local function tbc(tag, f)
  return setmetatable({}, {__close = function(_, e) note(tag, tostring(e)) if f then f() end end})
end

-- push, end: frames leave in return order, with their own registrations
local function leaf() local a <close> = tbc("leaf") note("body") return "r" end
local function mid() local a <close> = tbc("mid") return (leaf()) end
note(mid()) flush("end")

-- register, close: newest first through blocks, break and goto
do
  local a <close> = tbc("a")
  for i = 1, 2 do
    local b <close> = tbc("b" .. i)
    if i == 2 then break end
    local c <close> = tbc("c" .. i)
  end
  do local d <close> = tbc("d") goto out end
  ::out::
  note("out")
end
flush("register")

-- substitution: callbacks return, fail and register inside gsub
note(pcall(string.gsub, "abc", "%a", function(c)
  local x <close> = tbc("cb" .. c)
  if c == "b" then error("stop", 0) end
  return c
end) and "?" or "caught")
note((string.gsub("xy", "%a", function(c)
  return (string.gsub(c, ".", function(d) note("inner", d) return d:upper() end))
end)))
flush("substitution")

-- raise, closer returns: each closer gets the newest error
note(tostring(select(2, pcall(function()
  local a <close> = tbc("a")
  local b <close> = tbc("b", function() error("from-b", 0) end)
  local function f() local c <close> = tbc("c", function() error("from-c", 0) end) error("first", 0) end
  f()
end))))
flush("raise")

-- raise across a yield in a close method
local co = coroutine.wrap(function()
  note(tostring(select(2, pcall(function()
    local a <close> = tbc("a")
    local b <close> = tbc("b", function() coroutine.yield("y") note("resumed") end)
    error("e", 0)
  end))))
  return "done"
end)
note(co()) note(co()) flush("yield-in-close")

-- retain: a self-close under a synchronous callback keeps the lists for reset
local self = coroutine.create(function()
  local a <close> = tbc("a")
  table.sort({2, 1, 3}, function(x, y)
    local b <close> = tbc("cmp")
    coroutine.close()
  end)
end)
note(tostring(coroutine.resume(self))) note(coroutine.status(self)) flush("retain")

-- reset: every registration runs once, newest first, errors replacing
local held = coroutine.create(function()
  local a <close> = tbc("a")
  pcall(function()
    local b <close> = tbc("b", function() error("close-b", 0) end)
    local function f() local c <close> = tbc("c") coroutine.yield() end
    f()
  end)
end)
note(tostring(coroutine.resume(held))) note(tostring(select(2, coroutine.close(held)))) flush("reset")

-- the message handler in force is the enclosing one again after each exit
local function outer(m) note("outer", tostring(m)) return "O" end
local function inner(m) note("inner", tostring(m)) return "I" end
local function probe(tag, f)
  note(tag)
  note(tostring(select(2, xpcall(function() f() error("after", 0) end, outer))))
end
probe("success", function() xpcall(function() end, inner) end)
probe("error", function() xpcall(function() error("e", 0) end, inner) end)
probe("masked", function() pcall(function() error("p", 0) end) end)
probe("handler-error", function() xpcall(function() error("e", 0) end, function() error("h", 0) end) end)
probe("library", function() pcall(table.sort, {2, 1}, function() xpcall(error, inner, "s") return false end) end)
probe("closer", function() pcall(function() local a <close> = tbc("a", function() xpcall(error, inner, "c") end) error("e", 0) end) end)
coroutine.wrap(function()
  probe("resumed", function() coroutine.wrap(function() xpcall(error, inner, "co") end)() end)
end)()
flush("handler")
