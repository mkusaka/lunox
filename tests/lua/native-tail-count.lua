local function entry(f, x) return f(x) end
local marker = {}
local named = debug.getlocal(entry, 1) ~= nil
local count, lines, returns = 0, 0, 0
local co = coroutine.create(entry)
debug.sethook(co, function(event, line)
  local info = debug.getinfo(2, 'fntS')
  if info.func == entry then
    assert(not info.istailcall and info.what == 'Lua')
    if event == 'count' then
      count = count + 1
      if count == 4 then error(marker, 0) end
    elseif event == 'line' then
      assert(line == (named and info.linedefined or nil))
      lines = lines + 1
    elseif event == 'return' then
      returns = returns + 1
    end
  elseif info.func == math.abs then
    assert(not info.istailcall and info.what == 'C')
  end
end, 'clr', 1)
local ok, result = coroutine.resume(co, math.abs, -42)
assert(ok and result == 42 and coroutine.status(co) == 'dead' and count == 3 and returns == 1)
assert(lines == 3)
co = coroutine.create(entry)
local failed, err = coroutine.resume(co, math.abs, {})
assert(not failed and err:find("bad argument #1 to '" .. (named and 'f' or 'math.abs') .. "' (number expected, got table)", 1, true), err)
local native, caller = debug.getinfo(co, 0, 'ft'), debug.getinfo(co, 1, 'ft')
assert(native.func == math.abs and caller.func == entry and not native.istailcall and not caller.istailcall)
local trace = debug.traceback(co)
assert(trace:find("[C]: in " .. (named and "local 'f'" or "function 'math.abs'"), 1, true), trace)
print('synchronous native tail: 3 count hooks, one Lua return hook')
