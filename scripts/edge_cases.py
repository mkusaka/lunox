"""Batch deterministic Lua edge cases against the pinned reference."""
import argparse
import json
from pathlib import Path
import random
import subprocess
import tempfile

from compat import ROOT
from generated import invoke


def quote(text):
    # JSON escapes for printable ASCII are also valid Lua escapes.
    if all(c in '\n\r\t' or ' ' <= c <= '~' for c in text):
        return json.dumps(text)
    return '"' + ''.join(f'\\{b:03}' for b in text.encode()) + '"'


def format_case(r, i):
    conv = r.choice('diouxXeEfgGaAcsq')
    flags = r.choice(['', '-', '+', ' ', '0', '#', '#0', '++', '--', '+ 0'])
    width = r.choice(['', '1', '9', '20', '99', '100'])
    prec = r.choice(['', '.', '.0', '.1', '.7', '.15', '.99'])
    value = r.choice(['0', '-0.0', '1.5', '-1', 'math.mininteger', 'math.maxinteger',
                      'math.huge', '-math.huge', '0x1.fffffffffffffp-1023', '0x1p-1074',
                      '99.9', '255', '256', '"a\\0b"', 'true', 'nil', '"éx"'])
    if i % 5 == 0:
        flags = width = prec = ''
    fmt = '%' + flags + width + prec + conv
    if i % 7 == 0:
        fmt = r.choice(['%z','%','%\0','%z%q','%%%', '%#p', '%09s', '%.2s', '%q\0%s', '%\n'])
    return f'print(pcall(string.format,{quote(fmt)},{value}))'


def pack_case(r, i):
    endian = r.choice('<>=')
    alignment = r.choice(['', '!1', '!2', '!3', '!4', '!8', '!16', '!17'])
    option = r.choice(['i1', 'i2', 'i3', 'i4', 'i8', 'i9', 'i16', 'I1', 'I8', 'I16',
                       's1', 's3', 's16', 'z', 'c0', 'c3', 'f', 'd', 'n', 'i0', 'i17', 'Xz', 'Xc1'])
    value = r.choice(['math.mininteger', 'math.maxinteger', '-129', '-1', '0', '127', '128',
                      '255', '256', '1.25', '"abc"', '"a\\0b"', '""', '"é"'])
    fmt = endian + alignment + r.choice(['', 'x', 'b', 'bX' + option]) + option
    if i % 9 == 0:
        fmt = r.choice(['!','!0','!03i','X','X x','X\0i','Xc0','X<s2','z\0i','c','c256',
                        ' i08 x ', '!8i3', '!1i3', 'I16', 's16'])
    pos = r.choice([-40, -3, -1, 0, 1, 2, 4, 17, 40])
    return f'''local fmt={quote(fmt)}
local ok,s=pcall(string.pack,fmt,{value},{value})
print(ok,s)
print(pcall(string.packsize,fmt))
print(pcall(string.unpack,fmt,{quote('a' * (i % 24))},{pos}))
if ok then print(pcall(string.unpack,fmt,s)) end'''


def pattern_case(r, i):
    # NUL participates in frontier sentinels as well as subject bytes.
    s = r.choice(['', 'a', 'abc def', ' abc!', 'a\0a', '\0', 'x(a(b)c)d', '^abcd', 'aé1 22'])
    p = r.choice(['()', '()()', '%f[%a]()(%a+)', '%f[%z]()', '%f[^%z]()', '%f[%d](%d*)()',
                  '%b()()', '%f[%a]a%f[%A]', '(%w*)()', '(%a)%1', '%f', '%f[a', '['])
    p = r.choice(['', '^']) + p + r.choice(['', '$'])
    init = r.choice([-2**63, -14, -3, -1, 0, 1, 2, 3, 10, 2**63-1])
    repl = r.choice(['"%0"', '"%1:%2"', '"%%"', '"%"', '{}', 'function(...) return select("#",...) end'])
    return f'''local s,p={quote(s)},{quote(p)}
print(pcall(string.gsub,s,p,{repl},{r.randrange(-1,5)}))
print(pcall(function() for a,b,c in string.gmatch(s,p,{init}) do print(a,b,c) end end))'''


def table_case(r, i):
    lo, hi, dst = (r.choice(['math.mininteger', 'math.maxinteger', '-2', '0', '1', '2', '3', '4'])
                   for _ in range(3))
    if i % 3 == 0:
        equal = r.choice(['true','false','error(23,0)'])
        destination = r.choice(['nil', 't', 'setmetatable({},getmetatable(t))'])
        if i % 4 == 0:
            lo, hi = 'math.mininteger', r.choice(['-1','0','math.maxinteger'])
        elif i % 4 == 1:
            lo = r.choice(['-3', '0', 'math.mininteger+5', 'math.maxinteger-5'])
            hi = f'{lo}+({r.randrange(-4,5)})'
        else:
            lo = str(r.randrange(-2,4))
            hi = f'{lo}+({r.randrange(-4,5)})'
        return f'''local t=setmetatable({{}},{{__index=function(_,k) print('get',k) return k end,
            __newindex=function(_,k,v) print('set',k,v) end,
            __eq=function() print('eq') return {equal} end}})
local ok,e=pcall(table.move,t,{lo},{hi},{dst},{destination})
print(ok,ok and type(e) or e)'''
    if i % 3 == 1:
        values = ','.join(str(r.randrange(10)) for _ in range(r.randrange(2, 16)))
        direction = r.choice(['a<b', 'a>b'])
        throw = r.choice(['', 'error(23,0);'])
        # For inconsistent orders neither sorted contents nor the number of
        # comparisons are specified. Exercise recovery without comparing them.
        return f'''local t={{{values}}}
local ok,e=pcall(table.sort,t,function(a,b) {throw} return {direction} end)
if ok then print(table.concat(t,',')) else print(e) end
pcall(table.sort,t,function(a,b) return a==b end)
table.sort(t)
print(table.concat(t,','))'''
    return f'''local t=setmetatable({{[math.mininteger]='min',[math.maxinteger]='max',[0]='zero',4,5}},
                         {{__len=function() print('len') return 2 end}})
local a,b={lo},{hi}
local sep={r.choice(['nil', 'false', "','", '8', '{}'])}
print(pcall(table.concat,t,sep,a,b))
print(pcall(table.unpack,t,a,b))'''


def utf8_case(r, i):
    # Include overlongs, surrogates, extended five/six-byte encodings,
    # bare continuation bytes and truncated sequences.
    raw = r.choice(['', 'a', '\\195\\169', '\\192\\128', '\\237\\160\\128',
                    '\\244\\144\\128\\128', '\\248\\136\\128\\128\\128',
                    '\\253\\191\\191\\191\\191\\191', '\\255', '\\128', '\\226\\130'])
    s = '"' + r.choice(['', 'a', '\\128']) + raw + r.choice(['', 'a', '\\128']) + '"'
    a,b = (r.choice([-2**63,-10,-3,-1,0,1,2,4,16,2**63-1]) for _ in range(2))
    lax = r.choice(['true','false','0','nil'])
    return f'''local s={s}
print(pcall(utf8.len,s,{a},{b},{lax}))
print(pcall(utf8.codepoint,s,{a},{b},{lax}))
print(pcall(utf8.offset,s,{i % 9 - 4},{a}))
print(pcall(function() for p,c in utf8.codes(s,{lax}) do print(p,c) end end))'''


def calendar_case(r, i):
    year = r.choice([-10000, 0, 1, 1582, 1900, 1969, 1970, 2000, 2100, 2411,
                     -2147481748, 2147485547, 2147485548])
    month, day = r.randrange(-24,37), r.randrange(-62,94)
    hour, minute, second = r.randrange(-48,73), r.randrange(-120,120), r.randrange(-120,120)
    fmt = r.choice(['!%Y-%m-%d %H:%M:%S %j %w %u', '!%G/%g/%V/%U/%W', '!%c %s',
                    '!%z %Z %% %C %y', '!%F %T %D %r %x %X', '!%E %O', '!%Y\0%m', '!%Q'])
    return f'''local t={{year={year},month={month},day={day},hour={hour},min={minute},sec={second},
                       isdst={r.choice(['nil','false','true'])}}}
local ok,s=pcall(os.time,t)
print(ok,s)
-- On mktime failure, the reference can copy uninitialized tm fields.
if ok then print(t.year,t.month,t.day,t.hour,t.min,t.sec,t.wday,t.yday,t.isdst) end
if ok then
  print(pcall(os.date,{quote(fmt)},s))
  local d=os.date('!*t',s)
  print(d.year,d.month,d.day,d.hour,d.min,d.sec,d.wday,d.yday,d.isdst)
end'''


def io_case(r, i):
    data = r.choice(['', 'a\nb\n', 'a\r\nb\r', '\0a\n\0b', '  -0x1.8p+2\n5', '1e+x', '0xZ',
                     '.e1', '2.5.6\r7\n', '  +.5\n-2e3!','\t +12 abc',
                     '1' + '0'*r.choice([198,199,200,201]) + 'x'])
    if i % 5 == 0:
        return f'''local f=assert(io.open('edge-io.tmp','w+b'))
assert(f:setvbuf('{r.choice(['no','full','line'])}'))
local function contents()
  local g=assert(io.open('edge-io.tmp','rb'))
  local s=g:read('a')
  assert(g:close())
  return s
end
assert(f:write({quote(data)}))
print(contents())
assert(f:flush())
print(contents())
assert(f:seek('end',2))
assert(f:write('!'))
assert(f:close())
print(contents())
assert(os.remove('edge-io.tmp'))'''
    fmt = r.choice(['"n"', '"*n"', '"l"', '"L"', '"a"', '0', '1', '12', '"l", "n", "L"', '"nextra"', '"x"'])
    mode = r.choice(['set', 'cur', 'end'])
    offset = r.choice([-15,-3,-1,0,1,3,12])
    return f'''local f=assert(io.open('edge-io.tmp','w+b'))
print(f:setvbuf('{r.choice(['no','full','line'])}',{r.choice([0,1,8,1024])}))
assert(f:write({quote(data)}))
assert(f:seek('set',0))
print(pcall(f.read,f,{fmt}))
print(f:seek())
local at=f:seek('{mode}',{offset})
print(at)
if at then print(f:read(0),f:read('a')) end
assert(f:close())
assert(os.remove('edge-io.tmp'))'''


NUMBERS = ['math.mininteger', 'math.mininteger+1', 'math.maxinteger-1', 'math.maxinteger',
           '-0x1p63', '0x1p63', '0x1.fffffffffffffp62', '-0x1.0000000000001p63',
           '-0x1.fffffffffffffp62', '-2', '-1', '-1.5', '-0.0', '0', '0.5', '1', '1.5',
           '2', '0x1p-1074', 'math.huge', '-math.huge', '0/0', '"2"', '"0x8000000000000000"']


def for_case(r, i):
    start, limit = r.choices(NUMBERS, k=2)
    step = r.choice(NUMBERS if i % 3 == 0 else ['-2','-1','-0.5','-0.0','0','0.5','1','2'])
    return f'''local a,b,c={start},{limit},{step}
print(pcall(function()
  local count=0
  for k=a,b,c do
    print(math.type(k), k==k and k or 'nan')
    count=count+1
    if count==4 then break end
  end
end))'''


def arithmetic_case(r, i):
    a,b = r.choices(NUMBERS, k=2)
    return f'''local a,b={a},{b}
local function out(ok,n)
  if ok and n ~= n then n='nan' end
  print(ok,n,math.type(n))
end
out(pcall(function() return a//b end))
out(pcall(function() return a%b end))
print(math.tointeger(a),math.tointeger(b))
out(pcall(function() return a|b end))'''


def errors_case(r, i):
    val = r.choice(['nil','false','1','{}','function() end'])
    target = r.choice(['bad', 'obj.field', 'obj["field"]', 'obj[k]'])
    expr = r.choice(['{x}+1','{x}&1','-{x}','#{x}','{x}()','{x}.z','{x} < 0','0 < {x}','{x}..{}'])
    expr = expr.replace('{x}', target)
    method = r.choice(['__index','__newindex','__call','__add','__close','__len'])
    use = dict(__index='return v.x', __newindex='v.x=1', __call='return v()', __add='return v+1',
               __close='local x <close> = v', __len='return #v')[method]
    # Load independently: its source and line numbers do not depend on the batch.
    prefix = r.choice(['', 'local ignored = 0\n', '-- locate the failing statement\n\n'])
    inner = prefix + f'''local bad={val}
local obj,k={{field=bad}},'field'
local v=setmetatable({{}},{{{method}=function()
  {r.choice(['return', 'local ignored='])} {expr}
end}})
local function tail() {use} end
return tail()'''
    launch = r.choice(['pcall(f)','coroutine.resume(coroutine.create(f))','pcall(coroutine.wrap(f))'])
    if i % 5 == 0:
        # Names in stripped diagnostics must disappear, not come from the calling chunk.
        reload = 'f=assert(load(string.dump(f,true)))'
    else:
        reload = ''
    return f'''local f=assert(load({quote(inner)},'@edge-error.lua'))
{reload}
print({launch})'''


def scope_case(r, i):
    attr = r.choice(['const','close'])
    start = 'i' if attr == 'const' else 'setmetatable({},mt)'
    via = r.choice(['goto again', 'goto done', 'if i%2==0 then goto again end', 'goto inner'])
    inner = f'''local mt={{__close=function(_,e) print('close', e) end}}
local f,i={{}},0
::again:: i=i+1
if i<=3 then
  do
    local x <{attr}> = {start}
    ::inner::
    f[i]=function() return x end
    {via if via != 'goto inner' else 'if i==0 then goto inner end'}
  end
end
::done::
for k=1,#f do print(type(f[k]()), {('f[k]()' if attr == 'const' else 'f[k]() == f[k]()')}) end'''
    inner = inner.replace('i<=3', f'i<={r.randrange(1,9)}')
    if i % 4 == 0:
        inner = r.choice(['goto a; local x <close> = nil; ::a:: print(x)',
                          'goto a; local x <const> = 4; ::a:: print(x)',
                          'local x <const> = 4; return function() x=7 end',
                          'do goto out; local a <const> = 1; end; ::out:: return 2'])
    return f'''local f,e=load({quote(inner)},'@edge-scope.lua')
if f then print(pcall(f)) else print(e) end'''


def global_case(r, i):
    declaration = r.choice(['global x', 'global <const> x=8', 'global x <const> = 8',
                            'global *', 'global x,y=1,2', 'global <const> *', 'local x=7'])
    body = r.choice(['return x', 'x=3; return x', 'return function() return x end',
                     'global x; x=4; return x', 'local x=5; return x', 'return y',
                     'do global x; x=6 end; return x', 'return global'])
    inner = r.choice(['{a}; {b}', 'do {a}; end; {b}', '{a}; do {b} end',
                      '{a}; local function f() {b} end; return f()']).format(a=declaration,b=body)
    return f'''local env={{x=11,y=12,global=13}}
local f,e=load({quote(inner)},'@edge-global.lua','t',env)
if f then
  local ok,v=pcall(f)
  if ok and type(v)=='function' then ok,v=pcall(v) end
  print(ok,v,env.x,env.y)
else print(e) end'''


def gc_case(r, i):
    op = r.choice(['stop','restart','isrunning','collect','step','incremental','generational',
                   'param','setpause','setstepmul','invalid'])
    arg = r.choice(['nil','0','1','-1','255','256','"pause"','"stepmul"','"stepsize"',
                    '"majormul"','"minormul"','"bad"'])
    mode = r.choice(['k','v','kv','','k+','v+','K','k\0v'])
    return f'''local gc=collectgarbage
local ok,v=pcall(gc,'{op}',{arg},{r.choice([-1,0,1,23,255,256])})
-- Step completion depends on collector phase and accounting.
if '{op}'=='step' and ok then print(ok,type(v)) else print(ok,v) end
print(gc('isrunning'))
local root={{}}
local w=setmetatable({{}},{{__mode={quote(mode)}}})
do local a,b={{}},{{}}; w[a]={{a}}; w[root]=b; w[1]=b; w.b=b end
gc('collect'); gc('collect')
local n=0 for k in pairs(w) do if type(k)=='table' and k~=root then n=n+1 end end
print(n,w[root]~=nil,w[1]~=nil,w.b~=nil)
gc('restart'); gc('incremental')'''


def load_case(r, i):
    mode = r.choice(['nil','"t"','"b"','"bt"','"tb"','""','"xxbxx"','"t\\0b"','"b\\0t"','1','false'])
    src = r.choice(['"return x"', '"return 5"', '42', 'string.dump(function() return x end)',
                    'string.dump(function() return x end,true)', '"return"', '"\\027not-a-chunk"'])
    env = r.choice(['{}','{x=42}','nil','false','1','setmetatable({},{__index={x=19}})'])
    arg = r.choice(['s', 'function() local p=s; s=nil; return p end',
                    f'function() local p=s:sub(1,{i % 11 + 1}); s=s:sub(#p+1); return p end'])
    if src == '42' and 's:sub' in arg:
        arg = 's'
    return f'''local s={src}
local function trial(...)
  local ok,f,e=pcall(load,{arg},'@edge-load.lua',{mode},...)
  if not ok or not f then print(ok,f,e) else print(pcall(f)) end
end
trial({env})'''


def debug_case(r, i, binary=False):
    flags = r.choice(['','S','l','u','n','r','t','f','L','SlnurtfL','>S','?','n\0S'])
    target = r.choice(['f','print','0','1','2','3','99'])
    thread = r.choice(['', 'co,']) if target not in ('f','print') else ''
    return f'''local source=[=[local function f(param,...)
  local local_value=9
  coroutine.yield('pause')
  return param,local_value,...
end
return f]=]
local f=assert(load(source,'@edge-debug.lua'))()
local co=coroutine.create(f)
assert(coroutine.resume(co,42,23,nil))
local ok,d=pcall(debug.getinfo,{thread}{target},{quote(flags)})
if type(d)=='table' then
  print(ok,d.source,d.short_src,d.what,d.currentline,d.linedefined,d.lastlinedefined,
    d.nups,d.nparams,d.isvararg,d.name,d.namewhat,d.istailcall,d.extraargs,d.ftransfer,d.ntransfer,
    type(d.func))
  -- Source compilers can associate different instructions with a line.
  if d.activelines and {str(binary or target in ('f','print') or bool(thread)).lower()} then
    local l={{}} for k in pairs(d.activelines) do l[#l+1]=k end
    table.sort(l) print(table.concat(l,','))
  end
else print(ok,d) end
print(debug.getlocal(co,1,{r.choice([-3,-2,-1,0,1,2])}))'''


def hook_case(r, i):
    mask = r.choice(['c','r','cr','l','crl',''])
    period = r.randrange(0,12)
    worker = r.choice(['local x=param+1; return x', 'return finish(param)',
                       'local x=coroutine.yield(param); return finish(x)',
                       'local x=param; for j=1,4 do x=x+j end; return x',
                       'local x=param+1; return', 'local x=param+1; return param,x,nil',
                       'local x <close> = guard; return param+1'])
    params = r.choice(['param','param, ...','param, ...tail'])
    return f'''local function finish(x) return x+3 end
local guard=setmetatable({{}},{{__close=function() debug.getlocal(2,1) end}})
local function work({params})
  {worker}
end
local co=coroutine.create(work)
local log={{}}
local function hook(event,line)
  local d=debug.getinfo(2,'nSflrt')
  if d.func~=work and d.func~=finish then return end
  local name,v=debug.getlocal(2,1)
  log[#log+1]=table.concat({{event,line or '-',d.currentline,d.ftransfer,d.ntransfer,
    tostring(d.istailcall),name or '-',type(v)}}, ':')
end
debug.sethook(co,hook,'{mask}',{period})
local h,m,c=debug.gethook(co)
print(h==hook,m,c)
print(coroutine.resume(co,3,8,nil))
if coroutine.status(co)=='suspended' then print(coroutine.resume(co,11)) end
print(table.concat(log,','))'''


def dump_case(r, i):
    captures = r.choice(['a+b','a','b','_ENV.x','a+_ENV.x','...','(function() return a end)()'])
    strip = r.choice(['true','false','nil','0'])
    src = f'local a,b=3,4; return function(...) return {captures} end'
    return f'''local f=assert(load({quote(src)},'@edge-dump.lua'))()
local raw=string.dump(f,{strip})
local g=assert(load(raw,'@reload.lua','b',{{x=29}}))
local d=debug.getinfo(g,'Su')
print(raw==string.dump(g,{strip}),d.source,d.what,d.linedefined,d.lastlinedefined,d.nups,d.nparams,d.isvararg)
for j=1,d.nups do
  local name=debug.getupvalue(g,j)
  print(name)
  if name=='a' or name=='b' then debug.setupvalue(g,j,11) end
end
local ok,v,w=pcall(g,7,nil)
if type(v)=='table' then v=v.x end
print(ok,v,w)'''


FAMILIES = {f.__name__.removesuffix('_case'): f for f in (
    errors_case, format_case, pack_case, pattern_case, table_case, utf8_case, calendar_case,
    io_case, for_case, arithmetic_case, scope_case, global_case, gc_case, load_case, debug_case,
    hook_case, dump_case,
)}


def batch_source(cases):
    return '\n'.join(f'print("\\1edge:{i}\\2");\n(function()\n{case}\nend)();'
                     for i, case in enumerate(cases)).encode()


def compare(cwd, reference, candidate, cases, args, binary, *, lua_setup=None):
    data = batch_source(cases)
    if binary:
        dump = 'io.write(string.dump(assert(load(io.read("a"),"=stdin"))))'
        chunk = invoke(cwd, lua_setup or reference, data, '-E', '-e', dump)
        if chunk.returncode or chunk.stderr or not chunk.stdout.startswith(b'\x1bLua\x55'):
            raise ValueError(f'reference compile failed: {chunk.stderr!r}')
        data = chunk.stdout
    a = invoke(cwd, reference, data, timeout=20)
    b = invoke(cwd, candidate, data, *args, timeout=20)
    if a.returncode or a.stderr or b.returncode or b.stderr:
        return None, (a, b)
    marker = b'\x01edge:'
    expected = a.stdout.split(marker)
    actual = b.stdout.split(marker)
    for output in (expected, actual):
        if output[0] or len(output) != len(cases) + 1 or any(
                not part.startswith(f'{i}\x02\n'.encode()) for i, part in enumerate(output[1:])):
            return None, (a, b)
    rows = [(i, x, y) for i, (x, y) in enumerate(zip(expected[1:], actual[1:])) if x != y]
    return rows, (a, b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=551)
    parser.add_argument('--count', type=int, default=512, help='cases per family')
    parser.add_argument('--batch', type=int, default=32)
    parser.add_argument('--binary', action='store_true', help='run identical reference instructions in both VMs')
    parser.add_argument('--examples', type=int, default=3, help='mismatches to print per family')
    parser.add_argument('--lua', type=Path, default=ROOT / 'target/reference/lua-5.5.1/src/lua')
    parser.add_argument('--lunox', type=Path, default=ROOT / 'target/release/lunox')
    parser.add_argument('--lua-setup', type=Path, help='Lua for identity and chunk preparation')
    parser.add_argument('family', nargs='*', metavar='FAMILY', help=', '.join(FAMILIES))
    opts = parser.parse_args()
    if opts.count < 1 or opts.batch < 1 or any(f not in FAMILIES for f in opts.family):
        parser.error('invalid count, batch size or family')
    lua, lunox = opts.lua.resolve(strict=True), opts.lunox.resolve(strict=True)
    lua_setup = (opts.lua_setup or lua).resolve(strict=True)
    if lua.samefile(lunox):
        parser.error('expected distinct interpreters')
    failures = 0
    with tempfile.TemporaryDirectory() as cwd:
        if invoke(cwd, lua_setup, b'print(_VERSION)').stdout != b'Lua 5.5\n':
            parser.error('reference does not report Lua 5.5')
        for family in opts.family or FAMILIES:
            binary = opts.binary or family == 'hook'
            rng = random.Random(opts.seed)
            kwargs = {'binary': binary} if family == 'debug' else {}
            cases = [FAMILIES[family](rng, i, **kwargs) for i in range(opts.count)]
            args = ('--allow-files', '--allow-writes') if family == 'io' else ()
            bad = 0
            for offset in range(0, len(cases), opts.batch):
                batch = cases[offset:offset + opts.batch]
                try:
                    rows, _ = compare(cwd, lua, lunox, batch, args, binary, lua_setup=lua_setup)
                except subprocess.TimeoutExpired:
                    rows = None
                if rows is None:
                    rows = []
                    for j, case in enumerate(batch):
                        try:
                            single, (a, b) = compare(cwd, lua, lunox, [case], args, binary,
                                                     lua_setup=lua_setup)
                        except subprocess.TimeoutExpired as exc:
                            raise SystemExit(f'{family} seed={opts.seed} index={offset+j}: '
                                             f'{Path(exc.cmd[0]).name} timed out\n{case}') from None
                        if single is None:
                            rows.append((j, (a.returncode, a.stdout, a.stderr), (b.returncode, b.stdout, b.stderr)))
                        elif single:
                            _, x, y = single[0]
                            rows.append((j, x, y))
                    if not rows:
                        raise SystemExit(f'{family} seed={opts.seed} offset={offset}: batch-only failure')
                for j, expected, actual in rows:
                    if bad < opts.examples:
                        print(f'FAIL {family} seed={opts.seed} index={offset+j}\n{batch[j]}\n'
                              f'  Lua:   {expected!r}\n  Lunox: {actual!r}', flush=True)
                    bad += 1
            print(f'{family}: {len(cases)-bad}/{len(cases)} matched (seed {opts.seed})', flush=True)
            failures += bad
    return int(bool(failures))


if __name__ == '__main__':
    raise SystemExit(main())
