"""Seeded differential properties for portable Lua programs in both VMs."""
import argparse
from pathlib import Path
import random
import tempfile

from generated import compare
from compat import ROOT


def generate(rng, index):
    lo = rng.randint(-90, 90)
    step = rng.choice([-7, -3, -1, 1, 2, 9])
    hi = lo + step * rng.randint(-1, 20) + rng.choice([0, 0.5, -0.5])
    n = rng.randint(1, 20)
    x = rng.randint(1, 999999)
    y = rng.randint(-99999, -1)
    if index % 5 == 0:
        return f"""local t={{}}
for i={lo},{hi},{step} do t[#t+1]=function() return i end end
local s=0 for j=1,#t do s=s+t[j]() end
print(#t,s)"""
    if index % 5 == 1:
        return f"""local a,b={x},{y}
local q,r=a//b,a%b
assert(q*b+r==a and b<r and r<=0)
print(q,r,(a << {lo}) ~ (b >> {step}),a & b,a | b)"""
    if index % 5 == 2:
        return f"""local t={{}} local k={n}
for i=1,k do t[i]=i+{x} end
local count=0
for key in pairs(t) do count=count+1 t[key]=nil end
assert(count==k and next(t)==nil)
print(count,t[k])"""
    if index % 5 == 3:
        return f"""local function f(a,...) return select('#',...),a,... end
local function g(...) return f({x},...) end
local n,a,b,c,d=g(nil,{y},nil)
assert(n==3 and a=={x} and b==nil and c=={y} and d==nil)
print(n,a,b,c,d)"""
    raw = bytes(rng.randrange(256) for _ in range(n))
    literal = ''.join(f'\\x{byte:02x}' for byte in raw)
    return f"""local s='{literal}'
assert(string.reverse(string.reverse(s))==s)
local t=string.pack('<s2',s)
local b,pos=string.unpack('<s2',t)
assert(b==s and pos==#t+1)
print(#s,string.byte(b,1,-1))"""


def generate_hex(rng, index):
    # Include exact ties, tails on either side, and very long significands.
    # Exercise both the source lexer and tonumber without decimal formatting.
    if index % 5 == 0:
        heads = ("1.00000000000008", "1.00000000000018", "1.fffffffffffff8",
                 "1.00000000000000", "1.fffffffffffff7")
        tails = ("", "1", "000000000000000000000001", "7fff", "f")
        powers = (-2147483649, -1076, -1075, -1074, -1023, -1022, 0, 53, 63,
                  1023, 1024, 2147483648, 9999999999999999999999)
        n = index // 5
        mantissa = heads[n % len(heads)] + tails[n // len(heads) % len(tails)]
        exponent = powers[n // (len(heads) * len(tails)) % len(powers)]
    else:
        digits = ''.join(rng.choice("0123456789abcdef") for _ in range(rng.randint(1, 109)))
        pos = rng.randrange(len(digits) + 1)
        mantissa = digits[:pos] + '.' + digits[pos:]
        # Offset the point position so most cases lie near rounding boundaries.
        power = rng.choice([-1075, -1074, -1023, -1022, 0, 52, 53, 62, 63, 1023,
                            1024, rng.randint(-1100, 1100)])
        exponent = power - 4 * pos + rng.randint(-3, 5)
    literal = f"0x{mantissa}p{exponent:+d}"
    return f'io.write(string.pack(">dd", {literal}, tonumber("{literal}")))'


def generate_unpack(rng, index):
    # Use relative slots so both signed endpoints are exact Lua integers.
    count = rng.choice([1, 63, 128, 257, 1025])
    start = rng.choice(["math.mininteger", f"math.maxinteger-{count - 1}",
                        str(rng.randint(-count, 0))])
    lines = [f"local first={start}", "local t={}"]
    for level in range(index % 7 + 1):
        if level:
            lines.append("t=setmetatable({}, {__index=t})")
        # Later layers shadow lower layers. Nil reveals an older binding.
        for offset in [0, count - 1, rng.randrange(count), rng.randrange(count)]:
            value = rng.choice(["nil", "false", "'s'", str(rng.randint(-99, 99))])
            lines.append(f"t[first+{offset}]={value}")
    lines.extend([
        f"local r=table.pack(table.unpack(t,first,first+{count - 1}))",
        f"assert(r.n=={count})",
        "for j=1,r.n do local v=r[j] if v~=nil then print(j,v) end end",
        "print('end',r.n)",
    ])
    return '\n'.join(lines)


def check_family(cwd, tools, family, cases, size):
    errors = 0
    for offset in range(0, len(cases), size):
        batch = cases[offset:offset + size]
        source = '\n'.join('do\n' + case + '\nend' for case in batch).encode()
        try:
            compare(cwd, tools, source)
        except ValueError as error:
            errors += 1
            for i, case in enumerate(batch):
                try:
                    compare(cwd, tools, case.encode())
                except ValueError as detail:
                    print(f'{family} seed={tools.seed} index={offset+i}: {detail}\n{case}')
                    break
            else:
                print(f'{family} seed={tools.seed} offset={offset}: batch mismatch: {error}')
    return errors


def capture_subset(mask):
    # Every subset of six outer cells, through a forwarding closure.
    # A parameter shadows an unrelated outer cell of the same name.
    names = [f"x{i}" for i in range(6)]
    chosen = [n for i, n in enumerate(names) if mask & (1 << i)]
    init = ", ".join(f"{{{i}}}" for i in range(6))
    weak = " ".join(f"w[{i}]={n}" for i, n in enumerate(names))
    expression = " + ".join(["shadow"] + [n + "[1]" for n in chosen])
    return f"""local w=setmetatable({{}}, {{__mode='v'}})
local function make()
  local {','.join(names)}={init}
  local shadow={{}}
  w[6]=shadow
  {weak}
  return function()
    return function(shadow) return {expression} end
  end
end
local forward=make()
collectgarbage("collect")
local live=0
for i=0,6 do if w[i] then live=live | (1<<i) end end
assert(live=={mask})
local call=forward()
print(live,call(7))
forward=nil
call=nil
collectgarbage("collect")
assert(next(w)==nil)"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=551)
    parser.add_argument('--count', type=int, default=500)
    parser.add_argument('--hex-count', type=int, default=2500)
    parser.add_argument('--bin-dir', type=Path, default=ROOT / 'target/release')
    parser.add_argument('--lunoxc', type=Path, help='compiler used to prepare Lunox chunks')
    parser.add_argument('--lua', type=Path, default=ROOT / 'target/reference/lua-5.5.1/src/lua')
    parser.add_argument('--lua-setup', type=Path, help='Lua for chunk preparation')
    tools = parser.parse_args()
    if tools.count < 1 or tools.hex_count < 1:
        parser.error('counts must be positive')
    tools.lua = tools.lua.resolve()
    tools.lua_setup = (tools.lua_setup or tools.lua).resolve()
    tools.lunox = tools.bin_dir.resolve() / 'lunox'
    tools.lunoxc = (tools.lunoxc or tools.bin_dir / 'lunoxc').resolve()
    rng = random.Random(tools.seed)
    cases = [generate(rng, i) for i in range(tools.count)]
    # Independent streams preserve both families when either count changes.
    hex_rng = random.Random(tools.seed)
    hex_cases = [generate_hex(hex_rng, i) for i in range(tools.hex_count)]
    unpack_rng = random.Random(tools.seed)
    unpack_cases = [generate_unpack(unpack_rng, i) for i in range(140)]
    failed = False
    with tempfile.TemporaryDirectory() as cwd:
        for family, inputs, size in [('captures', [capture_subset(i) for i in range(64)], 8),
                                     ('general', cases, 25), ('hex', hex_cases, 100),
                                     ('unpack', unpack_cases, 10)]:
            errors = check_family(cwd, tools, family, inputs, size)
            failed |= bool(errors)
            if not errors:
                print(f'Passed {len(inputs)} {family} cases, seed={tools.seed}')
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
