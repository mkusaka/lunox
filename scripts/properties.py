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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=551)
    parser.add_argument('--count', type=int, default=500)
    parser.add_argument('--bin-dir', type=Path, default=ROOT / 'target/release')
    tools = parser.parse_args()
    if tools.count < 1:
        parser.error('count must be positive')
    tools.lua = ROOT / 'target/reference/lua-5.5.1/src/lua'
    tools.lunox = tools.bin_dir.resolve() / 'lunox'
    tools.lunoxc = tools.bin_dir.resolve() / 'lunoxc'
    rng = random.Random(tools.seed)
    cases = [generate(rng, i) for i in range(tools.count)]
    with tempfile.TemporaryDirectory() as cwd:
        for offset in range(0, len(cases), 25):
            batch = cases[offset:offset+25]
            source = '\n'.join('do\n' + case + '\nend' for case in batch).encode()
            try:
                compare(cwd, tools, source)
            except ValueError as error:
                for i, case in enumerate(batch):
                    try:
                        compare(cwd, tools, case.encode())
                    except ValueError as detail:
                        raise SystemExit(f'seed={tools.seed} index={offset+i}: {detail}\n{case}') from None
                raise SystemExit(f'seed={tools.seed} offset={offset}: batch mismatch: {error}') from None
    print(f'Passed {tools.count} generated cases, seed={tools.seed}')


if __name__ == '__main__':
    main()
