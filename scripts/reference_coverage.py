"""Measure the pinned Lua reference on amd64 Linux with GCC/gcov.

First run reference.sh and build release bins and the roundtrip example.
Copy the Rust CLI to target/release/lunox-plain before running linux-dynamic.sh.
Reports and suite logs go under target/reference-coverage; a rerun replaces them.
"""
import gzip
import json
import os
from pathlib import Path
import platform
from shlex import quote
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PIN = ROOT / 'target/reference/lua-5.5.1'
OUT = ROOT / 'target/reference-coverage'
SRC = OUT / 'lua/src'
LUA = SRC / 'lua'
ORACLE = PIN / 'src/lua'
SETUP = ('compat', 'generated', 'bytecode', 'properties', 'hooks', 'opcode_cases', 'edge_cases')


def suite(log, name, lua, *args):
    with (OUT / f'{log}.{name}.log').open('w') as output:
        result = subprocess.run([sys.executable, ROOT / f'scripts/{name}.py',
                                 '--lua', lua, *args], stdout=output,
                                stderr=subprocess.STDOUT, check=False)
    print(f'{log}/{name}: exit {result.returncode}', flush=True)
    return result.returncode != 0


def snapshot(name):
    dest = OUT / name
    dest.mkdir()
    with (dest / 'gcov.log').open('w') as log:
        subprocess.run(['gcov', '-bj', *sorted(SRC.glob('*.gcno'))], cwd=dest,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    coverage = {}
    for report in sorted(dest.glob('*.gcov.json.gz')):
        with gzip.open(report, 'rt') as data:
            for file in json.load(data)['files']:
                # Inline header functions can appear in multiple objects.
                if Path(file['file']).suffix == '.c':
                    assert file['file'] not in coverage, file['file']
                    coverage[file['file']] = file['lines']
    for counters in SRC.glob('*.gcda'):
        counters.unlink()
    return coverage


def hits(line):
    return [bool(line['count']), *(bool(b['count']) for b in line['branches'])]


def line_key(entry):
    return entry['line_number'], entry.get('function_name')


def summary(compared, upstream, output):
    assert compared.keys() == upstream.keys()
    print('file\tfunction\tlines\tbranches\tupstream-only lines\tupstream-only branches',
          file=output)
    for file, lines in sorted(compared.items()):
        groups = {'*': [0] * 6}
        for line, other in zip(lines, upstream[file], strict=True):
            assert line_key(line) == line_key(other)
            a, b = hits(line), hits(other)
            extra = [y and not x for x, y in zip(a, b, strict=True)]
            counts = (a[0], 1, sum(a[1:]), len(a) - 1, extra[0], sum(extra[1:]))
            group = groups.setdefault(line_key(line)[1] or '<inline>', [0] * 6)
            for i, count in enumerate(counts):
                group[i] += count
                groups['*'][i] += count
        for fn, (line, total, branch, arcs, up_line, up_branch) in groups.items():
            print(f'{file}\t{fn}\t{line}/{total}\t{branch}/{arcs}\t{up_line}\t{up_branch}',
                  file=output)


def main():
    if (platform.system(), platform.machine()) != ('Linux', 'x86_64'):
        sys.exit('run on amd64 Linux')
    os.chdir(ROOT)
    os.environ.update(LC_ALL='C', TZ='UTC')
    for var in ('GCOV_PREFIX', 'GCOV_PREFIX_STRIP', 'LUA_PATH', 'LUA_PATH_5_5',
                'LUA_CPATH', 'LUA_CPATH_5_5'):
        os.environ.pop(var, None)
    for binary in (ORACLE, ORACLE.with_name('luac'), ROOT / 'target/release/lunox',
                   ROOT / 'target/release/lunox-plain', ROOT / 'target/release/lunoxc',
                   ROOT / 'target/release/examples/roundtrip'):
        if not binary.is_file():
            sys.exit(f'missing {binary.relative_to(ROOT)}')
    if OUT.exists():
        shutil.rmtree(OUT)
    shutil.copytree(PIN, OUT / 'lua')
    subprocess.run(['make', 'clean'], cwd=SRC, check=True)
    with (OUT / 'build.log').open('w') as log:
        subprocess.run(['make', '-j2', 'generic', 'CC=gcc', 'MYCFLAGS=--coverage',
                        'MYLDFLAGS=--coverage'], cwd=SRC, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    # Count setup runs too, but keep their counters out of the comparison.
    setup = OUT / 'setup-bin/lua'
    setup.parent.mkdir()
    counters = OUT / 'setup-counters'
    setup.write_text(f'#!/bin/sh\nexport GCOV_PREFIX={quote(str(counters))}\n'
                     f'export GCOV_PREFIX_STRIP={len(SRC.parts) - 1}\n'
                     f'exec {quote(str(LUA))} "$@"\n')
    setup.chmod(0o755)
    failed = False
    for name in (*SETUP, 'entry_cases', 'cli_cases', 'api_surface'):
        args = ('--lua-setup', setup) if name in SETUP else ()
        if name == 'bytecode':
            args += ('--luac', LUA.with_name('luac'))
        if name == 'entry_cases':
            args += ('--plain', ROOT / 'target/release/lunox-plain')
        failed |= suite('compared', name, LUA, *args)
    failed |= suite('compared-binary', 'edge_cases', LUA, '--lua-setup', setup, '--binary')
    compared = snapshot('compared')
    failed |= suite('setup', 'upstream', setup, '--compile-inventory')
    assert (counters / 'lua.gcda').is_file(), 'setup counters missing'
    for profile in counters.glob('*.gcda'):
        profile.rename(SRC / profile.name)
    snapshot('setup')
    failed |= suite('upstream', 'upstream', LUA)
    upstream = snapshot('upstream')
    with (OUT / 'summary.tsv').open('w') as output:
        summary(compared, upstream, output)
    return int(failed)


if __name__ == '__main__':
    sys.exit(main())
