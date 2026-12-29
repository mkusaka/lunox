//! Repeat a deterministic mixed workload without replacing the interpreter.
//! Measure full collection calls including entry, parsing and return overhead.
use lunox::{Lua, Value};
use std::time::Instant;

const WORK: &[u8] = br#"
    local roots={}
    for i=1,24 do
        local node={i=i}
        node.self=node
        node.read=function() return node.i end
        roots[i]=node
    end
    local co=coroutine.wrap(function()
        coroutine.yield(roots[9].read())
        return roots[24].read()
    end)
    assert(co()==9)
    collectgarbage("step", 1)
    assert(co()==24)
    local ok,err=pcall(function() error(42) end)
    assert(not ok and err==42)
    runs=(runs or 0)+1
    return runs
"#;

fn main() -> Result<(), String> {
    let n: usize = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "10000".into())
        .parse()
        .map_err(|_| "expected iteration count")?;
    if n == 0 {
        return Err("expected a positive count".into());
    }
    let mut vm = Lua::new();
    vm.set_output_limit(Some(4096));
    let mut samples = Vec::with_capacity(n);
    let start = Instant::now();
    let proto = lunox::codegen::compile_chunk(WORK, b"@soak.lua")?;
    let chunk = lunox::chunk::dump(&proto, true)?;
    for i in 1..=n {
        vm.set_budget(Some(100_000));
        let result = if i % 2 == 0 {
            vm.run_bytecode(&chunk)?
        } else {
            vm.run(WORK)?
        };
        assert_eq!(result, [Value::Int(i as i64)]);
        if i % 100 == 0 {
            vm.set_budget(Some(100));
            assert!(vm.run(b"while true do end").is_err());
            vm.set_budget(Some(100_000));
        }
        let before = Instant::now();
        vm.run(b"collectgarbage('collect')")?;
        samples.push(before.elapsed().as_nanos());
    }
    assert!(vm.close().is_empty());
    samples.sort_unstable();
    println!(
        "cycles={n} elapsed_ms={} collect_p50_ns={} collect_p99_ns={} collect_max_ns={}",
        start.elapsed().as_millis(),
        samples[n / 2],
        samples[(n - 1) * 99 / 100],
        samples[n - 1]
    );
    Ok(())
}
