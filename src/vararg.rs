//! Integration tests for hidden and materialized named varargs.

#[test]
fn direct_reads_do_not_allocate_a_table() -> Result<(), String> {
    use crate::{Lua, Value, chunk, codegen, compiler};
    let src =
        b"local function f(x,...v) return v[1.0],v.n,v[x],v[0],v[false],... end return f(2,6,7)";
    let proto = codegen::generate(&compiler::compile(src)?)?;
    let data = chunk::dump(&proto, false)?;
    let mut vm = Lua::new();
    vm.set_allocation_budget(Some(0), None);
    let expected = [
        Value::Int(6),
        Value::Int(2),
        Value::Int(7),
        Value::Nil,
        Value::Nil,
        Value::Int(6),
        Value::Int(7),
    ];
    assert_eq!(vm.run(src)?, expected);
    assert_eq!(vm.run_bytecode(&data)?, expected);
    assert!(
        vm.run(b"local function f(...v) return v end return f(1)")
            .is_err()
    );
    Ok(())
}

#[test]
fn indexed_reads_follow_the_declaring_binding() -> Result<(), String> {
    let src = include_bytes!("../tests/lua/hidden-varargs.lua");
    crate::Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=hidden-varargs")?;
    for strip in [false, true] {
        crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
    }
    Ok(())
}

#[test]
fn limits_count_lexicals_and_argument_temporaries() -> Result<(), String> {
    // The fixture checks each generated function as source and both
    // with and without bytecode debug information.
    crate::Lua::new().run(include_bytes!("../tests/lua/vararg-limit.lua"))?;
    Ok(())
}
