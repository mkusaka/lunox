//! Cross-check the tree interpreter and register VM through serialization.
use lunox::{Lua, chunk, codegen, compiler};

#[test]
fn compare_execution_paths() -> Result<(), String> {
    for source in [
        "return 17, nil, 'a', true",
        "return math.type(65536.0),math.type(65536),65537,1/(-0.0),0.25",
        "local a=2 return a-5,3<<a,a<<4,a>>3,1.5*a",
        "local function f(...t) return t[1],t.n end return f(3,nil,9)",
        "local function f(...t) t[1]=2 return ... end return f(3,nil,9)",
        "local n=0 for i=1,4 do n=n+i end return n",
        "local a=8 local b=3 return a//b,a%b,a+b,a*b",
        "local x=4 while x>0 do x=x-1 end return x",
        "print('ok') return false or 42",
    ] {
        let block = compiler::compile(source.as_bytes())?;
        let proto = codegen::generate(&block)?;
        lunox::validate::validate(&proto)?;
        let mut tree = Lua::new();
        let expected = tree.run(source.as_bytes())?;
        let expected_output = tree.take_output();
        for strip in [false, true] {
            let mut vm = Lua::new();
            vm.set_budget(Some(10_000));
            let binary = chunk::dump(&proto, strip)?;
            assert_eq!(vm.run_bytecode(&binary)?, expected, "{source}");
            assert_eq!(vm.take_output(), expected_output, "{source}");
        }
    }
    Ok(())
}
