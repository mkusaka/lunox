//! Exercise the assumptions of verification/register.rs and bindings.rs
//! against real frames. Encode the traces directly to control the precise
//! overlap of the arguments, results and old temporary registers.
use Value::{Bool, Int, Nil};
use lunox::{
    Lua, Value,
    chunk::{self, Constant, Proto, Upvalue},
    opcode::Instruction,
    validate,
};

fn abc(name: &str, a: u8, b: u8, c: u8, k: bool) -> u32 {
    Instruction::abc(name, a, b, c, k).unwrap().0
}

fn run(p: &Proto, mut check: impl FnMut(&[Value])) -> Result<(), String> {
    validate::validate(p)?;
    for strip in [false, true] {
        let chunk = chunk::dump(p, strip)?;
        let mut vm = Lua::new();
        vm.set_budget(Some(1_000));
        check(&vm.run_bytecode(&chunk)?);
    }
    Ok(())
}

fn caller(ret: u32, results: u8, params: u8) -> Proto {
    let child = Proto {
        num_params: params,
        max_stack: 5,
        code: vec![
            abc("MOVE", 2, 1, 0, false),
            abc("MOVE", 3, 0, 0, false),
            abc("LOADTRUE", 4, 0, 0, false),
            ret,
        ],
        ..Proto::default()
    };
    let mut code = (0..7)
        .map(|i| abc("LOADTRUE", i, 0, 0, false))
        .collect::<Vec<_>>();
    code.extend([
        abc("CLOSURE", 1, 0, 0, false),
        abc("LOADK", 2, 0, 0, false),
        abc("LOADK", 3, 0, 0, true),
        abc("CALL", 1, 3, results + 1, false),
        abc("RETURN", 0, 8, 0, false),
    ]);
    Proto {
        max_stack: 7,
        constants: vec![Constant::Int(11), Constant::Int(22)],
        protos: vec![child],
        code,
        ..Proto::default()
    }
}

#[test]
fn fixed_trace_places_results_and_clears_only_dead_registers() -> Result<(), String> {
    let wide = [Int(11), Int(22), Int(22), Int(11), Bool(true)];
    for (ret, returned) in [
        (abc("RETURN0", 0, 0, 0, false), &wide[..0]),
        (abc("RETURN", 5, 1, 0, false), &wide[..0]),
        (abc("RETURN1", 1, 0, 0, false), &wide[1..2]),
        (abc("RETURN", 2, 4, 0, false), &wide[2..]),
        (abc("RETURN", 0, 6, 0, false), &wide[..]),
    ] {
        for results in 0..=6 {
            run(&caller(ret, results, 2), |regs| {
                assert_eq!(regs.len(), 7);
                assert_eq!(regs[0], Bool(true));
                for (i, actual) in regs[1..].iter().enumerate() {
                    if i < usize::from(results) {
                        assert_eq!(actual, returned.get(i).unwrap_or(&Nil));
                    } else {
                        match i {
                            0 => assert!(matches!(actual, Value::Function(_))),
                            1 => assert_eq!(actual, &Int(11)),
                            2 => assert_eq!(actual, &Int(22)),
                            _ => assert_eq!(actual, &Nil),
                        }
                    }
                }
            })?;
        }
    }
    Ok(())
}

#[test]
fn callee_formals_limit_incoming_arguments_outside_the_exact_arity_model() -> Result<(), String> {
    // The second argument fits the frame, but is not a formal parameter.
    let p = caller(abc("RETURN", 0, 3, 0, false), 2, 1);
    run(&p, |regs| assert_eq!(&regs[1..3], &[Int(11), Nil]))
}

fn bindings(field: Constant) -> Proto {
    // Both upvalues capture caller R0. The last SETUPVAL replaces this
    // binding and must be visible through U1 and in the caller after CALL.
    let slot = Upvalue {
        in_stack: true,
        index: 0,
        kind: 0,
    };
    let child = Proto {
        max_stack: 8,
        upvalues: vec![slot, slot],
        constants: vec![field, Constant::Int(51), Constant::Int(-9), Constant::Nil],
        code: vec![
            abc("GETUPVAL", 0, 0, 0, false),
            abc("SETTABUP", 0, 0, 1, true),
            abc("GETFIELD", 6, 0, 0, false),
            abc("SETI", 0, 255, 6, false),
            abc("GETI", 2, 0, 255, false),
            abc("LOADK", 3, 0, 0, false),
            abc("SETTABLE", 0, 3, 2, true),
            abc("GETTABUP", 4, 1, 0, false),
            abc("SETFIELD", 0, 0, 3, true),
            abc("GETTABLE", 5, 0, 3, false),
            abc("SETFIELD", 0, 0, 2, false),
            // SELF overwrites its own base. R1 must still hold the table.
            abc("SELF", 0, 0, 0, false),
            abc("GETI", 1, 1, 255, false),
            abc("SETUPVAL", 4, 0, 0, false),
            abc("GETUPVAL", 7, 1, 0, false),
            abc("RETURN", 0, 9, 0, false),
        ],
        ..Proto::default()
    };
    Proto {
        max_stack: 9,
        protos: vec![child],
        code: vec![
            abc("NEWTABLE", 0, 0, 0, false),
            abc("EXTRAARG", 0, 0, 0, false),
            abc("CLOSURE", 1, 0, 0, false),
            abc("CALL", 1, 1, 9, false),
            abc("RETURN", 0, 10, 0, false),
        ],
        ..Proto::default()
    }
}

#[test]
fn aliased_raw_bindings_agree_with_source_and_require_short_fields() -> Result<(), String> {
    for key in ["x".to_owned(), "f".repeat(40)] {
        let source = format!(
            r#"
            local t = {{}}
            local function f()
                local b = t
                t.{key} = 51
                local first = b.{key}
                b[255] = first
                local i = b[255]
                local field = "{key}"
                b[field] = -9
                local changed = t.{key}
                b.{key} = nil
                local missing = b[field]
                b.{key} = i
                local value, receiver = b.{key}, b
                t = changed
                return value, receiver[255], i, field, changed, missing, first, t
            end
            local a,b,c,d,e,g,h,i = f()
            return t,a,b,c,d,e,g,h,i
        "#
        );
        let expected = Lua::new().run(source.as_bytes())?;
        let bytes = std::rc::Rc::new(key.into_bytes());
        assert_eq!(
            expected,
            [
                Int(-9),
                Int(51),
                Int(51),
                Int(51),
                Value::Bytes(bytes.clone()),
                Int(-9),
                Nil,
                Int(51),
                Int(-9)
            ]
        );
        run(&bindings(Constant::Bytes(bytes)), |regs| {
            assert_eq!(regs, expected)
        })?;
    }
    for invalid in [Constant::Int(7), Constant::Bytes(vec![b'x'; 41].into())] {
        assert!(
            validate::validate(&bindings(invalid))
                .unwrap_err()
                .contains("short string")
        );
    }
    Ok(())
}

#[test]
fn numeric_metatables_only_handle_failed_conversions() -> Result<(), String> {
    let src = br#"
        debug.setmetatable(0, {
            __band=function(a,b) return a*100+b end,
            __bnot=function() return 55 end,
            __idiv=function() return -1 end
        })
        local x,y,z = 1.5,3,8.0
        return x&y, y&x, ~x, z&y, ~z, z//y
    "#;
    let expected = [
        Value::Float(153.0),
        Value::Float(301.5),
        Int(55),
        Int(0),
        Int(-9),
        Value::Float(2.0),
    ];
    assert_eq!(Lua::new().run(src)?, expected);
    let p = lunox::codegen::compile_chunk(src, b"=conversion")?;
    run(&p, |regs| assert_eq!(regs, expected))
}

#[test]
fn register_helper_ignores_unused_flip_bit() -> Result<(), String> {
    let p = Proto {
        max_stack: 3,
        constants: vec![Constant::Int(8), Constant::Int(2)],
        code: vec![
            abc("LOADK", 0, 0, 0, false),
            abc("LOADK", 1, 0, 0, true),
            abc("IDIV", 2, 0, 1, false),
            abc("MMBIN", 0, 1, 12, true),
            abc("RETURN1", 2, 0, 0, false),
        ],
        ..Proto::default()
    };
    validate::validate(&p)?;
    let mut lua = Lua::new();
    lua.run(b"debug.setmetatable(0,{})")?;
    assert_eq!(lua.run_bytecode(&chunk::dump(&p, false)?)?, [Int(4)]);
    Ok(())
}

#[test]
fn band_helper_preserves_operand_order_after_count_hook_edits() -> Result<(), String> {
    // Force a register pair. The unused k bit must not swap operands.
    // An inexact number makes BAND fall through to the helper.
    let band = Proto {
        num_params: 2,
        max_stack: 3,
        code: vec![
            abc("BAND", 2, 0, 1, false),
            abc("MMBIN", 0, 1, 13, true),
            abc("RETURN1", 2, 0, 0, false),
        ],
        ..Proto::default()
    };
    validate::validate(&band)?;
    let source = br#"
        local f = assert(load((...), '=band', 'b'))
        debug.setmetatable(0, {__band=function(a,b) return a*100+b end})
        local left, right = f(1.5,3), f(3,1.5)
        local count = 0
        debug.sethook(function()
            if debug.getinfo(2,'f').func == f then
                count = count + 1
                -- MMBIN must invoke __band even after both operands
                -- have become integers. Retrying BAND would give 2.
                if count == 2 then assert(debug.setlocal(2,1,6)) end
            end
        end, '', 1)
        local changed = f(1.5,3)
        debug.sethook()
        return left, right, changed
    "#;
    let results = Lua::new().run_script(source, &[chunk::dump(&band, false)?])?;
    assert_eq!(
        results,
        [Value::Float(153.0), Value::Float(301.5), Int(603)]
    );
    Ok(())
}
