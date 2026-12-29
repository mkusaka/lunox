//! Public-API counterparts of selected T.listk and T.listcode checks in code.lua.
//! These exercise Lunox's lowering choices without needing Lua's internal C module.
use lunox::chunk::{self, Constant, DebugInfo, Proto};
use lunox::opcode::Instruction;
use lunox::{Lua, Value, codegen, validate};

type Result<T = ()> = std::result::Result<T, String>;
const SOURCE: &[u8] = b"@prototype.lua";

fn instructions(p: &Proto) -> impl Iterator<Item = Instruction> + '_ {
    p.code.iter().copied().map(Instruction)
}

fn clear_debug(p: &mut Proto) {
    p.source = None;
    p.debug = DebugInfo::default();
    for child in &mut p.protos {
        clear_debug(child);
    }
}

// Require an independent expected result on all three execution paths.
// Compare the whole prototype tree, including register counts and captured slots.
fn check(source: &str, expected: &[Value]) -> Result<Proto> {
    let p = codegen::compile_chunk(source.as_bytes(), SOURCE)?;
    validate::validate(&p)?;
    assert_eq!(Lua::new().run(source.as_bytes())?, expected);
    for strip in [false, true] {
        let bytes = chunk::dump(&p, strip)?;
        let decoded = chunk::load(&bytes)?;
        validate::validate(&decoded)?;
        let mut target = p.clone();
        if strip {
            clear_debug(&mut target);
        }
        assert_eq!(decoded, target);
        assert_eq!(chunk::dump(&decoded, false)?, bytes);
        let mut vm = Lua::new();
        vm.set_budget(Some(100_000));
        assert_eq!(vm.run_bytecode(&bytes)?, expected);
    }
    Ok(p)
}

#[test]
fn constant_pool_reuses_typed_values_and_preserves_bytes() -> Result {
    let text = b"ab\0cd";
    let tuple = [
        Value::Int(100_000),
        Value::Float(100_000.0),
        Value::bytes(text.to_vec()),
    ];
    let expected = tuple.iter().cloned().cycle().take(6).collect::<Vec<_>>();
    let p = check(
        r"return 100000,100000.0,'ab\0cd',100000,1e5,'ab\x00cd'",
        &expected,
    )?;
    assert_eq!(p.constants.len(), 3);
    assert!(p.constants.contains(&Constant::Int(100_000)));
    assert!(p.constants.contains(&Constant::Float(100_000.0)));
    assert!(p.constants.contains(&Constant::Bytes(text.to_vec().into())));
    let indices = instructions(&p)
        .filter(|i| i.name() == Ok("LOADK"))
        .map(Instruction::bx)
        .collect::<Vec<_>>();
    assert_eq!(indices.len(), 6);
    assert_eq!(indices[..3], indices[3..]);
    Ok(())
}

#[test]
fn fixed_call_operands_encode_argument_and_result_counts() -> Result {
    for n in [0_usize, 1, 3, 16, 63] {
        let params = (0..n)
            .map(|i| format!("p{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let args = (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
        let answer = if n == 0 {
            "nil".into()
        } else {
            format!("p{}", n - 1)
        };
        let src = format!(
            "local function f({params}) return {answer}, 42 end
            local a,b,c=f({args}); return a,b,c"
        );
        let last = if n == 0 {
            Value::Nil
        } else {
            Value::Int(n as i64 - 1)
        };
        let p = check(&src, &[last, Value::Int(42), Value::Nil])?;
        let child = &p.protos[0];
        assert_eq!(usize::from(child.num_params), n);
        assert_eq!(child.flags, 0);
        let call = instructions(&p)
            .find(|i| i.name() == Ok("CALL"))
            .ok_or("missing CALL")?;
        assert_eq!((call.b(), call.c()), (n + 1, 4));
        assert!(call.a() + n < usize::from(p.max_stack));
    }
    Ok(())
}

#[test]
fn open_results_preserve_holes_and_parentheses_adjust_to_one() -> Result {
    let p = check(
        r#"
        local function pass(...) return ... end
        local function recv(a,...) return a,select('#',...),... end
        local a,b,c=recv(7,(pass(5,nil,9)))
        return a,b,c,recv(8,pass(6,nil,10))
    "#,
        &[
            Value::Int(7),
            Value::Int(1),
            Value::Int(5),
            Value::Int(8),
            Value::Int(3),
            Value::Int(6),
            Value::Nil,
            Value::Int(10),
        ],
    )?;
    let ops = instructions(&p).collect::<Vec<_>>();
    assert!(ops.iter().any(|i| i.name() == Ok("CALL") && i.c() == 2));
    let start = ops
        .windows(3)
        .position(|w| {
            w[0].name() == Ok("CALL")
                && w[0].c() == 0
                && w[1].name() == Ok("CALL")
                && w[1].b() == 0
                && w[1].c() == 0
                && w[2].name() == Ok("RETURN")
                && w[2].b() == 0
        })
        .ok_or("missing open call chain")?;
    assert_eq!(ops[start].a(), ops[start + 1].a() + 2);
    assert_eq!(ops[start + 1].a(), ops[start + 2].a() + 3);
    let mut broken = p;
    broken.code[start] = Instruction::abc("CALL", ops[start].a() as u8, 4, 2, false)?.0;
    assert!(validate::validate(&broken).is_err());
    Ok(())
}

#[test]
fn jumps_and_loop_back_edges_land_on_valid_instructions() -> Result {
    for limit in [0, 1, 4, 9] {
        let src = format!(
            r#"
            local total=0
            for i=1,{limit} do
                if i%2==0 then total=total+i else total=total-i end
            end
            for _,v in ipairs({{4,5}}) do total=total+v end
            return total
        "#
        );
        let want = (1..=limit).fold(9, |a, n| if n % 2 == 0 { a + n } else { a - n });
        let p = check(&src, &[Value::Int(want)])?;
        let mut seen = [false; 3];
        for (pc, op) in instructions(&p).enumerate() {
            let next = pc + 1;
            match op.name()? {
                "JMP" => {
                    seen[0] = true;
                    let dest = next
                        .checked_add_signed(op.sj() as isize)
                        .ok_or("bad jump")?;
                    let target = Instruction(*p.code.get(dest).ok_or("jump past end")?);
                    assert!(!matches!(
                        target.name()?,
                        "EXTRAARG" | "MMBIN" | "MMBINI" | "MMBINK"
                    ));
                }
                "FORPREP" | "TFORPREP" => {
                    let generic = op.name()? == "TFORPREP";
                    seen[1 + usize::from(generic)] = true;
                    let tail = next + op.bx() + usize::from(generic);
                    let back = Instruction(p.code[tail]);
                    assert_eq!(back.name()?, if generic { "TFORLOOP" } else { "FORLOOP" });
                    assert_eq!(back.a(), op.a());
                    assert_eq!(tail + 1 - back.bx(), next);
                    assert!(tail + 1 < p.code.len());
                }
                _ => {}
            }
        }
        assert_eq!(seen, [true; 3]);
    }
    Ok(())
}

#[test]
fn closures_share_one_binding_per_scope_after_close_and_collection() -> Result {
    let p = check(
        r#"
        local inc,read={},{}
        for i=1,2 do
            local counter=i*10
            inc[i]=function() counter=counter+1 end
            read[i]=function() return counter end
        end
        collectgarbage()
        inc[1](); inc[2](); inc[1]()
        return read[1](),read[2]()
    "#,
        &[Value::Int(12), Value::Int(21)],
    )?;
    assert_eq!(p.protos.len(), 2);
    let first = &p.protos[0];
    assert_eq!(first.upvalues, p.protos[1].upvalues);
    assert_eq!(first.upvalues.len(), 1);
    assert!(first.upvalues[0].in_stack);
    assert_eq!(first.debug.upvalue_names, [Some(b"counter".to_vec())]);
    let slot = p
        .debug
        .locals
        .iter()
        .find(|l| l.name.as_deref() == Some(b"counter"))
        .ok_or("counter")?;
    let closures = instructions(&p)
        .enumerate()
        .filter(|(_, i)| i.name() == Ok("CLOSURE"))
        .collect::<Vec<_>>();
    assert_eq!(closures.len(), 2);
    for (pc, _) in closures {
        assert!((slot.start_pc..slot.end_pc).contains(&(pc as u32)));
    }
    Ok(())
}

#[test]
fn multiline_metadata_records_large_deltas_and_disjoint_shadowed_locals() -> Result {
    let source = format!(
        "local a=1\ndo local a=2; assert(a==2) end\n{}do local a=3; assert(a==3) end\nreturn a",
        "\n".repeat(200)
    );
    let p = check(&source, &[Value::Int(1)])?;
    assert_eq!(p.source.as_deref(), Some(SOURCE));
    let names = p
        .debug
        .locals
        .iter()
        .filter(|l| l.name.as_deref() == Some(b"a"))
        .collect::<Vec<_>>();
    assert_eq!(names.len(), 3);
    assert!(names[0].start_pc <= names[1].start_pc && names[0].end_pc >= names[2].end_pc);
    assert!(names[1].end_pc <= names[2].start_pc);
    assert_eq!(p.debug.line_deltas.len(), p.code.len());
    assert!(!p.debug.absolute_lines.is_empty());
    let mut absolute = p.debug.absolute_lines.iter();
    let mut line = 0i64;
    let mut lines = Vec::new();
    for (pc, &delta) in p.debug.line_deltas.iter().enumerate() {
        if delta == i8::MIN {
            let &(index, number) = absolute.next().ok_or("missing line anchor")?;
            assert_eq!(index as usize, pc);
            line = i64::from(number);
        } else {
            line += i64::from(delta);
        }
        lines.push(line);
    }
    assert!(absolute.next().is_none());
    for line in [1, 2, 203, 204] {
        assert!(lines.contains(&line));
    }
    Ok(())
}

#[test]
fn grandchildren_capture_the_parent_upvalue_after_both_frames_exit() -> Result {
    let p = check(
        r#"
        local function outer(start)
            local function middle()
                return function(step)
                    start=start+step
                    return start
                end
            end
            return middle
        end
        local make=outer(7)
        local left,right=make(),make()
        make=nil
        collectgarbage()
        return left(2),right(3),left(-1)
        "#,
        &[Value::Int(9), Value::Int(12), Value::Int(11)],
    )?;
    let outer = &p.protos[0];
    let middle = &outer.protos[0];
    let inner = &middle.protos[0];
    assert_eq!((inner.line_defined, inner.last_line_defined), (4, 7));
    for child in [middle, inner] {
        assert_eq!(child.upvalues.len(), 1);
        assert_eq!(child.debug.upvalue_names, [Some(b"start".to_vec())]);
        assert_eq!(child.upvalues[0].index, 0);
    }
    assert!(middle.upvalues[0].in_stack);
    assert!(!inner.upvalues[0].in_stack);
    let mut broken = p;
    broken.protos[0].protos[0].protos[0].upvalues[0].index = 1;
    assert!(validate::validate(&broken).is_err());
    Ok(())
}

#[test]
fn pending_close_preserves_open_results_without_tail_transfer() -> Result {
    let p = check(
        r#"
        local closed=0
        local function pass(...) return ... end
        local function plain(...) return pass(...) end
        local function guarded(...)
            local guard <close> = setmetatable({}, {__close=function() closed=closed+1 end})
            return pass(...)
        end
        local a,b,c=guarded(4,nil,9)
        return closed,plain(a,b,c)
    "#,
        &[Value::Int(1), Value::Int(4), Value::Nil, Value::Int(9)],
    )?;
    let plain = &p.protos[1];
    let guarded = &p.protos[2];
    assert!(instructions(plain).any(|i| i.name() == Ok("TAILCALL") && i.b() == 0));
    assert!(instructions(guarded).any(|i| i.name() == Ok("TBC")));
    assert!(!instructions(guarded).any(|i| i.name() == Ok("TAILCALL")));
    assert!(instructions(guarded).any(|i| i.name() == Ok("RETURN") && i.k() && i.b() == 0));
    Ok(())
}
