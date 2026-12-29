//! A budget disables counted-loop batching, providing a scalar reference
//! for both the syntax tree evaluator and the serialized register VM.
use lunox::{Lua, Value, chunk, codegen};

fn compare(source: &str, expected: &[Value]) -> Result<(), String> {
    let proto = codegen::compile_chunk(source.as_bytes(), b"=sequence")?;
    let binary = chunk::dump(&proto, false)?;
    for budget in [None, Some(2_000_000)] {
        let mut tree = Lua::new();
        tree.set_budget(budget);
        assert_eq!(tree.run(source.as_bytes())?, expected, "source {budget:?}");
        let mut registers = Lua::new();
        registers.set_budget(budget);
        assert_eq!(
            registers.run_bytecode(&binary)?,
            expected,
            "registers {budget:?}"
        );
    }
    Ok(())
}

#[test]
fn sequence_reads_iteration_and_deletion_with_capacity_hints() -> Result<(), String> {
    for (array, hash) in [(0, 0), (33, 0), (256, 0), (0, 256), (1, 4), (33, 128)] {
        let source = format!(
            r#"
            local t=table.create({array},{hash})
            for i=1,65 do t[i]=i end
            for i=66,131 do t[i]=i end
            assert(#t==131 and rawlen(t)==131)
            assert(rawget(t,1.0)==1 and rawget(t,131)==131)
            assert(rawget(t,2.5)==nil and rawget(t,132)==nil)
            local seen,count,sum={{}},0,0
            for k,v in pairs(t) do
                assert(k==v and not seen[k] and rawget(t,k)==v)
                seen[k]=true
                count=count+1
                sum=sum+v
            end
            collectgarbage()
            local k,v=next(t)
            local deleted=0
            while k~=nil do
                assert(k==v)
                t[k]=nil
                deleted=deleted+1
                k,v=next(t,k)
            end
            assert(next(t)==nil and rawlen(t)==0)
            return count,sum,deleted
        "#
        );
        compare(
            &source,
            &[Value::Int(131), Value::Int(8646), Value::Int(131)],
        )?;
    }
    Ok(())
}

#[test]
fn sequence_move_unpack_and_alias_overwrites() -> Result<(), String> {
    compare(
        r#"
            local t={}
            for i=1,1025 do t[i]=i end
            for i=1026,1051 do t[i]=i end
            local u=table.pack(table.unpack(t,0,1052))
            assert(u.n==1053 and u[1]==nil and u[1053]==nil)
            for i=1,1051 do assert(u[i+1]==i) end
            local copy=table.move(t,1023,1051,-2,{})
            assert(copy[-2]==1023 and copy[26]==1051)
            assert(table.move(t,1,10,4,t)==t)
            for i=4,13 do assert(t[i]==i-3) end
            table.move({[1]=false,[3]=9},1,3,20,t)
            assert(t[20]==false and rawget(t,21)==nil and t[22]==9)
            local alias=t
            rawset(alias,1.0,88)
            t[2]=nil
            t[0]=-5
            t.label="ok"
            collectgarbage()
            assert(alias.label=="ok" and alias[2]==nil)
            return t[1],alias[0],alias[3],t[1025],t[1051]
        "#,
        &[88, -5, 3, 1025, 1051].map(Value::Int),
    )
}

#[test]
fn sequence_survives_weak_collection_and_respects_new_metatable() -> Result<(), String> {
    compare(
        r#"
            local t={}
            for i=1,257 do t[i]=i end
            setmetatable(t,{__mode="kv"})
            collectgarbage()
            assert(t[1]==1 and t[257]==257 and rawlen(t)==257)
            local function weaken()
                t[10]={}
                t[{}]=123
            end
            weaken()
            collectgarbage()
            collectgarbage()
            assert(rawget(t,10)==nil)
            local count=0
            for k,v in pairs(t) do assert(k==v) count=count+1 end
            local writes=0
            setmetatable(t,{
                __index=function(_,k) return -k end,
                __newindex=function(tab,k,v) writes=writes+1 rawset(tab,k,v*2) end
            })
            assert(t[10]==-10 and t[9]==9)
            for i=1,258 do t[i]=i end
            return count,writes,t[9],t[10],t[257],t[258]
        "#,
        &[256, 2, 9, 20, 257, 516].map(Value::Int),
    )
}
