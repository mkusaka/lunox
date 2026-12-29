//! Compare sparse proxy reads with the single-key path forced by a budget.
use lunox::Lua;

fn check(source: &str) -> Result<(), String> {
    for budget in [None, Some(1_000_000)] {
        let mut vm = Lua::new();
        vm.set_budget(budget);
        vm.run(source.as_bytes())?;
        vm.run(format!("assert(load(string.dump(function()\n{source}\nend)))()").as_bytes())?;
    }
    Ok(())
}

#[test]
fn unpack_prefers_nearest_non_nil_entry_after_length() -> Result<(), String> {
    check(
        r#"
        for _,first in ipairs{math.mininteger,-3,math.maxinteger-511} do
            local last=first+511
            local obj={}
            local data={[first]=1,[first+1]=2,[first+2]=obj,[last]=false}
            local mid=setmetatable({[first]=3,[first+1]=0}, {__index=data})
            local len_calls=0
            local mt={__index={}}
            function mt.__len()
                len_calls=len_calls+1
                mt.__index=mid
                return 512
            end
            local proxy=setmetatable({[first]=false,[first+2]=4},mt)
            proxy[first+2]=nil
            local p=table.pack(table.unpack(proxy,first,last))
            assert(len_calls==1 and p.n==512)
            assert(p[1]==false and p[2]==0 and p[3]==obj and p[512]==false)
            for i=4,511 do assert(p[i]==nil) end
        end
    "#,
    )
}

#[test]
fn unpack_falls_back_for_cycles_deep_chains_and_invalid_targets() -> Result<(), String> {
    check(
        r#"
        local a,b={[-2]=11},{[-1]=22}
        setmetatable(a,{__index=b})
        setmetatable(b,{__index=a})
        local x,y=table.unpack(a,-2,-1)
        assert(x==11 and y==22)
        assert(not pcall(table.unpack,a,-2,512))
        local deep={[512]=42}
        for i=1,12 do deep=setmetatable({},{__index=deep}) end
        local p=table.pack(table.unpack(deep,1,512))
        assert(p.n==512 and p[1]==nil and p[512]==42)
        local invalid=setmetatable({[1]=true},{__index=false})
        assert(table.unpack(invalid,1,1))
        assert(not pcall(table.unpack,invalid,1,512))
    "#,
    )
}

#[test]
fn unpack_calls_functions_in_order_and_roots_earlier_results() -> Result<(), String> {
    check(
        r#"
        local calls,proxy=0
        local mid=setmetatable({}, {__index=function(_,i)
            calls=calls+1
            if i==1 then return {tag='live'} end
            if i==2 then
                collectgarbage()
                proxy[3]=false
            end
            return i
        end})
        proxy=setmetatable({[512]=0},{__index=mid})
        local p=table.pack(table.unpack(proxy,1,512))
        assert(calls==510 and p.n==512 and p[1].tag=='live')
        assert(p[2]==2 and p[3]==false and p[511]==511 and p[512]==0)
    "#,
    )
}

#[test]
fn sparse_proxy_respects_execution_budget() {
    let mut vm = Lua::new();
    vm.set_budget(Some(200));
    let error = vm
        .run(b"table.unpack(setmetatable({},{__index={}}),1,4096)")
        .unwrap_err();
    assert!(error.contains("budget"), "{error}");
}
