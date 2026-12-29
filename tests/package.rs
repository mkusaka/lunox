use lunox::Lua;

#[test]
fn all_in_one_searcher_uses_first_segment_and_preserves_diagnostics() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.enable_temp_files();
    vm.run(
        br#"
        local full, root = package.searchers[3], package.searchers[4]
        assert(type(full) == 'function' and type(root) == 'function' and full ~= root)
        assert(select('#', root('plain')) == 0)
        package.cpath = '?.so;lib/?.so'
        local sep = package.config:sub(1,1)
        local base = 'a' .. sep .. 'b' .. sep .. 'c.so'
        local missing = "no file '" .. base .. "'\n\tno file 'lib/" .. base .. "'"
        assert(full('a.b.c') == missing)
        local roots = "no file 'a.so'\n\tno file 'lib/a.so'"
        assert(root('a.b.c') == roots)
        local ok, msg = pcall(require, 'a.b.c')
        assert(not ok and msg:find(missing .. '\n\t' .. roots, 1, true))
        package.cpath = ''
        assert(root('a.b') == "no file ''" and full('a') == "no file ''")
        package.cpath = {}
        assert(select('#', root('plain')) == 0)
        assert(not pcall(root, 'a.b'))
        "#,
    )?;
    Ok(())
}

#[test]
fn finding_native_candidate_never_executes_it() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.set_file_loader(|name| match name {
        Some(b"first.so") => Ok(b"ran=true; return 42".to_vec()),
        _ => Err("missing".into()),
    });
    vm.run(
        br#"
        package.cpath = '?.so'
        for _, name in ipairs{'first', 'first.second.third'} do
            local ok, err = pcall(require, name)
            assert(not ok and err:find("error loading module '" .. name .. "' from file 'first.so'", 1, true))
            assert(err:find("dynamic libraries not enabled", 1, true))
            assert(package.loaded[name] == nil and not ran)
        end
        assert(not package.loadlib('first.so', '*'))
        package.preload['first.second'] = function() return 42 end
        assert(require('first.second') == 42 and not ran)
        "#,
    )?;
    Ok(())
}

#[test]
fn loader_installation_preserves_existing_host_searchers() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.run(
        br#"
        assert(package.searchers[2] == nil and package.searchers[4] == nil)
        function custom() return function() return 'ok' end end
        package.searchers[4] = custom
        "#,
    )?;
    vm.set_file_loader(|_| Err("missing".into()));
    vm.run(
        br#"
        assert(package.searchers[4] == custom)
        assert(require('example.sub') == 'ok')
        assert(io.popen == nil and (not os or not os.execute))
        "#,
    )?;
    Ok(())
}
