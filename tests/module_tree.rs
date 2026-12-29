//! Lua-only module resolution cases from the nonportable part of attrib.lua.
//! Names are keys in an isolated map. No host paths are opened.
use lunox::{FileChange, Lua};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

fn allowed(name: &[u8]) -> Result<Vec<u8>, String> {
    let name = name
        .iter()
        .map(|&c| if c == b'\\' { b'/' } else { c })
        .collect::<Vec<_>>();
    match name.as_slice() {
        b"libs/demo/init.lua"
        | b"libs/demo/item.lua"
        | b"libs/demo/item.lc"
        | b"libs/nested.lua"
        | b"libs/missing_result.lua"
        | b"libs/fallback"
        | b"libs/rr-r.lua"
        | b"libs/broken.lua"
        | b"libs/runtime.lua" => Ok(name),
        _ => Err("unknown module file".into()),
    }
}

fn virtual_tree() -> Lua {
    let mut vm = Lua::new();
    let files = Rc::new(RefCell::new(HashMap::<Vec<u8>, Vec<u8>>::new()));
    let input = files.clone();
    vm.set_file_loader(move |path| {
        let name = allowed(path.ok_or("stdin unavailable")?)?;
        input
            .borrow()
            .get(&name)
            .cloned()
            .ok_or_else(|| "missing module file".into())
    });
    vm.set_file_writer(move |change| {
        let mut files = files.borrow_mut();
        match change {
            FileChange::Write { name, data } => {
                files.insert(allowed(name)?, data.to_vec());
            }
            FileChange::Remove(name) => {
                files.remove(&allowed(name)?).ok_or("missing module file")?;
            }
            _ => return Err("unsupported operation".into()),
        }
        Ok(())
    });
    vm
}

#[test]
fn submodules_use_separate_environments_and_keep_loader_data() -> Result<(), String> {
    let mut vm = virtual_tree();
    vm.run(
        br#"
        local function write(path, text)
            local f <close> = assert(io.open(path,'w'))
            assert(f:write(text))
        end
        assert(not io.open("libs/../out","w"))
        assert(not io.open("libs/demo/other.lua","w"))
        package.path='libs/?.lua;libs/?.lc;libs/?/init.lua'
        local item = 'libs/demo' .. package.config:sub(1,1) .. 'item'
        write('libs/demo/init.lua', 'local _ENV={}; value=9; return _ENV')
        write(item..'.lua', 'local _ENV={}; name,path=...; value=12; return _ENV')
        write(item..'.lc', 'return {value=42}')
        value=0
        local parent, init = require('demo')
        assert(init=='libs/demo/init.lua' and parent.value==9 and value==0)
        assert(package.searchpath('demo.item',package.path)==item..'.lua')
        local child, origin = require('demo.item')
        assert(child.name=='demo.item' and child.path==origin and origin==item..'.lua')
        assert(child.value==12 and parent.value==9 and value==0)
        assert(os.remove(item..'.lua'))
        assert(require('demo.item')==child and select('#',require('demo.item'))==1)
        package.loaded['demo.item']=nil
        local reloaded, fallback = require('demo.item')
        assert(reloaded.value==42 and fallback==item..'.lc')
        assert(require('demo')==parent and parent.value==9)
    "#,
    )?;
    Ok(())
}

#[test]
fn module_cache_handles_recursive_loading_false_nil_and_template_order() -> Result<(), String> {
    virtual_tree().run(
        br#"
        local function write(path, text)
            io.output('libs/'..path)
            io.write(text)
            assert(io.close())
        end
        write('nested.lua', [[
            local name, path = ...
            assert(debug.getinfo(1,'S').source == '@' .. path)
            package.loaded[name] = 91
            assert(require(name) == 91)
        ]])
        write('missing_result.lua', 'assert(require("nested")==91)')
        write('fallback', 'hits=(hits or 0)+1; return false')
        write('rr-r.lua', 'return 72')
        package.path='libs/?.lua;libs/??-?.lua;libs/fallback'
        assert(package.searchpath("rr::r.lua","libs/?","::","-")=="libs/rr-r.lua")
        assert(package.searchpath("nested.lua","libs/?","")=="libs/nested.lua")
        assert(require("missing_result")==true and package.loaded.nested==91)
        assert(require("nested")==91 and require('r')==72)
        for i=1,2 do
            local answer, origin=require('uncached')
            assert(answer==false and origin=='libs/fallback' and hits==i)
        end
    "#,
    )?;
    Ok(())
}

#[test]
fn module_compile_and_execution_errors_do_not_populate_the_cache() -> Result<(), String> {
    virtual_tree().run(
        br#"
        package.path='libs/?.lua'
        assert(io.open('libs/runtime.lua','w')):write('error("module aborted")'):close()
        assert(io.open('libs/broken.lua','w')):write('local value = '):close()
        local ok, reason = pcall(require, 'runtime')
        assert(not ok and reason:find('module aborted') and not package.loaded.runtime)
        ok, reason = pcall(require, 'broken')
        assert(not ok and not package.loaded.broken)
        assert(reason:find("error loading module 'broken' from file 'libs/broken.lua'",1,true))
        assert(io.open('libs/broken.lua','w')):write('return 42'):close()
        assert(require('broken')==42)
    "#,
    )?;
    Ok(())
}
