//! Exercise the original attrib.lua through the safe Rust embedding API.
//! A host callback copies byte strings in place of the native external
//! string fixture. This does not test C module loading or ownership in C.
#![forbid(unsafe_code)]
//! Names are keys in an isolated map. No host paths are opened.
use lunox::{FileChange, Lua};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

fn allowed(name: &[u8]) -> Result<Vec<u8>, String> {
    if !name.starts_with(b"libs/") || name.windows(2).any(|x| x == b"..") {
        return Err("not in tree".into());
    }
    Ok(name
        .strip_prefix(b"libs/./")
        .map_or_else(|| name.to_vec(), |n| [&b"libs/"[..], n].concat()))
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

fn main() -> Result<(), String> {
    let data = std::fs::read("target/reference/lua-5.5.1-tests/attrib.lua")
        .map_err(|e| format!("run scripts/reference.sh first ({e})"))?;
    for binary in [false, true] {
        let mut vm = virtual_tree();
        vm.enable_os();
        vm.set_function("copy_string", |args| match args {
            [lunox::Value::Bytes(b)] => Ok(vec![lunox::Value::bytes(b.to_vec())]),
            _ => Err("expected string".into()),
        });
        vm.run(br#"_port=false;_soft=false;package.preload['lib2-v2']=function() return {newstr=copy_string} end"#)?;
        let res = if binary {
            vm.run_bytecode(&lunox::chunk::dump(
                &lunox::codegen::compile_chunk(&data, b"@attrib.lua")?,
                false,
            )?)
        } else {
            vm.run(&data)
        };
        let output = vm.take_output();

        res?;
        if !output.ends_with(b"OK\n")
            || !output
                .windows(b"testing external strings".len())
                .any(|x| x == b"testing external strings")
        {
            return Err("missing attrib.lua completion or string checks".into());
        }
        let mode = if binary { "bytecode" } else { "source" };
        println!("attrib.lua {mode} passed with Rust host callbacks");
    }
    Ok(())
}
