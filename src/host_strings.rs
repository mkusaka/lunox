//! Visit literal owners at load time and find unexported references
//! when an exported short string loses all known Rc owners.
use super::super::{Lua, Value};
use crate::chunk::{Constant, Proto};
use std::rc::Rc;

type Literal<'a> = dyn FnMut(&[u8], Option<&Rc<Vec<u8>>>) + 'a;
type Visit<'a> = dyn FnMut(&[u8], Option<*const Vec<u8>>) + 'a;

fn prototype(p: &Proto, visit: &mut Literal<'_>) {
    for k in &p.constants {
        if let Constant::Bytes(text) = k {
            visit(text, Some(text));
        }
    }
    if let Some(source) = &p.source {
        visit(source, None);
    }
    for name in p.debug.upvalue_names.iter().flatten() {
        visit(name, None);
    }
    for local in &p.debug.locals {
        if let Some(name) = &local.name {
            visit(name, None);
        }
    }
    for child in &p.protos {
        prototype(child, visit);
    }
}

#[cfg(target_os = "linux")]
impl Lua {
    pub(in crate::vm) fn host_loaded_literals(&mut self, id: usize) -> super::Result<()> {
        if !self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            return Ok(());
        }
        let compiled = self.byte_functions.get(&id).cloned();
        let mut result = Ok(());
        let mut charge = |bytes: &[u8], owner: Option<&Rc<Vec<u8>>>| {
            if result.is_err() {
                return;
            }
            result = match owner {
                Some(text) => self.host_string_handle(text),
                None if bytes.len() <= crate::chunk::MAX_SHORT_STRING => {
                    self.host_copy_string(bytes, None)
                }
                None => return,
            }
            .map(|_| ());
        };
        if let Some(f) = compiled {
            prototype(&f.proto, &mut charge);
            if let Some(label) = f.long_source() {
                charge(label, Some(label));
            }
        }
        result
    }
}

pub(super) fn trace(vm: &Lua, visit: &mut Visit<'_>) {
    let mut trace_text = |text: &[u8], _: Option<&Rc<Vec<u8>>>| visit(text, None);
    for f in vm.byte_functions.values() {
        prototype(&f.proto, &mut trace_text);
    }
    let value = |v: &Value| {
        if let Value::Bytes(text) = v {
            visit(text, Some(Rc::as_ptr(text)));
        }
    };
    vm.visit_frame_values(value);
}
