//! The client keeps lua_Debug records. A frame token is its one-based
//! position in the VM stack, never a pointer into either process.
use super::*;

fn named(values: Values, s: &mut ApiStack, push: bool) -> Result<(i64, Vec<u8>)> {
    let mut values = values.into_iter();
    let Some(Bytes(name)) = values.next() else {
        return Ok((0, vec![]));
    };
    if push && let Some(value) = values.next() {
        s.values.push(value);
    }
    Ok((1, Rc::unwrap_or_clone(name)))
}

fn level(vm: &Lua, token: i64) -> Result<i64> {
    let id = count(token)?;
    if id == 0 {
        return Err("invalid frame token".into());
    }
    let level = vm
        .debug_state
        .stack
        .len()
        .checked_sub(id)
        .ok_or("inactive frame")?;
    Ok(level as i64)
}

fn hook_frame(vm: &Lua, index: usize) -> bool {
    matches!(vm.debug_state.names.get(index), Some(Some((_, "hook"))))
        && matches!(vm.debug_state.stack.get(index),Some(Function(id))
            if matches!(vm.callbacks.get(id), Some(Callback::Peer(_))))
}

pub(super) fn step(
    vm: &mut Lua,
    s: &mut ApiStack,
    op: &str,
    a: i64,
    b: i64,
    data: Vec<u8>,
) -> Result<(i64, Vec<u8>)> {
    let mut out = vec![];
    let n = match op {
        "dbhook" => {
            let hook = s.pop()?;
            vm.debug_library("debug.sethook", &[hook, Value::bytes(data), Int(b)])?;
            0
        }
        "dbishook" => i64::from(
            vm.debug_state.busy
                && vm
                    .debug_state
                    .stack
                    .len()
                    .checked_sub(1)
                    .is_some_and(|i| hook_frame(vm, i)),
        ),
        "dbstack" => {
            // The peer hook trampoline is invisible to a C hook inspecting
            // the interrupted frame, including through nested calls.
            let Some(token) = (0..vm.debug_state.stack.len())
                .rev()
                .filter(|&i| !hook_frame(vm, i))
                .nth(usize::try_from(a).unwrap_or(usize::MAX))
                .map(|i| i + 1)
            else {
                return Ok((0, out));
            };
            out.extend_from_slice(&(token as i64).to_le_bytes());
            1
        }
        "dbinfo" => {
            let target = if a == 0 { s.pop()? } else { Int(level(vm, a)?) };
            let opts = data.strip_prefix(b">").unwrap_or(&data);
            let flags: Vec<u8> = b"flnSLrtu"
                .iter()
                .copied()
                .filter(|k| opts.contains(k))
                .collect();
            let values = vm.debug_library("debug.getinfo", &[target, Value::bytes(flags)])?;
            if let Some(v @ Table(_)) = values.into_iter().next() {
                s.values.push(v);
                1
            } else {
                0
            }
        }
        "dbgetlocal" | "dbsetlocal" => {
            let write = op == "dbsetlocal";
            let target = if a == 0 {
                s.get(-1)
            } else {
                Int(level(vm, a)?)
            };
            if a == 0 && !matches!(target, Function(_)) {
                return Ok((0, out));
            }
            if target == Int(0) {
                // A native callback's actual parameters are its API stack.
                if b <= 0 || !s.valid(b) {
                    return Ok((0, out));
                }
                if write {
                    let replacement = s.pop()?;
                    if s.valid(b) {
                        s.put(b, replacement)?
                    }
                } else {
                    s.values.push(s.get(b));
                }
                return Ok((1, b"(C temporary)".to_vec()));
            }
            let args = [target, Int(b), if write { s.get(-1) } else { Nil }];
            let result = vm.debug_local(write, &args)?;
            if write && matches!(result.first(), Some(Bytes(_))) {
                s.pop()?;
            }
            return named(result, s, !write && a != 0);
        }
        "dbgetup" | "dbsetup" => {
            if !matches!(s.get(a), Function(_)) {
                return Ok((0, out));
            }
            let write = op == "dbsetup";
            let args = [s.get(a), Int(b), if write { s.get(-1) } else { Nil }];
            let result = vm.debug_library(
                if write {
                    "debug.setupvalue"
                } else {
                    "debug.getupvalue"
                },
                &args,
            )?;
            if write && matches!(result.first(), Some(Bytes(_))) {
                s.pop()?;
            }
            return named(result, s, !write);
        }
        "dbjoin" => {
            let pair: [u8; 8] = data.try_into().map_err(|_| "invalid upvalue pair")?;
            let idx = |i: usize| {
                Int(i64::from(i32::from_le_bytes([
                    pair[i],
                    pair[i + 1],
                    pair[i + 2],
                    pair[i + 3],
                ])))
            };
            vm.debug_library("debug.upvaluejoin", &[s.get(a), idx(0), s.get(b), idx(4)])?;
            0
        }
        "dbid" => {
            let result = vm.debug_library("debug.upvalueid", &[s.get(a), Int(b)])?;
            if let Some(UpvalueId(id)) = result.first() {
                out.push(b'U');
                out.extend_from_slice(&id.to_le_bytes());
                1
            } else {
                0
            }
        }
        "dbptr" => {
            let value = s.get(a);
            out.push(kind(&value) as u8);
            match value {
                Table(id) | Function(id) | Thread(id) => {
                    out.push(0);
                    out.extend_from_slice(&(id as u64).to_le_bytes())
                }
                Native(name) => {
                    out.push(1);
                    out.extend_from_slice(name.as_bytes())
                }
                _ => return Ok((0, vec![])),
            }
            1
        }
        "dbyield" => i64::from(truth(&at(
            &vm.coroutine("coroutine.isyieldable", vec![])?,
            0,
        ))),
        _ => return Err("unknown host operation".into()),
    };
    Ok((n, out))
}
