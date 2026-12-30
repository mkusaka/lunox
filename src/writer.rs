//! Optional virtual filesystem mutations. No process-wide state is changed.
use crate::{Lua, Value};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

/// A mutation requested by a Lua script. Names and contents are untrusted
/// bytes. A host callback must validate all names and deny unwanted changes.
#[derive(Debug, Clone, Copy)]
pub enum FileChange<'a> {
    /// Create an empty file only if the name does not exist.
    Create(&'a [u8]),
    /// Replace the entire contents, creating if necessary.
    Write {
        name: &'a [u8],
        data: &'a [u8],
    },
    Remove(&'a [u8]),
    Rename {
        from: &'a [u8],
        to: &'a [u8],
    },
}

pub(crate) type Writer = Box<dyn Fn(FileChange<'_>) -> Result<(), String>>;
pub(crate) const MAX_SIZE: usize = 64 * 1024 * 1024;

#[derive(Default)]
struct WorkspaceUsage {
    files: Cell<usize>,
    bytes: Cell<usize>,
}

// A directory entry and its open C-host handles share one backing
// allocation. Removing a name does not invalidate those handles.
pub(crate) struct WorkspaceFile {
    data: RefCell<Vec<u8>>,
    usage: Rc<WorkspaceUsage>,
    #[cfg(feature = "c-host")]
    version: Cell<u64>,
}

// Lowering the limit does not invalidate existing files. A replacement
// may shrink an over-budget workspace without first making it fit.
fn workspace_charge(used: usize, old: usize, new: usize, limit: usize) -> Option<usize> {
    let kept = used.checked_sub(old)?;
    if new > old && new > limit.min(MAX_SIZE).saturating_sub(kept) {
        return None;
    }
    Some(kept + new)
}

#[cfg(kani)]
#[kani::proof]
fn workspace_replacement_preserves_other_charges() {
    let used = kani::any::<usize>();
    let old = kani::any::<usize>();
    let new = kani::any::<usize>();
    let limit = kani::any::<usize>();
    let next = workspace_charge(used, old, new, limit);
    if old > used {
        assert!(next.is_none());
        return;
    }
    let total = (used - old) as u128 + new as u128;
    assert_eq!(
        next.is_some(),
        new <= old || (total <= limit as u128 && total <= MAX_SIZE as u128)
    );
    if let Some(charged) = next {
        assert_eq!(charged as u128, total);
        // The last detached handle releases only its own storage.
        assert_eq!(charged - new, used - old);
    }
}

impl WorkspaceFile {
    pub(crate) fn snapshot(&self) -> Vec<u8> {
        self.data.borrow().clone()
    }

    #[cfg(feature = "c-host")]
    pub(crate) fn version(&self) -> u64 {
        self.version.get()
    }

    pub(crate) fn replace(&self, data: &[u8], limit: usize) -> Result<(), String> {
        let mut old = self.data.borrow_mut();
        let next = workspace_charge(self.usage.bytes.get(), old.len(), data.len(), limit)
            .ok_or("virtual workspace full")?;
        *old = data.to_vec();
        self.usage.bytes.set(next);
        #[cfg(feature = "c-host")]
        self.version.set(self.version.get().saturating_add(1));
        Ok(())
    }
}

impl Drop for WorkspaceFile {
    fn drop(&mut self) {
        self.usage.files.set(self.usage.files.get() - 1);
        self.usage
            .bytes
            .set(self.usage.bytes.get() - self.data.get_mut().len());
    }
}

#[derive(Default)]
struct TempFiles {
    tree: bool,
    data: HashMap<Vec<u8>, Rc<WorkspaceFile>>,
    usage: Rc<WorkspaceUsage>,
}

impl TempFiles {
    fn check(&self, name: &[u8]) -> Result<(), String> {
        if name.is_empty()
            || name.len() > 255
            || matches!(name, b"." | b"..")
            || (self.tree
                && name
                    .split(|b| *b == b'/')
                    .any(|c| matches!(c, b"" | b"." | b"..")))
            || (!self.tree && name.contains(&b'/'))
            || name.iter().any(|b| matches!(b, b'\\' | b':' | 0))
        {
            return Err("expected a single virtual filename".into());
        }
        Ok(())
    }

    fn change(&mut self, change: FileChange<'_>, limit: usize) -> Result<(), String> {
        match change {
            FileChange::Create(name) => {
                if self.data.contains_key(name) {
                    return Err("file already exists".into());
                }
                self.change(FileChange::Write { name, data: &[] }, limit)?;
            }
            FileChange::Write { name, data } => {
                self.check(name)?;
                if let Some(file) = self.data.get(name) {
                    return file.replace(data, limit);
                }
                if self.usage.files.get() >= 4096 {
                    return Err("virtual workspace full".into());
                }
                let file = Rc::new(WorkspaceFile {
                    data: RefCell::new(Vec::new()),
                    usage: self.usage.clone(),
                    #[cfg(feature = "c-host")]
                    version: Cell::new(0),
                });
                // A denied first write drops the unpublished entry and
                // returns its slot before this method exits.
                self.usage.files.set(self.usage.files.get() + 1);
                file.replace(data, limit)?;
                self.data.insert(name.to_vec(), file);
            }
            FileChange::Remove(name) => {
                self.data.remove(name).ok_or("no such file")?;
            }
            FileChange::Rename { from, to } => {
                self.check(to)?;
                let file = self.data.remove(from).ok_or("no such file")?;
                self.data.insert(to.to_vec(), file);
            }
        }
        Ok(())
    }
}

impl Lua {
    /// Create a new in-memory workspace, discarding previous file callbacks.
    /// Flat filenames only, at most 4096 files and 64 MiB of stored bytes.
    /// The virtual standard input is empty and no commands are available.
    pub fn enable_temp_files(&mut self) {
        self.install_workspace(
            false,
            |name| {
                if name.is_none() {
                    Ok(Vec::new())
                } else {
                    Err("no such file".into())
                }
            },
            |_| false,
        );
    }

    pub(crate) fn install_workspace(
        &mut self,
        tree: bool,
        fallback: impl Fn(Option<&[u8]>) -> Result<Vec<u8>, String> + 'static,
        reserved: impl Fn(&[u8]) -> bool + 'static,
    ) {
        let data = Rc::new(RefCell::new(TempFiles {
            tree,
            ..TempFiles::default()
        }));
        let files = data.clone();
        self.set_file_loader(move |name| {
            if let Some(path) = name {
                if matches!(path, b"/dev/null" | b"/dev/full") {
                    return Err("write-only virtual stream".into());
                }
                // Lua's default package.path uses "./?.lua".
                let key = path.strip_prefix(b"./").unwrap_or(path);
                let normalized;
                let key = if tree && key.windows(3).any(|w| w == b"/./") {
                    normalized = key
                        .split(|c| *c == b'/')
                        .filter(|x| *x != b".")
                        .collect::<Vec<_>>()
                        .join(&b'/');
                    normalized.as_slice()
                } else {
                    key
                };
                if let Some(file) = files.borrow().data.get(key) {
                    return Ok(file.snapshot());
                }
            }
            fallback(name)
        });
        #[cfg(feature = "c-host")]
        let entries = data.clone();
        let limit = self.io_byte_limit();
        self.set_file_writer(move |change| {
            if let FileChange::Create(path) = change
                && reserved(path)
            {
                return Err("file already exists".into());
            }
            data.borrow_mut()
                .change(change, limit.get().unwrap_or(MAX_SIZE))
        });
        #[cfg(feature = "c-host")]
        self.set_workspace_lookup(Box::new(move |name| {
            let key = name.strip_prefix(b"./").unwrap_or(name);
            entries.borrow().data.get(key).cloned()
        }));
        self.enable_virtual_sinks();
        self.set_virtual_environment([(b"PATH".to_vec(), Vec::new())]);
    }
}

pub(crate) fn failure(message: &str, code: i64) -> Vec<Value> {
    vec![
        Value::Nil,
        Value::bytes(message.as_bytes().to_vec()),
        Value::Int(code),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unlinked_workspace_entry_reserves_its_slot() -> Result<(), String> {
        let mut files = TempFiles::default();
        for i in 0..4096 {
            files.change(FileChange::Create(i.to_string().as_bytes()), MAX_SIZE)?;
        }
        let open = files.data[b"0".as_slice()].clone();
        files.change(FileChange::Remove(b"0"), MAX_SIZE)?;
        assert!(files.change(FileChange::Create(b"x"), MAX_SIZE).is_err());
        drop(open);
        files.change(FileChange::Create(b"x"), MAX_SIZE)?;
        assert_eq!(files.usage.files.get(), 4096);
        Ok(())
    }

    #[test]
    fn detached_workspace_files_keep_their_quota_until_last_close() -> Result<(), String> {
        let mut files = TempFiles::default();
        let data = b"abc";
        files.change(FileChange::Write { name: b"x", data }, 6)?;
        files.change(FileChange::Write { name: b"y", data }, 6)?;
        let source = files.data[b"x".as_slice()].clone();
        let old = files.data[b"y".as_slice()].clone();
        files.change(
            FileChange::Rename {
                from: b"x",
                to: b"x",
            },
            6,
        )?;
        assert!(Rc::ptr_eq(&source, &files.data[b"x".as_slice()]));
        files.change(
            FileChange::Rename {
                from: b"x",
                to: b"y",
            },
            6,
        )?;
        assert!(Rc::ptr_eq(&source, &files.data[b"y".as_slice()]));
        assert_eq!((files.usage.files.get(), files.usage.bytes.get()), (2, 6));
        assert!(old.replace(b"abcd", 6).is_err());
        assert_eq!(old.snapshot(), data);
        assert!(
            files
                .change(FileChange::Write { name: b"z", data }, 6)
                .is_err()
        );
        assert!(!files.data.contains_key(b"z".as_slice()));
        files.change(FileChange::Remove(b"y"), 6)?;
        let alias = old.clone();
        drop(old);
        assert_eq!((files.usage.files.get(), files.usage.bytes.get()), (2, 6));
        drop(alias);
        assert_eq!((files.usage.files.get(), files.usage.bytes.get()), (1, 3));
        source.replace(b"abcdef", 6)?;
        assert_eq!(files.usage.bytes.get(), 6);
        drop(source);
        assert_eq!((files.usage.files.get(), files.usage.bytes.get()), (0, 0));
        Ok(())
    }

    #[test]
    fn virtual_outputs_and_unnamed_file() -> Result<(), String> {
        let mut vm = Lua::new();
        vm.enable_temp_files();
        vm.run(
            br#"
            local tmp=assert(io.tmpfile())
            assert(tmp:write("a\0b"):seek("set")==0)
            assert(tmp:read("a")=="a\0b")
            assert(tmp:close())
            assert(not io.open("/dev/null"))
            assert(not io.open("/dev/full","r+"))
            local discard=assert(io.open("/dev/null","wb"))
            assert(discard:write("hello"):flush() and discard:close())
            local full=assert(io.open("/dev/full","w"))
            local ok,msg,code=full:write("hello"):flush()
            assert(not ok and msg and code==28)
            assert(full:setvbuf("no"))
            local ok,msg,code,count=full:write("next")
            assert(not ok and msg and code==28 and count==0)
            assert(full:close())
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn temp_files_are_local_to_one_vm() -> Result<(), String> {
        let mut vm = Lua::new();
        vm.enable_os();
        vm.enable_temp_files();
        vm.run(
            br#"
            assert(os.getenv("PATH")=="" and os.getenv("HOME")==nil)
            assert(not io.open("../outside", "w"))
            assert(not io.open("/outside", "w"))
            assert(not io.open("bad\0name", "w"))
            local f = assert(io.open("notes", "w+b"))
            assert(f:write("123", 45):seek("set", 1)==1)
            f:write("a\0")
            f:seek("set")
            assert(f:read("a")=="1a\00045")
            assert(f:close() and io.type(f)=="closed file")
            local g = assert(io.open("notes", "a"))
            g:seek("set",0)
            assert(g:write("!") and g:close())
            assert(os.rename("notes", "moved"))
            assert(not io.open("notes"))
            assert(io.open("moved"):read("a")=="1a\00045!")
            assert(os.remove("moved") and not os.remove("moved"))
            io.output("out")
            io.write("return ",21*2)
            assert(io.close())
            assert(dofile("out")==42)
            io.input("out")
            collectgarbage()
            assert(io.read("a")=="return 42")
        "#,
        )?;
        let mut other = Lua::new();
        other.enable_temp_files();
        other.run(b"assert(not io.open('out'))")?;
        Ok(())
    }

    #[test]
    fn callback_denial_keeps_cursor_and_data() -> Result<(), String> {
        let mut vm = Lua::new();
        vm.set_file_loader(|_| Ok(b"abc".to_vec()));
        vm.set_file_writer(|change| match change {
            FileChange::Write {
                name: b"safe",
                data: b"abc",
            } => Ok(()),
            _ => Err("denied".into()),
        });
        vm.run(
            br#"
            assert(not io.open("other", "w"))
            local f = assert(io.open("safe","r+"))
            local ok, reason=f:write("no")
            assert(not ok and reason=="denied" and f:seek()==0 and f:read("a")=="abc")
            assert(not os.remove("safe") and not os.rename("safe","other"))
        "#,
        )?;
        vm.set_file_loader(|_| Ok(Vec::new()));
        vm.run(b"assert(not pcall(io.open,'safe','w'))")?;
        Ok(())
    }

    #[test]
    fn default_workspace_output_flushes_on_seek_close_and_collection() -> Result<(), String> {
        let mut vm = Lua::new();
        vm.enable_temp_files();
        vm.run(
            br#"
            local function read()
                local f <close> = assert(io.open("output"))
                return f:read("a")
            end
            io.output("output")
            io.write("a")
            assert(read()=="")
            assert(io.flush() and read()=="a")
            io.write("b")
            assert(io.output():seek()==2 and read()=="ab")
            io.write("c")
            assert(io.close() and read()=="abc")
            io.output("output")
            io.write("next")
            io.output(io.stdout)
            collectgarbage()
            assert(read()=="next")
            io.output("output")
            io.write(string.rep("x", 8192))
            assert(#read()==8192)
            io.close()
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn buffered_updates_become_visible_on_flush_and_close() -> Result<(), String> {
        let mut vm = Lua::new();
        vm.enable_temp_files();
        vm.run(
            br#"
            local writer = assert(io.open("data", "w"))
            local reader = assert(io.open("data", "r"))
            writer:setvbuf("full", 128)
            writer:write("left")
            assert(reader:read("a") == "")
            writer:flush()
            reader:seek("set")
            assert(reader:read("a") == "left")
            writer:setvbuf("line")
            writer:write("right")
            reader:seek("set")
            assert(reader:read("a") == "left")
            writer:write("\n")
            assert(reader:read("a") == "right\n")
            reader:seek("set")
            assert(reader:read("a") == "leftright\n")
            writer:write("last"):close()
            reader:seek("end", -4)
            assert(reader:read("a") == "last")
        "#,
        )?;
        Ok(())
    }
}
