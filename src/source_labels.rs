//! The default LP64 Lua build uses 53 pairs of weakly held C strings.
//! The source pointer selects a pair. A hit compares the visible bytes,
//! including their length, and leaves the replacement order unchanged.
use std::rc::{Rc, Weak};

const ROWS: usize = 53;
type Row = [Weak<Vec<u8>>; 2];

#[derive(Default)]
pub(super) struct Labels(Option<Box<[Row; ROWS]>>);

fn label_row(address: u32) -> usize {
    (address as usize) % 53
}

impl Labels {
    pub(super) fn intern(&mut self, name: &Rc<Vec<u8>>) -> Rc<Vec<u8>> {
        let visible = crate::stdlib::option_name(name);
        if visible.len() <= crate::chunk::MAX_SHORT_STRING {
            // The short-string census already compares by content.
            return if visible.len() == name.len() {
                name.clone()
            } else {
                Rc::new(visible.to_vec())
            };
        }
        self.long(visible, name.as_ptr().addr() as u32)
    }

    // lua_pushstring sees a short_src buffer in the current lua_Debug.
    // Only the low address bits select a row. They are implementation
    // dependent, including across different call depths.
    #[inline(never)]
    pub(super) fn short_src(&mut self, text: Vec<u8>) -> Rc<Vec<u8>> {
        if text.len() <= crate::chunk::MAX_SHORT_STRING {
            return Rc::new(text);
        }
        let mut buffer = [0u8; 60];
        buffer[..text.len()].copy_from_slice(&text);
        self.long(&buffer[..text.len()], buffer.as_ptr().addr() as u32)
    }

    fn long(&mut self, visible: &[u8], address: u32) -> Rc<Vec<u8>> {
        let rows = self
            .0
            .get_or_insert_with(|| Box::new(std::array::from_fn(|_| Row::default())));
        let row = &mut rows[label_row(address)];
        for entry in row.iter() {
            if let Some(cached) = entry.upgrade()
                && cached.as_slice() == visible
            {
                return cached;
            }
        }
        // luaS_newlstr owns the source separately from load's argument.
        let source = Rc::new(visible.to_vec());
        row[1] = std::mem::replace(&mut row[0], Rc::downgrade(&source));
        source
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn labels_stop_at_nul_and_do_not_keep_dead_sources_alive() {
        let mut labels = Labels::default();
        let short = Rc::new(b"=a\0hidden".to_vec());
        assert_eq!(labels.intern(&short).as_slice(), b"=a");
        assert!(labels.0.is_none());
        let long = Rc::new(vec![b'a'; 41]);
        let first = labels.intern(&long);
        assert!(!Rc::ptr_eq(&first, &long));
        assert!(Rc::ptr_eq(&first, &labels.intern(&long)));
        let weak = Rc::downgrade(&first);
        drop(first);
        assert!(weak.upgrade().is_none());
        assert_eq!(labels.intern(&long), long);
    }

    #[test]
    fn debug_fields_preserve_content_and_skip_short_cache_entries() {
        let mut labels = Labels::default();
        for n in 0..=59 {
            let bytes = vec![b'x'; n];
            let value = labels.short_src(bytes.clone());
            assert_eq!(*value, bytes);
            assert_eq!(labels.0.is_none(), n <= 40);
        }
    }

    #[test]
    fn second_slot_hits_do_not_promote_or_extend_lifetime() {
        let mut labels = Labels::default();
        // Mutate the input in place to select the same address row
        // deterministically. Cached copies must stay independent.
        let mut key = Rc::new(vec![b'a'; 64]);
        let a = labels.intern(&key);
        Rc::get_mut(&mut key).unwrap()[0] = b'b';
        let b = labels.intern(&key);
        Rc::get_mut(&mut key).unwrap()[0] = b'a';
        assert!(Rc::ptr_eq(&a, &labels.intern(&key)));
        Rc::get_mut(&mut key).unwrap()[0] = b'c';
        let c = labels.intern(&key);
        Rc::get_mut(&mut key).unwrap()[0] = b'b';
        assert!(Rc::ptr_eq(&b, &labels.intern(&key)));
        let weak = Rc::downgrade(&c);
        drop(c);
        assert!(weak.upgrade().is_none());
        assert!(Rc::ptr_eq(&b, &labels.intern(&key)));
        Rc::get_mut(&mut key).unwrap()[0] = b'a';
        let fresh = labels.intern(&key);
        assert_eq!(a, fresh);
        assert!(!Rc::ptr_eq(&a, &fresh));
    }
}
