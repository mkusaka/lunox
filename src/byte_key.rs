//! Builtin identifiers live for the entire process. Keep them borrowed
//! until iteration needs to expose a byte string to Lua. Representation
//! never participates in table lookup or ordering.
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

#[derive(Clone)]
pub(crate) enum ByteKey<'a> {
    Borrowed(&'a [u8]),
    Shared(Rc<Vec<u8>>),
}

impl ByteKey<'_> {
    pub(super) fn as_slice(&self) -> &[u8] {
        match self {
            Self::Borrowed(s) => s,
            Self::Shared(s) => s.as_slice(),
        }
    }

    pub(super) fn shared(&self) -> Rc<Vec<u8>> {
        match self {
            Self::Borrowed(s) => Rc::new(s.to_vec()),
            Self::Shared(s) => s.clone(),
        }
    }
}

impl PartialEq for ByteKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for ByteKey<'_> {}

impl Ord for ByteKey<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl PartialOrd for ByteKey<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for ByteKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Key, Table, Value};

    #[test]
    fn shared_names_overwrite_and_resume_static_keys() {
        let mut table = Table::new();
        let name = || Key::bytes(b"a\0\xff".to_vec());
        table.insert(Key::literal(b"a\0\xff"), Value::Int(1));
        table.insert(Key::literal(b"b"), Value::Int(2));
        table.insert(name(), Value::Int(3));
        assert_eq!(table.len(), 2);
        let dynamic = name().value();
        let Value::Bytes(buffer) = dynamic else {
            panic!("missing string")
        };
        assert_eq!(table.get_name(&buffer), Some(Value::Int(3)));
        assert_eq!(table.get(&name()), Some(Value::Int(3)));
        table.remove(&name());
        assert_eq!(table.get_name(&buffer), None);
        assert_eq!(table.get(&Key::literal(b"a\0\xff")), None);
        let (next, value) = table.next(Some(name())).unwrap().unwrap();
        assert_eq!(next.value(), Value::bytes(b"b".to_vec()));
        assert_eq!(value, Value::Int(2));
        table.insert(name(), Value::Int(4));
        assert_eq!(table.get(&Key::literal(b"a\0\xff")), Some(Value::Int(4)));
    }
}
