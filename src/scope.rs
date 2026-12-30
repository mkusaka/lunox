//! Lexical lookups and captures. A main chunk starts with just _ENV,
//! and a first local or second upvalue can share the same inline space
//! as a HashMap header on 64-bit targets.
use super::{HashMap, Rc, RefCell, Slot, Value};

type Binding = (Rc<str>, Slot);

#[derive(Clone, Default)]
pub(super) enum Scope {
    #[default]
    Empty,
    // Keep the implicit name unallocated through ordinary global reads
    // and tracing. Only a capture, a key query or promotion needs its Rc.
    Environment(std::cell::OnceCell<Rc<str>>, Slot),
    Single(Binding),
    Pair([Binding; 2]),
    Many(HashMap<Rc<str>, Slot>),
}

impl Scope {
    pub(super) fn environment(value: Value) -> Self {
        Self::Environment(std::cell::OnceCell::new(), Rc::new(RefCell::new(value)))
    }

    pub(super) fn get_key_value(&self, name: &str) -> Option<(&Rc<str>, &Slot)> {
        match self {
            Self::Empty => None,
            Self::Environment(key, slot) => {
                (name == "_ENV").then(|| (key.get_or_init(|| Rc::from("_ENV")), slot))
            }
            Self::Single((key, slot)) => (key.as_ref() == name).then_some((key, slot)),
            Self::Pair([first, second]) => {
                if second.0.as_ref() == name {
                    Some((&second.0, &second.1))
                } else {
                    (first.0.as_ref() == name).then_some((&first.0, &first.1))
                }
            }
            Self::Many(map) => map.get_key_value(name),
        }
    }

    pub(super) fn get(&self, name: &str) -> Option<&Slot> {
        if let Self::Environment(_, slot) = self {
            return (name == "_ENV").then_some(slot);
        }
        self.get_key_value(name).map(|(_, slot)| slot)
    }

    pub(super) fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub(super) fn insert(&mut self, name: Rc<str>, slot: Slot) {
        match self {
            Self::Empty => *self = Self::Single((name, slot)),
            Self::Environment(_, old) if name.as_ref() == "_ENV" => *old = slot,
            Self::Environment(key, old) => {
                let label = key.take().unwrap_or_else(|| Rc::from("_ENV"));
                *self = Self::Pair([(label, old.clone()), (name, slot)]);
            }
            Self::Single((key, old)) if *key == name => *old = slot,
            Self::Single(first) => *self = Self::Pair([first.clone(), (name, slot)]),
            Self::Pair([first, _]) if first.0 == name => first.1 = slot,
            Self::Pair([_, second]) if second.0 == name => second.1 = slot,
            Self::Pair([first, second]) => {
                *self = Self::Many(HashMap::from([first.clone(), second.clone(), (name, slot)]));
            }
            Self::Many(map) => {
                map.insert(name, slot);
            }
        }
    }

    pub(super) fn remove(&mut self, name: &str) {
        match self {
            Self::Environment(..) if name == "_ENV" => *self = Self::Empty,
            Self::Single((key, _)) if key.as_ref() == name => *self = Self::Empty,
            Self::Pair([first, second]) if first.0.as_ref() == name => {
                *self = Self::Single(second.clone())
            }
            Self::Pair([first, second]) if second.0.as_ref() == name => {
                *self = Self::Single(first.clone())
            }
            Self::Many(map) => {
                map.remove(name);
            }
            _ => {}
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Environment(..) | Self::Single(..) => 1,
            Self::Pair(..) => 2,
            Self::Many(map) => map.len(),
        }
    }

    fn explicit_entries(&self) -> impl Iterator<Item = (&Rc<str>, &Slot)> {
        let (inline, many) = match self {
            Self::Empty | Self::Environment(..) => (&[][..], None),
            Self::Single(one) => (std::slice::from_ref(one), None),
            Self::Pair(pair) => (pair.as_slice(), None),
            Self::Many(map) => (&[][..], Some(map)),
        };
        inline
            .iter()
            .map(|(key, slot)| (key, slot))
            .chain(many.into_iter().flatten())
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &Rc<str>> {
        let environment = match self {
            Self::Environment(key, _) => Some(key.get_or_init(|| Rc::from("_ENV"))),
            _ => None,
        };
        environment
            .into_iter()
            .chain(self.explicit_entries().map(|(key, _)| key))
    }

    pub(super) fn values(&self) -> impl Iterator<Item = &Slot> {
        let (first, second, many) = match self {
            Self::Empty => (None, None, None),
            Self::Environment(_, slot) | Self::Single((_, slot)) => (Some(slot), None, None),
            Self::Pair([(_, a), (_, b)]) => (Some(a), Some(b), None),
            Self::Many(map) => (None, None, Some(map.values())),
        };
        first
            .into_iter()
            .chain(second)
            .chain(many.into_iter().flatten())
    }
}

impl std::ops::Index<&str> for Scope {
    type Output = Slot;

    fn index(&self, name: &str) -> &Slot {
        self.get(name).expect("missing lexical binding")
    }
}

impl FromIterator<(Rc<str>, Slot)> for Scope {
    fn from_iter<I: IntoIterator<Item = (Rc<str>, Slot)>>(entries: I) -> Self {
        let mut scope = Self::Empty;
        for (name, slot) in entries {
            scope.insert(name, slot);
        }
        scope
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn implicit_environment_traces_before_naming_and_keeps_cell_identity() {
        let mut scope = Scope::environment(Value::Table(0));
        assert_eq!(scope.len(), 1);
        let cell = scope["_ENV"].clone();
        assert!(scope.get_key_value("unknown").is_none());
        assert!(Rc::ptr_eq(scope.values().next().unwrap(), &cell));
        assert!(matches!(&scope, Scope::Environment(key, _) if key.get().is_none()));
        let mut saved = scope.clone();
        let key = scope.keys().next().unwrap().clone();
        scope.insert(Rc::from("x"), Rc::new(RefCell::new(Value::Nil)));
        assert_eq!(scope.len(), 2);
        let (label, stored) = scope.get_key_value("_ENV").unwrap();
        assert!(Rc::ptr_eq(label, &key));
        assert!(Rc::ptr_eq(stored, &cell));
        let replacement = Rc::new(RefCell::new(Value::Int(42)));
        saved.insert(key, replacement.clone());
        assert!(Rc::ptr_eq(&saved["_ENV"], &replacement));
        assert!(Rc::ptr_eq(&scope["_ENV"], &cell));
        saved.remove("_ENV");
        assert_eq!(saved.len(), 0);
        assert!(saved.values().next().is_none());
    }

    #[test]
    fn captured_environment_survives_promotion_and_upvalue_join() -> super::super::Result<()> {
        let mut lua = super::super::Lua::new();
        lua.run(
            br#"
            local x = 10
            local function read() return x end
            local function bump() x = x + 1 end
            local function callback(y)
                local f = function() return x + y end
                local x = 900
                collectgarbage()
                return x, f()
            end
            bump()
            local local_x, total = callback(3)
            assert(local_x == 900 and total == 14)
            local alt = assert(load('return name', 'alt', 't', {name = 41}))
            debug.upvaluejoin(alt, 1, read, 1)
            assert(debug.upvalueid(alt, 1) == debug.upvalueid(read, 1))
            debug.setupvalue(read, 1, {name = 42})
            collectgarbage()
            assert(alt() == 42)
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn lexical_index_tracks_shared_cells_through_shadowing_and_promotion() {
        let mut scope = Scope::default();
        let mut model = HashMap::new();
        for name in ["x", "x", "x", "_ENV", "x", "_ENV", "y", "z", "_ENV"] {
            let key: Rc<str> = Rc::from(name);
            let slot = Rc::new(RefCell::new(Value::Int(model.len() as i64)));
            scope.insert(key.clone(), slot.clone());
            model.insert(key.clone(), slot);
            assert_eq!(scope.len(), model.len());
            if model.len() == 1 {
                assert!(matches!(scope, Scope::Single(..)));
            } else if model.len() == 2 {
                assert!(matches!(scope, Scope::Pair(..)));
            } else {
                assert!(matches!(scope, Scope::Many(..)));
            }
            let mut copy: Scope = scope
                .explicit_entries()
                .map(|(key, slot)| (key.clone(), slot.clone()))
                .collect();
            for (name, slot) in &model {
                let (stored, current) = scope.get_key_value(name).unwrap();
                assert!(Rc::ptr_eq(name, stored));
                assert!(Rc::ptr_eq(current, slot));
                assert!(Rc::ptr_eq(&copy[name.as_ref()], slot));
            }
            copy.remove(name);
            assert!(!copy.contains_key(name));
            assert_eq!(copy.len() + 1, model.len());
            for (other, slot) in &model {
                if other.as_ref() != name {
                    assert!(Rc::ptr_eq(&copy[other.as_ref()], slot));
                }
            }
            assert!(scope.contains_key(name));
        }
    }
}
