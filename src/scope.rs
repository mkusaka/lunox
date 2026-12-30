//! Lexical lookups and captures. A main chunk starts with just _ENV,
//! and many nested functions have zero or one upvalue. Keep that case
//! inline, promoting only when a second distinct name becomes visible.
use super::{HashMap, Rc, RefCell, Slot, Value};

#[derive(Clone, Default)]
pub(super) enum Scope {
    #[default]
    Empty,
    Single(Rc<str>, Slot),
    Many(HashMap<Rc<str>, Slot>),
}

impl Scope {
    pub(super) fn environment(value: Value) -> Self {
        Self::Single(Rc::from("_ENV"), Rc::new(RefCell::new(value)))
    }

    pub(super) fn get_key_value(&self, name: &str) -> Option<(&Rc<str>, &Slot)> {
        match self {
            Self::Empty => None,
            Self::Single(key, slot) => (key.as_ref() == name).then_some((key, slot)),
            Self::Many(map) => map.get_key_value(name),
        }
    }

    pub(super) fn get(&self, name: &str) -> Option<&Slot> {
        self.get_key_value(name).map(|(_, slot)| slot)
    }

    pub(super) fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub(super) fn insert(&mut self, name: Rc<str>, slot: Slot) {
        match self {
            Self::Empty => *self = Self::Single(name, slot),
            Self::Single(key, old) if *key == name => *old = slot,
            Self::Single(key, old) => {
                let previous = (Rc::clone(key), Rc::clone(old));
                *self = Self::Many(HashMap::from([previous, (name, slot)]));
            }
            Self::Many(map) => {
                map.insert(name, slot);
            }
        }
    }

    pub(super) fn remove(&mut self, name: &str) {
        match self {
            Self::Single(key, _) if key.as_ref() == name => *self = Self::Empty,
            Self::Many(map) => {
                map.remove(name);
            }
            _ => {}
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Single(..) => 1,
            Self::Many(map) => map.len(),
        }
    }

    fn entries(&self) -> impl Iterator<Item = (&Rc<str>, &Slot)> {
        let (single, many) = match self {
            Self::Empty => (None, None),
            Self::Single(name, slot) => (Some((name, slot)), None),
            Self::Many(map) => (None, Some(map)),
        };
        single.into_iter().chain(many.into_iter().flatten())
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &Rc<str>> {
        self.entries().map(|(key, _)| key)
    }

    pub(super) fn values(&self) -> impl Iterator<Item = &Slot> {
        self.entries().map(|(_, slot)| slot)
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
        for name in ["x", "x", "x", "_ENV", "y", "z", "_ENV"] {
            let key: Rc<str> = Rc::from(name);
            let slot = Rc::new(RefCell::new(Value::Int(model.len() as i64)));
            scope.insert(key.clone(), slot.clone());
            model.insert(key.clone(), slot);
            assert_eq!(scope.len(), model.len());
            if model.len() == 1 {
                assert!(matches!(scope, Scope::Single(..)));
            }
            let mut copy: Scope = scope
                .entries()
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
            assert!(scope.contains_key(name));
        }
    }
}
