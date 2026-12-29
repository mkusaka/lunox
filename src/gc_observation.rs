//! Generation transitions attached to actual traces and stores. Enabled
//! for diagnostics only. Minor cycles still rescan the tenured generation.
use super::{BTreeMap, BTreeSet, Key, Object, Value};
use Object::Table;

#[derive(Clone, Copy, PartialEq)]
enum Age {
    Survival,
    Old0,
    Old1,
    Old,
    Touched1,
    Touched2,
}
use Age::*;

#[derive(Default)]
pub(super) struct Observations {
    ages: BTreeMap<Object, Age>,
    marked: BTreeSet<Object>,
    gray: BTreeSet<Object>,
    phase: Option<&'static str>,
}

impl Observations {
    pub(super) fn phase(&self) -> &'static str {
        self.phase.unwrap_or("pause")
    }
    pub(super) fn begin(&mut self) {
        self.phase = Some("propagate");
        self.marked.clear();
        self.gray.clear()
    }
    pub(super) fn pause_before_atomic(&mut self, marked: BTreeSet<Object>) {
        self.phase = Some("enteratomic");
        self.marked = marked;
        self.gray.clear();
    }
    pub(super) fn reset(&mut self) {
        self.phase = None;
    }
    pub(super) fn before_sweep(&mut self) {
        self.phase = Some("sweepallgc")
    }
    pub(super) fn finish(&mut self, marked: &BTreeSet<Object>, full: bool, generational: bool) {
        let sweeping = self.phase == Some("sweepallgc");
        if !sweeping {
            self.phase = None
        };
        self.gray.clear();
        self.ages.retain(|obj, _| marked.contains(obj));
        if generational {
            for &obj in marked {
                let next = if full {
                    Old
                } else {
                    match self.ages.get(&obj) {
                        None => Survival,
                        Some(Survival | Old0) => Old1,
                        Some(Touched1) => Touched2,
                        Some(Touched2 | Old1 | Old) => Old,
                    }
                };
                self.ages.insert(obj, next);
            }
            self.marked.clone_from(marked)
        } else {
            self.ages.clear();
            if sweeping {
                self.marked.clone_from(marked)
            } else {
                self.marked.clear()
            }
        }
    }
    pub(super) fn age(&self, v: &Value) -> &'static str {
        let Some(obj) = Object::from_value(v) else {
            return "no collectable";
        };
        match self.ages.get(&obj) {
            None => "new",
            Some(Old0) => "old0",
            Some(Old1) => "old1",
            Some(Old) => "old",
            Some(Survival) => "survival",
            Some(Touched1) => "touched1",
            Some(Touched2) => "touched2",
        }
    }
    pub(super) fn color(&self, v: &Value) -> &'static str {
        match Object::from_value(v) {
            None => "no collectable",
            Some(o) if self.gray.contains(&o) => "gray",
            Some(o) if self.marked.contains(&o) => "black",
            _ => "white",
        }
    }
    pub(super) fn store(&mut self, id: usize, key: &Key, v: &Value) {
        let parent = Table(id);
        if !self.marked.contains(&parent) {
            return;
        }
        if Object::from_key(key)
            .into_iter()
            .chain(Object::from_value(v))
            .any(|o| !self.marked.contains(&o))
        {
            self.gray.insert(parent);
            if matches!(self.ages.get(&parent), Some(Old | Old1 | Touched2)) {
                self.ages.insert(parent, Touched1);
            }
        }
    }
    pub(super) fn metatable(&mut self, id: usize, mt: usize) {
        if self.marked.contains(&Table(id)) && self.marked.insert(Table(mt)) {
            self.gray.insert(Table(mt));
            if matches!(self.ages.get(&Table(id)), Some(Old | Old1 | Touched2)) {
                self.ages.insert(Table(mt), Old0);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Lua, apply, encode};
    #[test]
    fn parameter_encoding_matches_c_boundaries() {
        for (p, e, v) in [
            (0, 0, 0),
            (1, 2, 1),
            (12, 16, 12),
            (13, 17, 13),
            (24, 31, 24),
            (25, 32, 25),
            (99, 63, 96),
            (100, 64, 100),
            (101, 64, 100),
            (500, 100, 500),
            (396_799, 254, 384_000),
            (396_800, 255, 396_800),
            (u32::MAX, 255, 396_800),
        ] {
            assert_eq!(encode(p), e);
            assert_eq!(apply(e, 100), v);
        }
        assert_eq!(apply(48, i64::MAX), 4_611_686_018_427_387_888);
        assert_eq!(apply(64, i64::MAX), i64::MAX);
        let mut previous = 0;
        for p in 0..=396_800 {
            let code = encode(p);
            assert!(code >= previous);
            previous = code;
            assert!((apply(code, 100) as u32).abs_diff(p) <= p / 10 + 1);
        }
    }
    #[test]
    fn trace_observes_stores_and_does_not_clear_weak_values_before_atomic() -> Result<(), String> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            collectgarbage("generational")
            local t={}
            collectgarbage()
            assert(T.gcage(t)=="old")
            t[1]={}
            assert(T.gccolor(t)=="gray" and T.gcage(t)=="touched1")
            collectgarbage("step")
            assert(T.gccolor(t)=="black" and T.gcage(t[1])=="survival")
            collectgarbage("step")
            assert(T.gcage(t)=="old" and T.gcage(t[1])=="old1")
            local weak=setmetatable({},{__mode='v'})
            collectgarbage("stop")
            weak[1]={}
            T.gcstate("enteratomic")
            assert(T.gcstate()=="enteratomic" and T.gccolor(weak[1])=="white")
            t[1]=weak[1]
            assert(T.gccolor(t)=="gray")
            T.gcstate("pause")
            assert(t[1]~=nil and weak[1]==t[1])
            t[1]=nil
            collectgarbage()
            assert(weak[1]==nil)
        "#,
        )?;
        Ok(())
    }
}
