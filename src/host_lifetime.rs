//! Only integer handles cross the C channel. Positive IDs identify
//! userdata, negative IDs external strings, zero is never a release.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Handle(i64);

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Userdata,
    External,
}

pub(super) fn internalize_key(length: usize) -> bool {
    length <= 40
}

pub(super) fn external_bytes(owned: bool) -> u128 {
    if owned { 48 } else { 32 }
}

impl Handle {
    pub(super) fn new(id: i64) -> Option<Self> {
        (id > 0).then_some(Self(id))
    }

    pub(super) fn wire(self, kind: Kind) -> i64 {
        match kind {
            Kind::Userdata => self.0,
            Kind::External => -self.0,
        }
    }

    // Called by Vec::retain after sweep. A weak reference whose strong
    // count reached zero cannot acquire another owner. Remove it in the
    // same pass that queues its single release notification.
    pub(super) fn retain_external(self, strong: usize, notify: impl FnOnce(i64)) -> bool {
        if strong == 0 {
            notify(self.wire(Kind::External));
            false
        } else {
            true
        }
    }
}

#[cfg(kani)]
#[kani::proof]
fn lifetime_handles_are_disjoint_and_reversible() {
    let raw = kani::any::<i64>();
    let Some(id) = Handle::new(raw) else {
        assert!(raw <= 0);
        return;
    };
    let object = id.wire(Kind::Userdata);
    let external = id.wire(Kind::External);
    // The client uses one-based object indices and negates external IDs.
    assert!(object > 0 && external < 0 && external != i64::MIN);
    assert_eq!(object - 1, raw - 1);
    assert_eq!(-external, raw);
    let other = kani::any::<i64>();
    if let Some(second) = Handle::new(other) {
        assert_ne!(external, second.wire(Kind::Userdata));
        assert_eq!(external == second.wire(Kind::External), raw == other);
    }
}

#[cfg(kani)]
#[kani::proof]
fn external_sweep_retains_exactly_unreleased_owners() {
    let raw = kani::any::<i64>();
    kani::assume(raw > 0);
    let id = Handle::new(raw).unwrap();
    let first = kani::any::<usize>();
    let second = kani::any::<usize>();
    let mut releases = 0_u8;
    let mut notify = |wire| {
        assert_eq!(wire, -raw);
        releases += 1;
    };
    let retained =
        id.retain_external(first, &mut notify) && id.retain_external(second, &mut notify);
    assert_eq!(retained, first != 0 && second != 0);
    assert_eq!(releases, u8::from(!retained));
}

#[test]
fn handles_survive_repeated_sweeps_until_last_reference() {
    for raw in [i64::MIN, -1, 0] {
        assert!(Handle::new(raw).is_none());
    }
    let mut owners = vec![Handle::new(1).unwrap(), Handle::new(i64::MAX).unwrap()];
    let mut releases = vec![];
    for strong in [usize::MAX, 2, 1, 0, 0] {
        owners.retain(|id| id.retain_external(strong, |wire| releases.push(wire)));
        assert_eq!(owners.len(), if strong == 0 { 0 } else { 2 });
    }
    assert_eq!(releases, [-1, -i64::MAX]);
    assert_eq!(
        Handle::new(i64::MAX).unwrap().wire(Kind::Userdata),
        i64::MAX
    );
}

#[cfg(kani)]
#[kani::proof]
fn external_key_only_reference_survives_exactly_for_long_strings() {
    let len = kani::any::<usize>();
    let owned = kani::any::<bool>();
    let others = kani::any::<usize>();
    let live = others.saturating_add(usize::from(!internalize_key(len)));
    let id = Handle::new(1).unwrap();
    let mut released = 0;
    let retained = id.retain_external(live, |_| released += external_bytes(owned));
    assert_eq!(retained, others != 0 || len >= 41);
    assert_eq!(released != 0, !retained);
    assert_eq!(external_bytes(owned), 32 + 16 * u128::from(owned));
}

#[test]
fn external_key_ownership_at_the_short_string_limit() {
    for size in [0, 1, 39, 40, 41, usize::MAX] {
        assert_eq!(internalize_key(size), size < 41);
    }
    assert_eq!((external_bytes(false), external_bytes(true)), (32, 48));
}
