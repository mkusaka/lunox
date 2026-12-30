use super::{Key, Value, storage::Table};

// Classify raw binary64 bits independently of fract() and the range
// conversion. Subnormal values are non-integral except for signed zero.
#[kani::proof]
fn binary64_key_domains() {
    let raw = kani::any::<u64>();
    let n = f64::from_bits(raw);
    let exponent = (raw >> 52) & 0x7ff;
    let fraction = raw & ((1u64 << 52) - 1);
    let nan = exponent == 0x7ff && fraction != 0;
    let integer = (raw << 1) == 0
        || raw == 0xc3e0_0000_0000_0000
        || ((1023..1086).contains(&exponent)
            && (exponent >= 1075 || fraction & ((1u64 << (1075 - exponent)) - 1) == 0));
    let key = Key::new(Value::Float(n));
    match Key::cursor(Value::Float(n)) {
        Some(Key::Float(bits)) => assert!(!nan && !integer && bits == raw),
        None => assert!(nan || integer),
        _ => unreachable!(),
    }
    assert_eq!(key.is_none(), nan);
    assert_eq!(matches!(key, Some(Key::Int(_))), integer);
    match key {
        Some(Key::Int(i)) => {
            // A float round trip alone cannot distinguish adjacent
            // integers above 2^53. Recover the exact unsigned magnitude.
            let significand = fraction | (1u64 << 52);
            let magnitude = if raw << 1 == 0 {
                0
            } else if exponent >= 1075 {
                significand << (exponent - 1075)
            } else {
                significand >> (1075 - exponent)
            };
            assert!(i.unsigned_abs() == magnitude);
            assert!((i < 0) == (raw >> 63 != 0 && magnitude != 0));
            assert!(matches!(Key::cursor(Value::Int(i)), Some(Key::Int(v)) if i == v));
        }
        Some(Key::Float(bits)) => assert!(bits == raw),
        None => assert!(nan),
        _ => unreachable!(),
    }
}

// Link the actual normalization to the actual table routing. The
// mathematical classifier recovers the offset from the raw bits
// without using the Key returned by the implementation.
#[kani::proof]
fn normalized_numeric_keys_select_their_physical_offset() {
    fn expected_offset(integer: i128) -> Option<usize> {
        if integer >= 1 && integer <= usize::MAX as i128 {
            Some((integer - 1) as usize)
        } else {
            None
        }
    }

    let signed = kani::any::<i64>();
    let stored = Key::new(Value::Int(signed)).unwrap();
    assert_eq!(
        Table::key_proof_offset(&stored),
        expected_offset(signed as i128)
    );

    let bits = kani::any::<u64>();
    let exponent = (bits >> 52) & 0x7ff;
    let fraction = bits & ((1u64 << 52) - 1);
    // Only positive, exact integers from 1 through i64::MAX can route
    // to array slots. In particular, neither signed zero nor 2^63 fits.
    let expected = if bits >> 63 == 0 && (1023..1086).contains(&exponent) {
        let significand = (1u64 << 52) | fraction;
        if exponent >= 1075 {
            expected_offset((significand << (exponent - 1075)) as i128)
        } else {
            let shift = 1075 - exponent;
            if fraction & ((1u64 << shift) - 1) == 0 {
                expected_offset((significand >> shift) as i128)
            } else {
                None
            }
        }
    } else {
        None
    };
    let offset = Key::new(Value::Float(f64::from_bits(bits)))
        .as_ref()
        .and_then(Table::key_proof_offset);
    assert_eq!(offset, expected);
}

// References with the same numeric identifier in separate namespaces
// must remain distinct. Exercise both directions of the actual adapter.
#[kani::proof]
#[kani::unwind(8)]
fn nonnumeric_keys_keep_their_namespace() {
    macro_rules! roundtrip {
        ($variant:ident, $payload:ident) => {{
            let Some(key @ Key::$variant(stored)) = Key::new(Value::$variant($payload)) else {
                unreachable!()
            };
            assert!(stored == $payload);
            assert!(matches!(key.value(), Value::$variant(out) if out == $payload));
        }};
    }
    let id = kani::any::<usize>();
    let light = kani::any::<u64>();
    let flag = kani::any::<bool>();
    let native = if flag { "print" } else { "next" };
    assert!(Key::new(Value::Nil).is_none());
    roundtrip!(Table, id);
    roundtrip!(Userdata, id);
    roundtrip!(Function, id);
    roundtrip!(Thread, id);
    roundtrip!(Bool, flag);
    roundtrip!(UpvalueId, light);
    roundtrip!(Native, native);
}

// Compare read-only borrowed names with owned keys, including empty
// names, embedded NUL, invalid UTF-8 and arbitrary length mismatches
// within the four-byte bound.
#[kani::proof]
#[kani::unwind(8)]
fn borrowed_names_use_byte_equality() {
    use super::byte_key::ByteKey;
    use std::rc::Rc;

    let left = kani::any::<[u8; 4]>();
    let right = kani::any::<[u8; 4]>();
    let n = kani::any::<usize>();
    let m = kani::any::<usize>();
    kani::assume(n <= 4 && m <= 4);
    let view = ByteKey::Borrowed(&left[..n]);
    let stored = ByteKey::Shared(Rc::new(right[..m].to_vec()));
    let mut equal = n == m;
    for i in 0..n {
        equal &= left[i] == right[i];
    }
    assert!((view == stored) == equal);
    assert!(view.as_slice() == &left[..n]);
    assert!(stored.as_slice() == &right[..m]);
}

// Record complete Hasher::write boundaries as well as payloads. Equality
// of finish() alone could hide a different hash input.
#[kani::proof]
#[kani::unwind(10)]
fn borrowed_hash_input_matches_owned() {
    use super::{KeyRef, byte_key::ByteKey};
    use std::hash::{Hash, Hasher};

    #[derive(Default)]
    struct Input {
        stream: [u8; 32],
        end: usize,
    }

    impl Hasher for Input {
        fn write(&mut self, bytes: &[u8]) {
            let start = self.end + 1;
            let end = start + bytes.len();
            assert!(end <= self.stream.len());
            self.stream[self.end] = bytes.len() as u8;
            self.stream[start..end].copy_from_slice(bytes);
            self.end = end;
        }

        fn finish(&self) -> u64 {
            self.end as u64
        }
    }

    let name = kani::any::<[u8; 4]>();
    let len = kani::any::<usize>();
    kani::assume(len <= name.len());
    let borrowed = KeyRef::Bytes(ByteKey::Borrowed(&name[..len]));
    let shared = Key::bytes(name[..len].to_vec());
    let mut probe = Input::default();
    let mut stored = Input::default();
    borrowed.hash(&mut probe);
    shared.hash(&mut stored);
    assert!(stored.end > len);
    assert!(probe.end == stored.end);
    let i = usize::from(kani::any::<u8>());
    if i < stored.end {
        assert!(probe.stream[i] == stored.stream[i]);
    }
}
