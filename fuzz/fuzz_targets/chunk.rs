#![no_main]
#![forbid(unsafe_code)]

use libfuzzer_sys::fuzz_target;
use lunox::chunk::{DebugInfo, Proto, dump, load};

fn check_stripped(p: &Proto) {
    assert_eq!(p.debug, DebugInfo::default());
    assert!(p.source.is_none());
    for child in &p.protos {
        check_stripped(child);
    }
}

fuzz_target!(|data: &[u8]| {
    if data.len() > 65_536 {
        return;
    }
    let Ok(proto) = load(data) else {
        return;
    };
    // Canonical bytes preserve floating-point bit patterns, including NaNs,
    // and allow string sharing or ignored padding to differ from input.
    for strip in [false, true] {
        let encoded = dump(&proto, strip).expect("decoded chunk must encode");
        let decoded = load(&encoded).expect("canonical chunk must decode");
        if strip {
            check_stripped(&decoded);
        }
        assert_eq!(decoded.code, proto.code);
        assert_eq!(decoded.upvalues, proto.upvalues);
        assert_eq!(dump(&decoded, false).as_ref(), Ok(&encoded));
    }
});
