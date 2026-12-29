//! Test-only Lua 5.5 string hashing. The deterministic seed is independent
//! of the randomized hashers used for Lunox's own tables.
use super::{Result, Value};

fn string_hash(bytes: &[u8], seed: u32) -> i32 {
    let mut hash = seed ^ bytes.len() as u32;
    for &byte in bytes.iter().rev() {
        hash ^= (hash << 5)
            .wrapping_add(hash >> 2)
            .wrapping_add(u32::from(byte));
    }
    // ltests.c returns the signed C int interpretation of the hash.
    hash as i32
}

pub(super) fn hash(args: &[Value]) -> Result<Value> {
    if args.len() > 1 {
        return Err("C table bucket inspection is unavailable".into());
    }
    let [Value::Bytes(bytes)] = args else {
        return Err("string expected".into());
    };
    Ok(Value::Int(i64::from(string_hash(bytes, 0x1234_5678))))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Lua;

    #[test]
    fn fixed_seed_lua_551_vectors() {
        // Values obtained from Lua 5.5.1 lstring.c luaS_hash with fixed seeds.
        let data: Vec<u8> = (0..=255).cycle().take(1000).collect();
        for (seed, expected) in [
            (
                0,
                [
                    0,
                    198887,
                    358120,
                    -725240396,
                    -1739881837,
                    1032884814,
                    211121943,
                ],
            ),
            (
                0x1234_5678,
                [
                    305419896,
                    -283163633,
                    -283513107,
                    2142476564,
                    -1121818735,
                    30911622,
                    1644701333,
                ],
            ),
            (
                u32::MAX,
                [
                    -1,
                    -872379271,
                    -1274939605,
                    -656555280,
                    -134119296,
                    1595400456,
                    -30287949,
                ],
            ),
        ] {
            let inputs: [&[u8]; 7] = [
                b"",
                b"abc",
                b"a\0\xff",
                &data[..40],
                &data[..41],
                &data[..256],
                &data,
            ];
            assert_eq!(inputs.map(|bytes| string_hash(bytes, seed)), expected);
        }
    }

    #[test]
    fn hashes_raw_strings_in_both_execution_modes() -> Result<()> {
        let mut lua = Lua::new();
        lua.enable_test_api()?;
        lua.run(
            br#"
            local function check()
                assert(T.hash("a\0\255") == -283513107)
                for _, n in ipairs{0,10,39,40,41,1000} do
                    local s=string.rep("a",n)
                    assert(T.hash(s)==T.hash(string.sub("b"..s,2)))
                end
                assert(not pcall(T.hash,1))
                assert(not pcall(T.hash,"a",{}))
            end
            check()
            assert(load(string.dump(check)))()
        "#,
        )?;
        Ok(())
    }
}
