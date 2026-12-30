//! Self-checking scripts shared with the Lua 5.5.1 reference interpreter.
use lunox::Lua;

fn check(program: &str) -> Result<(), String> {
    let mut lua = Lua::new();
    lua.run(program.as_bytes())?;
    Ok(())
}

#[test]
fn format_bytes_flags_and_literals() -> Result<(), String> {
    check(
        r#"
        local fmt = string.format
        assert(fmt("%% %04d %#x %#o", -1, 255, 9) == "% -001 0xff 011")
        assert(fmt("%-5.2s|%+6.2f", "bytes", 2.5) == "by   | +2.50")
        assert(fmt("%c%s", 255, "a\0b") == "\255a\0b")
        assert(fmt("%u", -1) == "18446744073709551615")
        assert(fmt("%.3e %.3g", 12.5, 12345) == "1.250e+01 1.23e+04")
        assert(fmt("%q", math.mininteger) == "0x8000000000000000")
        assert(fmt("%q", "a\0009") == '"a\\0009"')
        assert(not pcall(fmt, "%q", {}))
        assert(not pcall(fmt, "%4s", "a\0b"))
        assert(not pcall(fmt, "%100s", "a"))
    "#,
    )
}

#[test]
fn hexadecimal_literals_round_trip_through_both_parsers() -> Result<(), String> {
    check(
        r#"
        local function bits(x)
            assert(math.type(x) == "float")
            return string.pack(">d", x)
        end
        local function check(form, input, expected)
            local text = string.format(form, input)
            local literal = assert(load("return " .. text))()
            assert(bits(literal) == bits(expected))
            assert(bits(tonumber(text)) == bits(expected))
        end
        for _, sign in ipairs{1, -1} do
            for _, x in ipairs{0., 0x1p-1074, 0x0.fffffffffffffp-1022,
                                0x1p-1022, 0x1.fffffffffffffp1023} do
                local value = sign * x
                check("%q", value, value)
                check("%a", value, value)
                check("%#.13A", value, value)
                check("%.99a", value, value)
            end
            check("%#.0A", sign * 0x1p-1023, sign * 0.)
            check("%.0a", sign * 0x0.8000000000001p-1022, sign * 0x1p-1022)
            check("%.0a", sign * 1.5, sign * 2.)
            check("%.0A", sign * 0x1.fffffffffffffp1023, sign * math.huge)
            check("%q", sign * math.huge, sign * math.huge)
        end
    "#,
    )
}

#[test]
fn pack_alignment_offsets_and_byte_order() -> Result<(), String> {
    check(
        r#"
        local f = "<!4BXi4I2>i2c3"
        local x = string.pack(f, 7, 258, -2, "xy")
        assert(string.packsize(f) == 11)
        assert(x == "\7\0\0\0\2\1\255\254xy\0")
        local a,b,c,d,n = string.unpack(f, x)
        assert(a == 7 and b == 258 and c == -2 and d == "xy\0" and n == #x+1)
        local s = string.pack("<s1z", "a\0b", "end")
        local left,right,nextidx = string.unpack("<s1z", "prefix"..s, -#s)
        assert(left == "a\0b" and right == "end" and nextidx == #s+7)
        assert(not pcall(string.packsize, "s4"))
        assert(not pcall(string.pack, "z", "x\0y"))
        assert(not pcall(string.pack, "i1", 128))
        assert(not pcall(string.unpack, "I2", "a"))
    "#,
    )
}

#[test]
fn seeded_random_projection_and_replay() -> Result<(), String> {
    check(
        r#"
        local a,b = math.randomseed(42)
        assert(a == 42 and b == 0)
        assert(math.random() == 0.9308121780395682)
        assert(math.random(0) == 8333941968102511665)
        assert(math.random(10) == 6)
        assert(math.random(0) == -7059243630996204619)
        local x,y = math.randomseed(-1, 17)
        local full = math.random(math.mininteger, math.maxinteger)
        local one = math.random(-9, -9)
        assert(one == -9)
        math.randomseed(x,y)
        assert(full == math.random(math.mininteger, math.maxinteger))
        assert(not pcall(math.random, 2, 1))
    "#,
    )
}

#[test]
fn pattern_backtracking_captures_and_empty_matches() -> Result<(), String> {
    check(
        r#"
        local a,b,word = string.find("4apple!", "%f[%a](%a+)%f[%A]")
        assert(a == 2 and b == 6 and word == "apple")
        assert(string.match("xx(ab(cd)e)yy", "%b()") == "(ab(cd)e)")
        assert(string.match("abab", "^(%a+)%1$") == "ab")
        assert(string.match("a\0b", "a(%z)b") == "\0")
        local first,last = string.match("axbxc", "()a.-x()")
        assert(first == 1 and last == 3)
        local out,n = string.gsub("123", "", ".")
        assert(out == ".1.2.3." and n == 4)
        local swapped,count = string.gsub("abc:42 def:93", "(%a+):(%d+)", "%2/%1", 1)
        assert(swapped == "42/abc def:93" and count == 1)
        assert(not pcall(string.match, "x", "["))
        assert(not pcall(string.match, "x", "%1"))
    "#,
    )
}

#[test]
fn utf8_iterator_positions_and_validation() -> Result<(), String> {
    check(
        r#"
        local s = utf8.char(65, 233, 65536, 0)
        local seen = ""
        for pos,code in utf8.codes(s) do
            seen = seen .. pos .. ":" .. code .. ";"
        end
        assert(seen == "1:65;2:233;4:65536;8:0;")
        assert(string.match(s, utf8.charpattern, 2) == utf8.char(233))
        assert(not pcall(utf8.codes, "\128"))
        local bad,bytes,start = utf8.codes("a\128")
        assert(not pcall(bad, bytes, start))
        local extended = utf8.char(0x110000)
        local strict = utf8.codes(extended)
        assert(not pcall(strict, extended, 0))
        local lax = utf8.codes(extended, true)
        local index,code = lax(extended, 0)
        assert(index == 1 and code == 0x110000)
        assert(select('#', lax(extended, index)) == 0)
    "#,
    )
}

#[test]
fn repeat_empty_and_partial_periods() -> Result<(), String> {
    check(
        r#"
        for _,s in ipairs{"","a","abc","\0x"} do
          for _,sep in ipairs{"","/","\0::"} do
            for n=-1,35 do
              local parts={}
              for i=1,n do parts[i]=s end
              assert(string.rep(s,n,sep)==table.concat(parts,sep))
            end
          end
        end
        assert(string.rep("",math.maxinteger)=="")
        assert(not pcall(string.rep,"abc",math.maxinteger))
    "#,
    )
}
