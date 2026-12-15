// Wave E end-to-end test: f64/f32 math, u128/i128 arithmetic, const generics,
// fn pointers + free-fn values, byte-string &[u8; N] indexing, split_first_chunk,
// str::lines/chars/rfind, Option::or_else/map_or/unwrap_or_default, Result::map,
// memchr, u8::try_from, glob use Enum::*, and C99 keyword parameter escaping.

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Lit(bool),
    Eq,
    Other,
}

use Kind::*;

const HEX: &[u8; 16] = b"0123456789abcdef";

fn is_hex_char(c: char) -> bool {
    c.is_ascii_hexdigit()
}

fn apply_kind(mk: fn(bool) -> Kind, flag: bool) -> Kind {
    mk(flag)
}

fn check_default_param(default: u32) -> u32 {
    default + 1u32
}

fn narrow(value: u32) -> Result<u8, core::num::TryFromIntError> {
    let byte = u8::try_from(value)?;
    Ok(byte)
}

fn main() {
    // 1. Floats
    let a: f64 = 1.5;
    let b: f64 = 2.25;
    let sum = (a + b).floor() as i64;
    let mx = a.max(b).round() as i64;

    // 2. 128-bit arithmetic (same 128-bit fold as blaze-phf!)
    let wide: u128 = (0x1234_5678_9abc_def0_u64 as u128) * (0xf135_7aea_2e62_a9c5_u64 as u128);
    let folded: u64 = (wide as u64) ^ ((wide >> 64) as u64);

    // 3. &[u8; 16] byte-string indexing + split_first_chunk::<4>
    let d10 = HEX[10];
    let raw = b"abcdefgh";
    let mut chunk_sum: u32 = 0;
    if let Some((first4, tail)) = raw.split_first_chunk::<4>() {
        chunk_sum = (u32::from_le_bytes(*first4) & 0xff) + (tail.len() as u32);
    }

    // 4. Function pointer from non-capturing closure + glob use Enum::* (including Eq!)
    let k1 = apply_kind(|t| Lit(t), true);
    let k2 = Eq;
    let make_kind = |t: bool| Lit(t);
    let k3 = apply_kind(make_kind, false);
    let k4 = make_kind(true);
    let kind_ok = (k1 == Lit(true)) && (k2 == Kind::Eq) && (k3 == Lit(false)) && (k4 == Lit(true));

    // 5. str::lines + Option::unwrap_or_default + rfind + map_or + or_else + chars().all(fn)
    let text = "first line\nsecond line\nthird";
    let first_len = text.lines().next().unwrap_or_default().len();
    let last_nl = text.rfind("\n").map_or(0, |i| i + 1);
    let or_val = text.find("zzz").or_else(|| text.find("second")).unwrap_or(99);
    let all_hex = "deadBEEF".chars().all(is_hex_char);

    // 6. Result::map + u8::try_from + memchr
    let r_ok = u8::try_from(42u32).map(|v| v + 1u8).is_ok();
    let err: core::num::TryFromIntError = u8::try_from(300u32).err().unwrap();
    let r_err = narrow(256u32).err().unwrap() == err.clone();
    assert!(r_err);
    assert_eq!(narrow(255u32).unwrap(), 255u8);
    assert_eq!(format!("{} {:?}", err, err).as_str(), "out of range integral type conversion attempted TryFromIntError(())");
    let nl_pos = memchr::memchr(b'\n', text.as_bytes()).unwrap_or(0);

    println!("float={} {}", sum, mx);
    println!("u128={}", folded);
    println!("hex={} chunk={} kind={}", d10 as u64, chunk_sum as u64, kind_ok);
    println!("str={} {} {} {}", first_len, last_nl, or_val, all_hex);
    println!("misc={} {} {} {}", r_ok, r_err, nl_pos, check_default_param(41u32) as u64);
}
