//! The evaluator's suite: each case is Rust text lowered, checked and evaluated through the
//! driver's own pipeline (`fixture`), and states the rule of the Reference it holds the
//! evaluator to. Refused cases name their refusal. Then the property (the evaluator equals
//! direct computation) and three planted-bug controls (rule 23).

use alloc::string::String;
use alloc::vec::Vec as AllocVec;

use blaze_sim::{Broke, Config, Tape, control};
use blaze_typeck::{ItemKey, PNode, PortableTys};

use crate::fixture::{World, int_of};
use crate::machine::{Answer, Codes, Plant, discriminant_with_plant, int_binop, mask, sext, value_of_planted};
use crate::record::DataTarget;
use crate::{ConstError, Intrinsic, Layouts, Limits, Op, PanicPart, Refusal, eval_discriminant};

mod byte_intrinsics;
mod closure_fn_ptr;
mod const_try_and_requires;
mod dst_tail;
mod fn_fact;
mod needs_drop;
mod read_via_copy;
mod records_unions;
mod transmute_unchecked;
mod type_id;
mod ub_checks;
mod wide_floats;

/// A world with the intrinsics and the panic entry core's code reaches.
fn world() -> World {
    let mut w = World::new();
    let fx = &mut w.fx;
    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let usize_ = fx.usize();
    let b = fx.ty(PNode::Bool);
    let pair = fx.tuple(&[p0, b]);
    w.intrinsic("size_of", 1, &[], usize_, Intrinsic::SizeOf);
    w.intrinsic("align_of", 1, &[], usize_, Intrinsic::AlignOf);
    w.intrinsic("transmute", 2, &[p0], p1, Intrinsic::Transmute);
    w.intrinsic("wrapping_add", 1, &[p0, p0], p0, Intrinsic::WrappingAdd);
    w.intrinsic("wrapping_sub", 1, &[p0, p0], p0, Intrinsic::WrappingSub);
    w.intrinsic("wrapping_mul", 1, &[p0, p0], p0, Intrinsic::WrappingMul);
    w.intrinsic("add_with_overflow", 1, &[p0, p0], pair, Intrinsic::AddWithOverflow);
    w.intrinsic("rotate_left", 1, &[p0, p0], p0, Intrinsic::RotateLeft);
    w.intrinsic("ctpop", 1, &[p0], p0, Intrinsic::Ctpop);
    w.intrinsic("ctlz", 1, &[p0], p0, Intrinsic::Ctlz);
    w.intrinsic("ctlz_nonzero", 1, &[p0], p0, Intrinsic::CtlzNonzero);
    w.intrinsic("cttz_nonzero", 1, &[p0], p0, Intrinsic::CttzNonzero);
    w.intrinsic("bswap", 1, &[p0], p0, Intrinsic::Bswap);
    w.intrinsic("saturating_sub", 1, &[p0, p0], p0, Intrinsic::SaturatingSub);
    w.panic_fn("panic_display", "&str");
    w
}

/// `const C: TY = BODY;` alone in the prelude world: its value as an integer, or the refusal.
fn int(ty: &str, body: &str) -> Result<u128, String> {
    let mut w = world();
    w.konst("C", ty, body);
    w.assert_build();
    eval_int(&mut w, "C")
}

fn eval_int(w: &mut World, name: &str) -> Result<u128, String> {
    w.eval(name).map_err(|e| e.refusal).and_then(int_of).map_err(|e| alloc::format!("{e:?}"))
}

#[test]
fn fixture_integer_width_is_checked() -> Result<(), ConstError<'static>> {
    let mut w = world();
    w.konst("FULL", "[u8; 16]", "[255u8; 16]");
    w.konst("WIDE", "[u8; 17]", "[255u8; 17]");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "FULL"), Ok(u128::MAX));
    assert!(matches!(int_of(w.eval("WIDE")?), Err(Refusal::Malformed { .. })));
    Ok(())
}

fn eval_refusal(w: &mut World, name: &str) -> Result<ConstError<'static>, String> {
    match w.eval(name) {
        Err(e) => Ok(e),
        Ok(r) => Err(alloc::format!("expected a refusal for {name}, got {r:?}")),
    }
}

fn refusal(w: &mut World, name: &str) -> String {
    match eval_refusal(w, name) {
        Ok(e) => alloc::format!("{:?}", e.refusal),
        Err(message) => panic!("{message}"),
    }
}

fn refused(ty: &str, body: &str) -> String {
    match int(ty, body) {
        Ok(v) => panic!("`{body}` evaluated to {v:#x}, a refusal was expected"),
        Err(e) => e,
    }
}

const INTS: [(&str, u32, bool); 12] = [
    ("i8", 8, true),
    ("i16", 16, true),
    ("i32", 32, true),
    ("i64", 64, true),
    ("i128", 128, true),
    ("isize", 64, true),
    ("u8", 8, false),
    ("u16", 16, false),
    ("u32", 32, false),
    ("u64", 64, false),
    ("u128", 128, false),
    ("usize", 64, false),
];

fn max_text(bits: u32, signed: bool) -> String {
    if signed { alloc::format!("{}", (1u128 << (bits - 1)) - 1) } else { alloc::format!("{}", mask(u128::MAX, bits)) }
}

/// The Reference, "Arithmetic and Logical Binary Operators" and "Overflow": integer
/// arithmetic at every width gives the mathematical result when it fits, and in a constant
/// context overflow is an error (rustc's `arithmetic_overflow`, deny-by-default, is a hard
/// error in const evaluation).
#[test]
fn arithmetic_at_every_width() {
    for (ty, bits, signed) in INTS {
        let max = max_text(bits, signed);
        assert_eq!(int(ty, &alloc::format!("{max} - 1 + 1")), Ok(mask(u128::MAX, if signed { bits - 1 } else { bits })), "{ty}: MAX - 1 + 1");
        assert_eq!(int(ty, "7 * 6 - 2 / 2 % 5"), Ok(41), "{ty}: precedence");
        assert_eq!(refused(ty, &alloc::format!("{max} + 1")), alloc::format!("{:?}", Refusal::Overflow { op: Op::Add }), "{ty}: MAX + 1");
        assert_eq!(refused(ty, &alloc::format!("{max} * 2")), alloc::format!("{:?}", Refusal::Overflow { op: Op::Mul }), "{ty}: MAX * 2");
        if signed {
            let min = alloc::format!("(-{max} - 1)");
            let want = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
            assert_eq!(int(ty, &min).map(|v| sext(v, bits)), Ok(want), "{ty}: MIN");
            assert_eq!(refused(ty, &alloc::format!("{min} - 1")), alloc::format!("{:?}", Refusal::Overflow { op: Op::Sub }), "{ty}: MIN - 1");
            assert_eq!(refused(ty, &alloc::format!("{min} / -1")), alloc::format!("{:?}", Refusal::Overflow { op: Op::Div }), "{ty}: MIN / -1");
            assert_eq!(refused(ty, &alloc::format!("{min} % -1")), alloc::format!("{:?}", Refusal::Overflow { op: Op::Rem }), "{ty}: MIN % -1");
            assert_eq!(int(ty, "-7 / 2").map(|v| sext(v, bits)), Ok(-3), "{ty}: division truncates toward zero");
            assert_eq!(int(ty, "-7 % 2").map(|v| sext(v, bits)), Ok(-1), "{ty}: the remainder has the dividend's sign");
        } else {
            assert_eq!(refused(ty, "0 - 1"), alloc::format!("{:?}", Refusal::Overflow { op: Op::Sub }), "{ty}: 0 - 1");
        }
    }
}

/// The Reference, "Literal expressions": `-128i8` is the negation of a literal that does not
/// fit `i8` by itself, accepted (the `overflowing_literals` lint looks through the minus);
/// negating the minimum held in a constant overflows (`Overflow { op: Neg }`).
#[test]
fn negation() {
    assert_eq!(int("i8", "-128").map(|v| sext(v, 8)), Ok(-128));
    let mut w = world();
    w.konst("M", "i8", "-128");
    w.konst("C", "i8", "-M");
    w.assert_build();
    assert_eq!(refusal(&mut w, "C"), alloc::format!("{:?}", Refusal::Overflow { op: Op::Neg }));
}

/// core's `wrapping_*`, `*_with_overflow`, `rotate_left`, `ctpop`, `bswap` and
/// `saturating_sub` intrinsics: the wrapping operations are defined modulo 2^N, never an error.
#[test]
fn wrapping_and_bit_operations() {
    assert_eq!(int("u8", "wrapping_add(250u8, 10u8)"), Ok(4));
    assert_eq!(int("i8", "wrapping_sub(-128i8, 1i8)").map(|v| sext(v, 8)), Ok(127));
    assert_eq!(int("u16", "wrapping_mul(300u16, 300u16)"), Ok(u128::from(300u32 * 300 % 65536)));
    assert_eq!(int("u32", "rotate_left(0x8000_0001u32, 4u32)"), Ok(0x18));
    assert_eq!(int("u64", "ctpop(0xF0F0u64)"), Ok(8));
    assert_eq!(int("u32", "bswap(0x1122_3344u32)"), Ok(0x4433_2211));
    assert_eq!(int("u8", "saturating_sub(3u8, 10u8)"), Ok(0));
    assert_eq!(int("bool", "add_with_overflow(255u8, 1u8).1"), Ok(1));
    assert_eq!(int("u8", "add_with_overflow(255u8, 2u8).0"), Ok(1));
    assert_eq!(int("u32", "0xF0u32 & 0x3C | 0x01 ^ 0x03"), Ok(0x32));
}

/// The pinned core (intrinsics/mod.rs): `ctlz_nonzero` and `cttz_nonzero` count as `ctlz`
/// and `cttz` do (its examples: `ctlz_nonzero(0b0001_1100_u8)` is 3, `cttz_nonzero(0b0011_1000_u8)`
/// is 3), and on 0 are undefined, which a constant refuses ("`{name}` called on 0", rustc's
/// interpret/intrinsics.rs). The control: `ctlz(0)` is defined, the width. Before (tempo
/// t1935d, ruint's `LowerHex`): "ctlz_nonzero is not evaluated yet".
#[test]
fn nonzero_bit_counts() {
    assert_eq!(int("u8", "ctlz_nonzero(0b0001_1100u8)"), Ok(3));
    assert_eq!(int("u8", "cttz_nonzero(0b0011_1000u8)"), Ok(3));
    assert_eq!(int("u64", "ctlz_nonzero(1u64)"), Ok(63));
    assert_eq!(int("u128", "cttz_nonzero(1u128 << 100)"), Ok(100));
    assert_eq!(refused("u32", "ctlz_nonzero(0u32)"), alloc::format!("{:?}", Refusal::NonzeroOnZero { name: "ctlz_nonzero" }));
    assert_eq!(refused("u16", "cttz_nonzero(0u16)"), alloc::format!("{:?}", Refusal::NonzeroOnZero { name: "cttz_nonzero" }));
    assert_eq!(int("u32", "ctlz(0u32)"), Ok(32));
}

/// The Reference, "Arithmetic and Logical Binary Operators": a shift by the width or more,
/// or by a negative amount, overflows; division and remainder by zero are errors.
#[test]
fn shifts_and_division_by_zero() {
    assert_eq!(int("u32", "1u32 << 31"), Ok(1 << 31));
    assert_eq!(refused("u32", "1u32 << 32"), alloc::format!("{:?}", Refusal::ShiftTooFar { amount: 32, bits: 32 }));
    assert_eq!(refused("i64", "1i64 >> -1i32"), alloc::format!("{:?}", Refusal::ShiftTooFar { amount: -1, bits: 64 }));
    assert_eq!(int("i16", "-16i16 >> 2").map(|v| sext(v, 16)), Ok(-4), "`>>` of a signed integer is arithmetic");
    assert_eq!(refused("u8", "1u8 / 0"), alloc::format!("{:?}", Refusal::DivByZero));
    assert_eq!(refused("i32", "5i32 % 0"), alloc::format!("{:?}", Refusal::RemByZero));
}

/// The pinned core's `HALF_USIZE` (library/core/src/num/niche_types.rs:113 "const HALF_USIZE:
/// usize = usize::MAX >> 1;", the range end of :129 "pub struct UsizeNoHighBit(usize is
/// 0..=HALF_USIZE);") over `usize::MAX` (library/core/src/num/uint_macros.rs, in `impl usize`:
/// "pub const MAX: Self = !0;"). The derivation on a 64-bit target: `0` at `usize` is 64 zero
/// bits; `!` on an integer is bitwise NOT (the Reference, "Negation operators"), so `!0` is 64
/// one bits = 2^64 - 1 = 18446744073709551615; `>>` on an unsigned integer is a logical shift
/// (the Reference, "Arithmetic and Logical Binary Operators"), so `>> 1` is 2^63 - 1 =
/// 9223372036854775807; `HALF_USIZE - 1` (niche_types.rs:114) is 9223372036854775806. Each
/// constant READS the one before it (a constant's value asked of the world, not its text).
/// The fixture world has no impl blocks, so core's associated `usize::MAX` is the free `MAX`
/// here with core's own body; the path through `impl usize` is blaze-ladder's
/// tests/front2_items.rs `a_pattern_type_range_end_is_a_constant_items_value`. Overflow stays an
/// error in a constant (the Reference, "Constant evaluation", with "Arithmetic and Logical
/// Binary Operators", "Overflow": "these operations panic when overflow occurs" and a panic
/// during constant evaluation is a compile error): `MAX + 1` is refused, never wrapped to 0.
/// Expected: "test tests::half_usize_is_usize_max_shifted_right_once ... ok".
#[test]
fn half_usize_is_usize_max_shifted_right_once() {
    let mut w = world();
    w.konst("MAX", "usize", "!0");
    w.konst("HALF_USIZE", "usize", "MAX >> 1");
    w.konst("HALF_USIZE_MINUS_ONE", "usize", "HALF_USIZE - 1");
    w.konst("PAST", "usize", "MAX + 1");
    w.konst("I8_MIN", "i8", "!0 << 7");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "MAX"), Ok(18_446_744_073_709_551_615));
    assert_eq!(eval_int(&mut w, "HALF_USIZE"), Ok(9_223_372_036_854_775_807));
    assert_eq!(eval_int(&mut w, "HALF_USIZE_MINUS_ONE"), Ok(9_223_372_036_854_775_806));
    assert_eq!(refusal(&mut w, "PAST"), alloc::format!("{:?}", Refusal::Overflow { op: Op::Add }));
    // At a signed width: `!0` at `i8` is -1 (eight one bits); `<< 7` keeps the low eight bits
    // of the shifted value: 0x80, which is `i8::MIN` (-128).
    assert_eq!(eval_int(&mut w, "I8_MIN").map(|v| sext(v, 8)), Ok(-128));
}

/// The Reference, "Type cast expressions": integer to integer truncates or extends by the
/// source's sign; float to integer rounds toward zero and saturates, NaN to 0; integer to
/// float rounds to nearest; `u8` to `char`; `char` and `bool` to integers.
#[test]
fn casts() {
    assert_eq!(int("u8", "-1i8 as u8"), Ok(255));
    assert_eq!(int("u8", "300i32 as u8"), Ok(44));
    assert_eq!(int("i64", "-1i32 as i64").map(|v| sext(v, 64)), Ok(-1));
    assert_eq!(int("u64", "-1i32 as u32 as u64"), Ok(0xFFFF_FFFF));
    assert_eq!(int("u8", "3.9f64 as u8"), Ok(3));
    assert_eq!(int("u8", "-1.0f64 as u8"), Ok(0));
    assert_eq!(int("i32", "1e10f64 as i32"), Ok(u128::from(i32::MAX.unsigned_abs())));
    assert_eq!(int("i32", "(0.0f64 / 0.0) as i32"), Ok(0));
    assert_eq!(int("char", "97u8 as char"), Ok(97));
    assert_eq!(int("u32", "'\\u{1F600}' as u32"), Ok(0x1F600));
    assert_eq!(int("u8", "true as u8"), Ok(1));
    assert_eq!(int("f32", "255u8 as f32"), Ok(u128::from(255f32.to_bits())));
    assert_eq!(int("f64", "-1i32 as f64"), Ok(u128::from((-1f64).to_bits())));
    assert_eq!(int("f32", "0.1f64 as f32"), Ok(u128::from(0.1f32.to_bits())));
    assert_eq!(int("f64", "0.5 + 0.25 * 2.0"), Ok(u128::from(1.0f64.to_bits())));
}

#[test]
fn wasm32_casts_use_target_pointer_width() {
    let mut w = world();
    let signed = w.konst("SIGNED", "i64", "0xffff_ffffusize as isize as i64");
    // Widen again so the final store cannot hide a missing truncation.
    let narrow = w.konst("NARROW", "u64", "0x1_0000_002au64 as usize as u64");
    w.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut layouts = Layouts::with_ptr_bytes_in(4, alloc);
    let mut codes = Codes::new_in(alloc);
    let mut ground = PortableTys::new_in(alloc);
    for (item, expected) in [(signed, u128::from(u64::MAX)), (narrow, 42)] {
        match crate::value_of(&w, &mut layouts, &mut codes, item, blaze_typeck::List::EMPTY, &mut ground, Limits::DEFAULT, alloc) {
            Ok(Answer::Done(record)) => assert_eq!(int_of(&record), Ok(expected)),
            Ok(Answer::Need(need)) => panic!("unexpected dependency for {item:?}: {need:?}"),
            Err(error) => panic!("wasm32 cast failed for {item:?}: {error:?}"),
        }
    }
    // Replaying the cached cast on a 64-bit target would lose its high bit.
    let mut wide = Layouts::with_ptr_bytes_in(8, alloc);
    let result = crate::value_of(&w, &mut wide, &mut codes, narrow, blaze_typeck::List::EMPTY, &mut ground, Limits::DEFAULT, alloc);
    assert!(matches!(result, Err(ConstError {
        refusal: Refusal::Malformed { what: "compiled code reused across target pointer widths" }, ..
    })));
}

#[test]
fn cached_str_records_are_specific_to_pointer_width() -> Result<(), ConstError<'static>> {
    use blaze_typeck::List;
    use crate::{Need, NeedKind};

    let alloc = blaze_own::testing::heap().alloc();
    let mut w = world();
    let source = w.konst("SOURCE", "&str", "\"abc\"");
    let copy = w.konst("COPY", "&str", "SOURCE");
    w.assert_build();
    for (producer, other) in [(8, 4), (4, 8)] {
        w.reset_with_ptr_bytes(producer);
        let cached = w.eval_item(source)?;
        let Some(root) = cached.data.allocs.first() else { panic!("missing string root") };
        assert_eq!(root.bytes.len(), 2 * usize::from(producer));
        assert_eq!(root.relocs.len(), 1);
        let key = cached.key;

        // Only the record store is shared. The compiled-code width guard cannot mask a hit.
        let read = |width| {
            let mut layouts = Layouts::with_ptr_bytes_in(width, alloc);
            let mut codes = Codes::new_in(alloc);
            let mut ground = PortableTys::new_in(alloc);
            crate::value_of(&w, &mut layouts, &mut codes, copy, List::EMPTY, &mut ground, Limits::DEFAULT, alloc)
        };
        let Answer::Need(need) = read(other)? else { panic!("reused a foreign string record") };
        assert_eq!(need, Need { kind: NeedKind::Value, item: source, args: List::EMPTY });
        let Answer::Done(record) = read(producer)? else { panic!("missed a same-target string record") };
        assert!(record.reads.contains(&key.0));
    }
    Ok(())
}

#[test]
fn wasm32_references_round_trip_through_records() -> Result<(), ConstError<'static>> {
    let mut w = world();
    w.konst("WIDE", "&str", "\"h\\u{e9}\"");
    w.konst("THIN", "&u16", "&0x1234u16");
    let local = w.konst("LOCAL", "u16", "{ let s: &[u16] = &[1u16, 2, 3]; let p = &0x1234u16; *p + s[2] }");
    w.konst("READ", "u16", "*THIN");
    w.stat("SLICE", "&[u8]", "&[1u8, 2, 3]");
    w.assert_build();
    w.reset_with_ptr_bytes(4);
    assert_eq!(int_of(w.eval_item(local)?), Ok(0x1237));
    for (name, size) in [("THIN", 4), ("WIDE", 8), ("SLICE", 8)] {
        let record = w.eval(name)?;
        let Some(root) = record.data.allocs.first() else { panic!("missing root for {name}") };
        assert_eq!(root.bytes.len(), size);
        let [reloc] = root.relocs.as_slice() else { panic!("expected one relocation for {name}") };
        assert_eq!(reloc.offset, 0);
        assert_eq!(reloc.target, DataTarget::Local(1));
        if size == 8 {
            assert_eq!(root.bytes.get(4..), Some(3u32.to_le_bytes().as_slice()));
        }
    }
    assert_eq!(int_of(w.eval("READ")?), Ok(0x1234));
    Ok(())
}

#[test]
fn integer_pointer_casts() {
    use blaze_typeck::{IntTy, Mutbl, UintTy};
    use crate::arith::num_cast;

    let mut w = world();
    let byte = w.fx.ty(PNode::Uint(UintTy::U8));
    let ptr = PNode::Ptr(Mutbl::Not, byte);
    assert_eq!(num_cast(PNode::Int(IntTy::I8), ptr, 0xff), Ok(u128::from(u64::MAX)));
    assert_eq!(num_cast(PNode::Uint(UintTy::U128), ptr, 1u128 << 80), Ok(0));
    assert!(matches!(num_cast(PNode::Str, ptr, 0), Err(Refusal::Malformed { .. })));

    assert_eq!(int("usize", "(-1i8) as *const u8 as usize"), Ok(u128::from(u64::MAX)));
    assert_eq!(int("usize", "(1u128 << 80) as *const u8 as usize"), Ok(0));
    assert_eq!(int("u8", "(0x1234usize as *const u8) as u8"), Ok(0x34));
    // Widen again so storing the final constant cannot hide a missing truncation.
    assert_eq!(int("usize", "(0x1234usize as *const u8) as u8 as usize"), Ok(0x34));
}

/// The Reference, "Struct expressions", "Tuple expressions", "Array expressions", "Field
/// access", "Array and slice indexing" and "Match expressions": aggregates are built and read
/// by field, index and pattern; an index past the length is an error.
#[test]
fn aggregates_built_and_read() -> Result<(), String> {
    let mut w = world();
    w.strukt("P", &[("x", "i32"), ("y", "i32")]);
    w.enum_("Shape", None, &[("Circle", &["u32"], None), ("Rect", &["u32", "u32"], None), ("Empty", &[], None)]);
    w.konst("S", "i32", "{ let p = P { x: 3, y: 4 }; p.x * 10 + p.y }");
    w.konst("T", "u16", "(1u8, 300u16).1");
    w.konst("A", "u8", "[1u8, 2, 3][2]");
    w.konst("R", "u32", "[7u32; 5][4]");
    w.konst(
        "M",
        "u32",
        "match Shape::Rect(2, 3) { Shape::Circle(r) => r, Shape::Rect(a, b) => a * b, Shape::Empty => 0 }",
    );
    w.konst("E", "u32", "match Shape::Empty { Shape::Circle(r) => r, Shape::Rect(_, _) => 1, Shape::Empty => 9 }");
    w.konst("G", "u32", "match (3u32, 4u32) { (a, b) if a > b => a, (_, b) => b }");
    w.konst("F", "u8", "{ let mut p = P { x: 1, y: 2 }; p.y = 40; let q = P { x: 2, ..p }; q.y as u8 + q.x as u8 }");
    w.konst("O", "u8", "{ let a = [1u8, 2]; let i = 2usize; a[i] }");
    w.konst("PS", "P", "P { x: -1, y: 2 }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "S"), Ok(34));
    assert_eq!(eval_int(&mut w, "T"), Ok(300));
    assert_eq!(eval_int(&mut w, "A"), Ok(3));
    assert_eq!(eval_int(&mut w, "R"), Ok(7));
    assert_eq!(eval_int(&mut w, "M"), Ok(6));
    assert_eq!(eval_int(&mut w, "E"), Ok(9));
    assert_eq!(eval_int(&mut w, "G"), Ok(4));
    assert_eq!(eval_int(&mut w, "F"), Ok(42));
    assert_eq!(refusal(&mut w, "O"), alloc::format!("{:?}", Refusal::IndexOutOfBounds { index: 2, len: 2 }));
    let ps = w.eval("PS").map_err(|e| alloc::format!("PS: {e:?}"))?;
    assert_eq!(ps.data.allocs[0].bytes.as_slice(), &[0xFF, 0xFF, 0xFF, 0xFF, 2, 0, 0, 0], "a struct's record is its bytes in layout order");
    Ok(())
}

#[test]
fn cold_table_reads_each_taken_constant_once_after_its_miss() -> Result<(), String> {
    let mut w = world();
    w.konst("A", "u8", "1");
    w.konst("B", "u8", "2");
    w.konst("C", "u8", "3");
    w.konst("D", "u8", "4");
    w.konst("DEAD", "u8", "1 / 0");
    w.konst("TABLE", "[u8; 5]", "[A, B, C, D, if A == 1 { C } else { DEAD }]");
    w.assert_build();
    let cold = w.eval("TABLE").map_err(|e| alloc::format!("cold table: {e:?}"))?;
    assert_eq!(cold.data.allocs[0].bytes.as_slice(), &[1, 2, 3, 4, 3]);
    let reads: AllocVec<_> = cold.reads.iter().copied().collect();
    assert_eq!(w.records(), 5, "the untaken branch must stay cold");
    assert_eq!(w.record_lookups.get(), 8, "one miss and one hit per distinct dependency");
    // Keep only the dependencies warm. The fixture returns the first stored
    // record for a key, so retaining TABLE would compare it to itself.
    w.clear_records();
    for name in ["A", "B", "C", "D"] {
        w.eval(name).map_err(|e| alloc::format!("warm dependency: {e:?}"))?;
    }
    w.record_lookups.set(0);
    let warm = w.eval("TABLE").map_err(|e| alloc::format!("warm table: {e:?}"))?;
    assert_eq!(warm.data.allocs[0].bytes.as_slice(), &[1, 2, 3, 4, 3]);
    assert_eq!(warm.reads.as_slice(), reads.as_slice());
    assert_eq!(w.record_lookups.get(), 4);

    // Find the exact uninterrupted instruction budget without pinning an
    // opcode count. Cold settlement must neither reset fuel nor charge retries.
    let minimum = (1..=128).find(|&steps| {
        w.limits.steps = steps;
        match w.eval("TABLE") {
            Ok(_) => true,
            Err(e) => {
                assert!(matches!(e.refusal, Refusal::StepLimit { limit } if limit == steps));
                false
            }
        }
    }).ok_or("the small table must finish in 128 steps")?;
    w.clear_records();
    w.limits.steps = minimum - 1;
    let err = eval_refusal(&mut w, "TABLE")?;
    assert_eq!(err.constant, w.key("TABLE"));
    assert!(matches!(err.refusal, Refusal::StepLimit { limit } if limit == minimum - 1));
    w.clear_records();
    w.limits.steps = minimum;
    w.eval("TABLE").map_err(|e| alloc::format!("cold misses cost no extra fuel: {e:?}"))?;
    Ok(())
}

/// The Reference, "Constant items": a constant's value is copied where it is used; a
/// reference to a constant's value points into its record ("constant promotion"), and a read
/// through it gives the value.
#[test]
fn references_into_constants() -> Result<(), ConstError<'static>> {
    let mut w = world();
    w.konst("A", "[u8; 3]", "[5, 6, 7]");
    w.konst("R", "&[u8; 3]", "&A");
    w.konst("C", "u8", "R[1]");
    w.konst("S", "&u8", "&A[2]");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "C"), Ok(6));
    let r = w.eval("R")?;
    assert_eq!(r.data.allocs.len(), 2, "the reference's target travels with it");
    assert_eq!(r.data.allocs[0].relocs[0].target, DataTarget::Local(1));
    assert_eq!(r.data.allocs[1].bytes.as_slice(), &[5, 6, 7]);
    let s = w.eval("S")?;
    assert_eq!(s.data.allocs[0].bytes.as_slice(), &[2, 0, 0, 0, 0, 0, 0, 0], "the addend is the offset into the target");
    Ok(())
}

/// The Reference, "Literal expressions", "C string literal expressions": a C string literal is
/// a `&'static CStr` over its bytes "followed by a nul byte"; "Tokens", "C string and raw C
/// string literals": `\xNN` is that byte (past ASCII too, unlike a `str`), a raw one keeps its
/// `\`, and "it is an error for a C string literal to contain a NUL", which is refused naming
/// the NUL's offset in the literal at the literal's range. Before the fix `lit::bytes` refused
/// every C string (`LitError::CStr`).
#[test]
fn c_string_literals_end_in_one_nul() -> Result<(), String> {
    let mut w = world();
    let cstr = w.strukt("CStr", &[("inner", "[i8]")]);
    w.fx.lang(blaze_typeck::LangItem::CStr, cstr);
    w.konst("C", "&CStr", "c\"hi\"");
    w.konst("X", "&CStr", "c\"\\xff\"");
    w.konst("R", "&CStr", "cr#\"a\\b\"#");
    w.konst("N", "&CStr", "c\"a\\0b\"");
    w.assert_build();
    for (name, want) in [("C", &b"hi\0"[..]), ("X", &b"\xff\0"[..]), ("R", &b"a\\b\0"[..])] {
        let r = w.eval(name).map_err(|e| alloc::format!("{name}: {e:?}"))?;
        assert_eq!(r.data.allocs.len(), 2, "{name}: the pointer and its bytes");
        assert_eq!(r.data.allocs[1].bytes.as_slice(), want, "{name}");
        let len = u64::from_le_bytes(r.data.allocs[0].bytes[8..16].try_into().map_err(|e| alloc::format!("a wide pointer: {e:?}"))?);
        assert_eq!(len, crate::host_count(want.len()), "{name}: the metadata counts the NUL");
    }
    let e = eval_refusal(&mut w, "N")?;
    assert_eq!(e.refusal, Refusal::Literal(crate::LitError::InteriorNul { at: 3 }));
    let at = e.at.ok_or("the literal's range")?;
    assert_eq!(crate::host_index(at.range.end - at.range.start), "c\"a\\0b\"".len(), "{at:?}");
    Ok(())
}

/// The Reference, "Constant evaluation": calls to `const fn`s are evaluated, recursion
/// included, within the evaluator's bounds; past the call-depth bound the constant is refused
/// naming the bound, never a stack overflow of blaze.
#[test]
fn const_fn_recursion_up_to_the_bound() -> Result<(), String> {
    let mut w = world();
    w.const_fn("fact", &[("n", "u64")], "u64", "{ if n == 0 { 1 } else { n * fact(n - 1) } }");
    w.const_fn("down", &[("n", "u32")], "u32", "{ if n == 0 { 0 } else { down(n - 1) } }");
    w.const_fn("spin", &[], "u32", "{ loop {} }");
    w.const_fn("fib", &[("n", "u32")], "u64", "{ let mut a = 0u64; let mut b = 1u64; let mut i = 0; while i < n { let t = a + b; a = b; b = t; i += 1; } return a; }");
    w.konst("F20", "u64", "fact(20)");
    w.konst("F21", "u64", "fact(21)");
    w.konst("D500", "u32", "down(500)");
    w.konst("D600", "u32", "down(600)");
    w.konst("SPIN", "u32", "spin()");
    w.konst("FIB", "u64", "fib(90)");
    w.limits.steps = 200_000;
    w.assert_build();
    assert_eq!(eval_int(&mut w, "F20"), Ok(2_432_902_008_176_640_000));
    assert_eq!(eval_int(&mut w, "F21"), Err(alloc::format!("{:?}", Refusal::Overflow { op: Op::Mul })), "21! overflows u64");
    assert_eq!(eval_int(&mut w, "D500"), Ok(0));
    assert_eq!(eval_int(&mut w, "D600"), Err(alloc::format!("{:?}", Refusal::CallDepth { limit: 512 })));
    assert_eq!(eval_int(&mut w, "SPIN"), Err(alloc::format!("{:?}", Refusal::StepLimit { limit: 200_000 })));
    assert_eq!(eval_int(&mut w, "FIB"), Ok(2_880_067_194_370_816_120));
    let e = eval_refusal(&mut w, "SPIN")?;
    assert_eq!(e.constant, w.key("SPIN"), "the refusal names the constant");
    Ok(())
}

/// A const generic parameter is a value in a constant of the item it belongs to (the
/// Reference, "Const generics": "const parameters may be used ... as a standalone
/// expression"; "Associated constants": evaluated after monomorphization): `CAP` in
/// `const LAP: usize = CAP + 1;` of `impl<T, const CAP: usize> SegQueue<T, CAP>` is the
/// instance's argument, so each instance has its own value. A version that refuses the path
/// (`a path with no definition`) or reads one instance's argument for another fails here.
/// Prints `test tests::const_param_is_the_instance_argument ... ok`.
#[test]
fn const_param_is_the_instance_argument() {
    let mut w = world();
    w.generic_konst("LAP", "usize", ("CAP", "usize"), "CAP + 1");
    w.generic_konst("WIDE", "usize", ("CAP", "usize"), "if CAP > 8 { CAP * 2 } else { 0 }");
    w.assert_build();
    let at = |w: &mut World, name: &str, cap: u64| {
        w.eval_at(name, &[cap]).map_err(|e| e.refusal).and_then(int_of).map_err(|e| alloc::format!("{e:?}"))
    };
    assert_eq!(at(&mut w, "LAP", 31), Ok(32));
    assert_eq!(at(&mut w, "LAP", 7), Ok(8), "another instance, another value");
    assert_eq!(at(&mut w, "WIDE", 31), Ok(62));
    assert_eq!(at(&mut w, "WIDE", 3), Ok(0));
}

/// Pointers in constants (the Reference, "Constant evaluation": comparison operators only on
/// integers, floats, `bool` and `char`; `ptr_guaranteed_cmp`'s contract: 1 guaranteed equal,
/// 0 guaranteed unequal, 2 unknown, never wrong). `==` is refused by name; the intrinsic
/// answers exactly when every run of the program agrees, and core's `is_null` (written as core
/// writes it) is false for a pointer made from a reference.
#[test]
fn pointers_compare_only_when_certain() {
    let mut w = world();
    let p = w.fx.ty(PNode::Param(0));
    let ptr = w.fx.ty(PNode::Ptr(blaze_typeck::Mutbl::Not, p));
    let u8_ = w.ty("u8");
    w.intrinsic("ptr_guaranteed_cmp", 1, &[ptr, ptr], u8_, Intrinsic::PtrGuaranteedCmp);
    w.panic_fn("panic_null_unknown", "&str");
    w.const_fn(
        "is_null",
        &[("p", "*const u32")],
        "bool",
        "{ match ptr_guaranteed_cmp(p, 0 as *const u32) { 0 => false, 1 => true, _ => panic_null_unknown(\"nullness not known\") } }",
    );
    w.konst("K", "[u32; 2]", "[1, 2]");
    w.stat("S", "[u32; 2]", "[3, 4]");
    w.stat("T", "u32", "5");
    let cases: [(&str, &str, u128); 9] = [
        ("SAME", "ptr_guaranteed_cmp(&S[0] as *const u32, &S[0] as *const u32)", 1),
        ("WITHIN", "ptr_guaranteed_cmp(&S[0] as *const u32, &S[1] as *const u32)", 0),
        ("STATICS", "ptr_guaranteed_cmp(&S[1] as *const u32, &T as *const u32)", 0),
        ("ONE_CONST", "{ let r = &K; ptr_guaranteed_cmp(&r[0] as *const u32, &r[1] as *const u32) }", 0),
        // Two reads of a constant are two temporaries, which the program may merge.
        ("TWO_TEMPS", "ptr_guaranteed_cmp(&K[0] as *const u32, &K[0] as *const u32)", 2),
        ("LOCALS", "{ let a = 1u32; let b = 2u32; ptr_guaranteed_cmp(&a as *const u32, &b as *const u32) }", 0),
        ("NOT_NULL", "ptr_guaranteed_cmp(&T as *const u32, 0 as *const u32)", 0),
        ("NULLS", "ptr_guaranteed_cmp(0 as *const u32, 0 as *const u32)", 1),
        ("IS_NULL", "is_null(&K[1] as *const u32) as u8", 0),
    ];
    for (name, body, _) in cases {
        w.konst(name, "u8", body);
    }
    w.konst("EQ", "bool", "(&T as *const u32) == (&T as *const u32)");
    w.assert_build();
    for (name, _, want) in cases {
        assert_eq!(eval_int(&mut w, name), Ok(want), "{name}");
    }
    assert_eq!(refusal(&mut w, "EQ"), alloc::format!("{:?}", Refusal::PointerCompare));
}

/// Rule 18: each hostile constant stops by its own bound, under the default limits but the
/// steps (lowered so the test is quick), and the refusal names the constant it was asked for.
#[test]
fn hostile_constants_stop_by_their_bound() -> Result<(), String> {
    let mut w = world();
    w.const_fn("forever", &[("n", "u64")], "u64", "{ forever(n + 1) }");
    w.konst("INF_REC", "u64", "forever(0)");
    w.konst("INF_LOOP", "u32", "{ let mut i = 0u32; loop { i ^= 1; } }");
    // 1 GiB: refused by the memory bound before a byte of it is allocated.
    w.konst("HUGE", "[u8; 1073741824]", "[0u8; 1073741824]");
    // Reads itself through a reference: a cycle, not a hang.
    w.konst("SELF_REF", "&u32", "&(*SELF_REF + 1)");
    w.limits.steps = 1_000_000;
    w.assert_build();
    let cases = [
        ("INF_REC", alloc::format!("{:?}", Refusal::CallDepth { limit: Limits::DEFAULT.depth })),
        ("INF_LOOP", alloc::format!("{:?}", Refusal::StepLimit { limit: 1_000_000 })),
        ("HUGE", alloc::format!("{:?}", Refusal::MemoryLimit { limit: Limits::DEFAULT.memory })),
    ];
    for (name, want) in cases {
        let e = eval_refusal(&mut w, name)?;
        assert_eq!(alloc::format!("{:?}", e.refusal), want, "{name}");
        assert_eq!(e.constant, w.key(name), "{name}: the refusal names the constant");
    }
    let me = w.key("SELF_REF");
    let e = eval_refusal(&mut w, "SELF_REF")?;
    assert_eq!(alloc::format!("{:?}", e.refusal), alloc::format!("{:?}", Refusal::Cycle { chain: { let mut v = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc()); v.extend_from_slice(&[me, me]); v } }));
    assert_eq!(e.constant, me);
    Ok(())
}

/// A static's initialiser is a constant context (the Reference, "Static items"): a table
/// built by a loop, as real libraries build CRC and lookup tables.
#[test]
fn static_table_built_by_a_loop() -> Result<(), ConstError<'static>> {
    let mut w = world();
    w.stat(
        "CRC",
        "[u32; 256]",
        "{ let mut t = [0u32; 256]; let mut i = 0; while i < 256 { let mut c = i as u32; let mut k = 0; while k < 8 { c = if c & 1 == 1 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 }; k += 1; } t[i] = c; i += 1; } t }",
    );
    w.konst("AT", "u32", "CRC[255]");
    w.assert_build();
    let rec = w.eval("CRC")?;
    let bytes = rec.data.allocs[0].bytes.as_slice();
    let mut want = [0u32; 256];
    for (mut c, slot) in (0u32..).zip(&mut want) {
        for _ in 0..8 {
            c = if c & 1 == 1 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
        }
        *slot = c;
    }
    assert_eq!(bytes.len(), want.len() * 4);
    for (i, (word, expected)) in bytes.chunks_exact(4).zip(want.iter()).enumerate() {
        assert_eq!(word, &expected.to_le_bytes(), "entry {i}");
    }
    assert_eq!(eval_int(&mut w, "AT"), Ok(u128::from(want[255])), "a constant reads a static's record");
    Ok(())
}

/// The Reference, "Static items": a static "may contain interior mutability", so the
/// allocations of its record that are written in place are exactly those whose type is not
/// `Freeze` (an `UnsafeCell` held by value, through fields, tuples, arrays and enum payloads),
/// and each allocation it points to is decided by its pointee type (`&AtomicU8::new(0)` in a
/// static is its own written allocation). A plain value, a slice of plain bytes and a constant
/// (copied from, never written) stay read-only. Removing the cause (the cell marked as a cell)
/// makes every mark false: the last assertion.
#[test]
fn a_static_is_written_in_place_exactly_where_its_type_is_not_freeze() -> Result<(), ConstError<'static>> {
    let build = |cells: bool| {
        let mut w = world();
        let cell = w.strukt("UnsafeCell", &[("value", "u8")]);
        let wide = w.strukt("UnsafeCellUsize", &[("value", "usize")]);
        if cells {
            w.unsafe_cell_is(cell);
            w.unsafe_cell_is(wide);
        }
        w.strukt("AtomicU8", &[("v", "UnsafeCell")]);
        w.strukt("AtomicUsize", &[("v", "UnsafeCellUsize")]);
        w.strukt("Cell", &[("value", "UnsafeCell")]);
        w.enum_("Slot", None, &[("Empty", &[], None), ("Full", &["UnsafeCell"], None)]);
        w.stat("A", "AtomicU8", "AtomicU8 { v: UnsafeCell { value: 0 } }");
        w.stat("B", "(u8, Cell)", "(1, Cell { value: UnsafeCell { value: 2 } })");
        w.stat("C", "[AtomicUsize; 2]", "[AtomicUsize { v: UnsafeCellUsize { value: 3 } }, AtomicUsize { v: UnsafeCellUsize { value: 4 } }]");
        w.stat("S", "Slot", "Slot::Full(UnsafeCell { value: 5 })");
        w.stat("D", "&AtomicU8", "&AtomicU8 { v: UnsafeCell { value: 6 } }");
        w.stat("E", "u32", "7");
        w.stat("F", "&[u8]", "&[1, 2]");
        w.stat("G", "&(u8, &AtomicU8)", "&(8, &AtomicU8 { v: UnsafeCell { value: 9 } })");
        w.konst("K", "AtomicU8", "AtomicU8 { v: UnsafeCell { value: 0 } }");
        w.assert_build();
        w
    };
    let marks = |w: &mut World, name: &str| -> Result<AllocVec<bool>, ConstError<'static>> {
        Ok(w.eval(name)?.data.allocs.iter().map(|a| a.mutable).collect())
    };
    let mut w = build(true);
    let want: [(&str, &[bool]); 9] = [
        ("A", &[true]),
        ("B", &[true]),
        ("C", &[true]),
        ("S", &[true]),
        ("D", &[false, true]),
        ("E", &[false]),
        ("F", &[false, false]),
        ("G", &[false, false, true]),
        ("K", &[false]),
    ];
    for (name, marked) in want {
        assert_eq!(marks(&mut w, name)?, marked, "{name}");
    }
    let mut plain = build(false);
    for (name, marked) in want {
        assert!(marks(&mut plain, name)?.iter().all(|m| !m), "{name}: no cell, nothing written in place (was {marked:?})");
    }
    Ok(())
}

/// The Reference, "Enumerations", "Discriminants": an explicit discriminant is its constant's
/// value; an implicit one is the previous variant's plus one, the first's 0; in the `repr`
/// type, `isize` without one; past the type's range is an error. `as` reads it.
#[test]
fn discriminants() -> Result<(), String> {
    let mut w = world();
    let e = w.enum_("E", Some("i8"), &[("A", &[], Some("-2")), ("B", &[], None), ("C", &[], Some("10")), ("D", &[], None)]);
    let plain = w.enum_("Plain", None, &[("X", &[], None), ("Y", &[], None), ("Z", &[], None)]);
    let over = w.enum_("Over", Some("u8"), &[("A", &[], Some("255")), ("B", &[], None)]);
    w.konst("CB", "i32", "E::B as i32");
    w.konst("CD", "u8", "E::D as u8");
    w.konst("PZ", "i64", "Plain::Z as i64");
    w.assert_build();
    // The explicit discriminants' records first: the seam returns `Need` until they exist.
    let alloc = blaze_own::testing::heap().alloc();
    let layouts = Layouts::new_in(alloc);
    assert!(matches!(eval_discriminant(&w, &layouts, e, 0, alloc), Ok(Answer::Need(_))), "an explicit discriminant not evaluated yet is a need");
    w.eval("E_A_DISC").map_err(|e| alloc::format!("A: {e:?}"))?;
    w.eval("E_C_DISC").map_err(|e| alloc::format!("C: {e:?}"))?;
    w.eval("Over_A_DISC").map_err(|e| alloc::format!("Over A: {e:?}"))?;
    let d = |w: &World, adt, v| match eval_discriminant(w, &layouts, adt, v, alloc) {
        Ok(Answer::Done(d)) => Ok(d),
        Ok(Answer::Need(n)) => panic!("need {n:?}"),
        Err(e) => Err(alloc::format!("{:?}", e.refusal)),
    };
    assert_eq!([d(&w, e, 0), d(&w, e, 1), d(&w, e, 2), d(&w, e, 3)], [Ok(-2), Ok(-1), Ok(10), Ok(11)]);
    assert_eq!([d(&w, plain, 0), d(&w, plain, 1), d(&w, plain, 2)], [Ok(0), Ok(1), Ok(2)]);
    assert_eq!(d(&w, over, 1), Err(alloc::format!("{:?}", Refusal::DiscriminantOverflow { variant: 1 })));
    assert_eq!(eval_int(&mut w, "CB").map(|v| sext(v, 32)), Ok(-1));
    assert_eq!(eval_int(&mut w, "CD"), Ok(11));
    assert_eq!(eval_int(&mut w, "PZ"), Ok(2));
    Ok(())
}

#[test]
fn unsigned_discriminants_cross_the_sign_bit_and_reset_after_max() -> Result<(), ConstError<'static>> {
    let mut w = world();
    let mid = max_text(128, true);
    let max = max_text(128, false);
    let wide = w.enum_("Wide", Some("u128"), &[
        ("Low", &[], Some(&mid)),
        ("High", &[], None),
        ("Next", &[], None),
        ("Max", &[], Some(&max)),
        ("Reset", &[], Some("0")),
        ("One", &[], None),
    ]);
    w.konst("HIGH", "Wide", "Wide::High");
    w.konst("CAST", "u128", "HIGH as u128");
    w.konst("LAST", "u128", "Wide::Max as u128");
    w.konst("RESET", "u128", "Wide::One as u128");
    w.assert_build();
    for name in ["Wide_Low_DISC", "Wide_Max_DISC", "Wide_Reset_DISC"] {
        w.eval(name)?;
    }
    let alloc = blaze_own::testing::heap().alloc();
    let layouts = Layouts::new_in(alloc);
    for (variant, expected) in [(1, i128::MIN), (2, i128::MIN + 1), (3, -1), (5, 1)] {
        assert!(matches!(eval_discriminant(&w, &layouts, wide, variant, alloc), Ok(Answer::Done(d)) if d == expected));
    }
    assert_eq!(eval_int(&mut w, "HIGH"), Ok(1u128 << 127));
    assert_eq!(eval_int(&mut w, "CAST"), Ok(1u128 << 127));
    assert_eq!(eval_int(&mut w, "LAST"), Ok(u128::MAX));
    assert_eq!(eval_int(&mut w, "RESET"), Ok(1));
    Ok(())
}

#[test]
fn implicit_discriminants_stop_at_each_repr_maximum() -> Result<(), ConstError<'static>> {
    let alloc = blaze_own::testing::heap().alloc();
    let layouts = Layouts::new_in(alloc);
    for (ty, bits, signed) in INTS {
        let mut w = world();
        let max = max_text(bits, signed);
        let e = w.enum_("E", Some(ty), &[("A", &[], Some(&max)), ("B", &[], None)]);
        w.assert_build();
        w.eval("E_A_DISC")?;
        assert!(matches!(
            eval_discriminant(&w, &layouts, e, 1, alloc),
            Err(ConstError { refusal: Refusal::DiscriminantOverflow { variant: 1 }, .. })
        ), "{ty}");
    }
    Ok(())
}

/// The Reference, "Slice types" and "Slice patterns": a reference to a constant array
/// coerces to a slice (a pointer and a length); indexing it and matching it read the array.
#[test]
fn slice_of_a_constant_array() -> Result<(), ConstError<'static>> {
    let mut w = world();
    w.konst("A", "[u16; 4]", "[1, 2, 3, 4]");
    w.konst("S", "&[u16]", "&A");
    w.konst("C", "u16", "S[3]");
    w.konst("M", "u16", "match S { [a, _, _, d] => *a + *d, _ => 0 }");
    w.konst("STR", "&str", "\"h\\u{e9}llo\"");
    w.assert_build();
    let s = w.eval("S")?;
    assert_eq!(&s.data.allocs[0].bytes[8..], &[4, 0, 0, 0, 0, 0, 0, 0], "the length after the pointer");
    assert_eq!(s.data.allocs[1].bytes.as_slice(), &[1, 0, 2, 0, 3, 0, 4, 0]);
    assert_eq!(eval_int(&mut w, "C"), Ok(4));
    assert_eq!(eval_int(&mut w, "M"), Ok(5));
    let st = w.eval("STR")?;
    assert_eq!(st.data.allocs[1].bytes.as_slice(), "h\u{e9}llo".as_bytes(), "a string literal's bytes, escapes decoded");
    Ok(())
}

/// The Reference, "Slice patterns": with a `..`, the elements before it are at their index,
/// those after it are counted from the end, the `..` (bound by `rest @ ..`) is the part between
/// (`[T]` over a slice, `[T; n - k]` over an array), and a slice matches when it is at least as
/// long as the other elements. A version that indexed the elements after `..` from the start,
/// or tested the length for equality, gives other numbers here.
#[test]
fn slice_patterns_with_rest() {
    let mut w = world();
    w.konst("A", "[u16; 4]", "[1, 2, 3, 4]");
    w.konst("S", "&[u16]", "&A");
    w.konst("FIRST", "u16", "match S { [first, ..] => *first, _ => 0 }");
    w.konst("LAST", "u16", "match S { [.., last] => *last, _ => 0 }");
    w.konst("TAIL2", "u16", "match S { [.., y, z] => *y * 10 + *z, _ => 0 }");
    w.konst("MID", "u16", "match S { [_, rest @ .., _] => rest[0] * 10 + rest[1], _ => 0 }");
    w.konst("SHORT", "u16", "match S { [_, _, _, _, _, ..] => 1, [_, _, _, _, ..] => 2, _ => 3 }");
    w.konst("ARR", "u16", "match A { [a, rest @ .., z] => a * 100 + rest[1] * 10 + z }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "FIRST"), Ok(1), "[first, ..]");
    assert_eq!(eval_int(&mut w, "LAST"), Ok(4), "[.., last]: the last element, not the first");
    assert_eq!(eval_int(&mut w, "TAIL2"), Ok(34), "[.., y, z]: counted from the end");
    assert_eq!(eval_int(&mut w, "MID"), Ok(23), "[_, rest @ .., _]: the subslice between");
    assert_eq!(eval_int(&mut w, "SHORT"), Ok(2), "five fixed elements do not fit four; four with `..` do");
    assert_eq!(eval_int(&mut w, "ARR"), Ok(134), "[a, rest @ .., z] over [u16; 4]: rest is [u16; 2]");
}

/// The Reference, "Constant evaluation": a panic during evaluation is a compile error whose
/// message is the panic's; here its parts.
#[test]
fn panic_in_a_constant() -> Result<(), String> {
    // The Reference ("Constant evaluation"): a panic where the value must be known at compile
    // time is a compile error. The forms a constant reaches are core's const panic entries:
    // `panic!("lit")`, `assert!`, `unreachable!` and kin (`panicking::panic(&str)`) and
    // `panic!("{}", s)` of a `&str` (`panic_display`). The finding is the message, the constant
    // asked for and the call's item-relative range (rule 71), in the record that refuses.
    let body = "if 1 + 1 == 2 { panic_display(\"bad value\") } else { 1 }";
    let mut w = world();
    w.konst("C", "u8", body);
    w.panic_fn("panic", "&str");
    w.const_fn("checked", &[("n", "u8")], "u8", "{ if n > 9 { panic(\"n is more than 9\") } n }");
    w.konst("D", "u8", "checked(10)");
    w.assert_build();
    let e = eval_refusal(&mut w, "C")?;
    let Refusal::Panic { parts } = &e.refusal else { panic!("{:?}", e.refusal) };
    assert!(matches!(parts.as_slice(), [PanicPart::Str(s)] if s.as_slice() == b"bad value"), "{parts:?}");
    assert_eq!(e.constant, w.key("C"));
    let at = e.at.ok_or("the panic's place")?;
    let text = alloc::format!("const C: u8 = {body};");
    assert_eq!(&text[crate::host_index(at.range.start)..crate::host_index(at.range.end)], "panic_display(\"bad value\")", "item-relative");
    // A panic in a const fn: the finding names the constant asked for, and the place is in
    // the fn's own item.
    let e = eval_refusal(&mut w, "D")?;
    let Refusal::Panic { parts } = &e.refusal else { panic!("{:?}", e.refusal) };
    assert!(matches!(parts.as_slice(), [PanicPart::Str(s)] if s.as_slice() == b"n is more than 9"), "{parts:?}");
    assert_eq!(e.constant, w.key("D"));
    assert_eq!(e.at.ok_or("the panic's place")?.body, w.key("checked"));
    Ok(())
}

/// What the evaluator refuses, each by its name: what the language makes an error in a
/// constant, and what is not built.
#[test]
fn refused_by_name() {
    let mut w = world();
    w.plain_fn("not_const", &[], "u8", "{ 1 }");
    w.strukt("Pad", &[("a", "u8"), ("b", "u16")]);
    w.const_fn("dangle", &[], "&u8", "{ let x = 5u8; &x }");
    w.konst("NC", "u8", "not_const()");
    w.stat_mut("SM", "u8", "1");
    w.konst("RSM", "u8", "unsafe { SM }");
    w.konst("A", "u8", "1");
    w.konst("B", "u8", "2");
    w.konst("PC", "bool", "&A as *const u8 == &B as *const u8");
    w.konst("PI", "usize", "&A as *const u8 as usize");
    w.konst("UN", "u32", "transmute::<Pad, u32>(Pad { a: 1, b: 2 })");
    w.konst("DG", "u8", "*dangle()");
    w.konst("IP", "u8", "*transmute::<usize, &u8>(8)");
    w.konst("TS", "u16", "transmute::<u8, u16>(1)");
    w.konst("IB", "bool", "transmute::<u8, bool>(2)");
    w.konst("IC", "char", "transmute::<u32, char>(0xD800)");
    w.konst("CY1", "u32", "CY2 + 1");
    w.konst("CY2", "u32", "CY1 + 1");
    w.konst("MEM", "[u64; 1000000]", "[0u64; 1000000]");
    w.assert_build();
    let nc = w.key("not_const");
    assert_eq!(refusal(&mut w, "NC"), alloc::format!("{:?}", Refusal::NotConstFn { item: nc }));
    let sm = w.key("SM");
    assert_eq!(refusal(&mut w, "RSM"), alloc::format!("{:?}", Refusal::MutableStatic { item: sm }));
    assert_eq!(refusal(&mut w, "PC"), alloc::format!("{:?}", Refusal::PointerCompare));
    assert_eq!(refusal(&mut w, "PI"), alloc::format!("{:?}", Refusal::PointerAsInt));
    // repr(Rust) as blaze-build lays it out: `b: u16` at 0, `a: u8` at 2, padding at 3.
    assert_eq!(refusal(&mut w, "UN"), alloc::format!("{:?}", Refusal::Uninit { offset: 3 }));
    assert_eq!(refusal(&mut w, "DG"), alloc::format!("{:?}", Refusal::Dangling));
    assert_eq!(refusal(&mut w, "IP"), alloc::format!("{:?}", Refusal::IntAsPointer));
    assert_eq!(refusal(&mut w, "TS"), alloc::format!("{:?}", Refusal::TransmuteSize { from: 1, to: 2 }));
    assert_eq!(refusal(&mut w, "IB"), alloc::format!("{:?}", Refusal::InvalidBool { value: 2 }));
    assert_eq!(refusal(&mut w, "IC"), alloc::format!("{:?}", Refusal::InvalidChar { value: 0xD800 }));
    let (c1, c2) = (w.key("CY1"), w.key("CY2"));
    assert_eq!(refusal(&mut w, "CY1"), alloc::format!("{:?}", Refusal::Cycle { chain: { let mut v = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc()); v.extend_from_slice(&[c1, c2, c1]); v } }));
    w.limits.memory = 1 << 20;
    assert_eq!(refusal(&mut w, "MEM"), alloc::format!("{:?}", Refusal::MemoryLimit { limit: 1 << 20 }));
}

/// `size_of` and `align_of` answer from the layout; `transmute` of plain data reinterprets
/// the bytes.
#[test]
fn size_align_and_transmute() {
    let mut w = world();
    w.strukt("Pad", &[("a", "u8"), ("b", "u16")]);
    w.konst("SZ", "usize", "size_of::<Pad>() * 100 + align_of::<u64>()");
    w.konst("BITS", "u32", "transmute::<f32, u32>(1.0)");
    w.konst("ARR", "u32", "transmute::<[u8; 4], u32>([1, 2, 3, 4])");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "SZ"), Ok(408));
    assert_eq!(eval_int(&mut w, "BITS"), Ok(u128::from(1f32.to_bits())));
    assert_eq!(eval_int(&mut w, "ARR"), Ok(0x0403_0201));
}

/// The constants the hosted hello's 67 functions reach (the ladder's
/// `port27/hosted-hello-functions.txt`, program side), each with its body as `bstd` and core
/// write it. The fixture world has no methods, impl selection or generics, so a method is a
/// free `const fn`, an associated constant a free one, and a generic call its instance; what
/// each computes is the source's. Not here: `Duration::MAX` (`MAIN_UNBOUNDED`,
/// `Limits::USUAL`) and `NonZero::<usize>::MIN`, whose types hold a pattern type that no
/// checker type can name yet (consteval.md, "The hosted hello's constants").
#[test]
fn hosted_hello_constants() -> Result<(), String> {
    let mut w = world();
    let fx = &mut w.fx;
    let usize_ = fx.usize();
    let unit = fx.tuple(&[]);
    let bytes_ptr = w.ty("*const [u8]");
    let thin = w.ty("*const ()");
    let byte_ptr = w.ty("*const u8");
    // core's `ptr::metadata` and `ptr::from_raw_parts`, at the instances `<[u8]>::len` and
    // `ptr::null::<u8>` call.
    w.intrinsic("ptr_metadata", 0, &[bytes_ptr], usize_, Intrinsic::PtrMetadata);
    w.intrinsic("aggregate_raw_ptr", 0, &[thin, unit], byte_ptr, Intrinsic::AggregateRawPtr);
    // bstd::io::Offers (five of its capabilities), `Offers::NONE`, bstd::guest::OFFERS.
    w.strukt("Offers", &[("out", "bool"), ("err", "bool"), ("clock", "bool"), ("args", "bool"), ("rng", "bool"), ("fs", "bool")]);
    w.konst("NONE", "Offers", "Offers { out: false, err: false, clock: false, args: false, rng: false, fs: false }");
    w.konst(
        "OFFERS",
        "Offers",
        "{ let mut offers = NONE; offers.out = true; offers.err = true; offers.clock = true; offers.args = true; offers.rng = true; offers }",
    );
    w.konst("OFFERS_FS", "bool", "OFFERS.fs");
    w.konst("OFFERS_RNG", "bool", "OFFERS.rng");
    // bstd::grant::Kind, `Kind::name`, `<Io as Grant>::KIND`.
    w.enum_(
        "Kind",
        None,
        &[
            ("Args", &[], None),
            ("Out", &[], None),
            ("Clock", &[], None),
            ("Mem", &[], None),
            ("Spec", &[], None),
            ("Dir", &["bool"], None),
            ("Net", &[], None),
            ("Env", &[], None),
            ("Everything", &[], None),
            ("Whole", &["&str"], None),
        ],
    );
    w.const_fn(
        "kind_name",
        &[("k", "Kind")],
        "&str",
        "{ match k { Kind::Args => \"args\", Kind::Out => \"out\", Kind::Clock => \"clock\", Kind::Mem => \"mem\", Kind::Spec => \"spec\", Kind::Dir(_) => \"dir\", Kind::Net => \"net\", Kind::Env => \"env\", Kind::Everything => \"everything\", Kind::Whole(_) => \"whole\" } }",
    );
    w.konst("IO_KIND", "Kind", "Kind::Everything");
    w.konst("IO_KIND_NAME", "&str", "kind_name(IO_KIND)");
    // core's `str::as_bytes`, `<[u8]>::len`, `u8::is_ascii_digit`, `u8::is_ascii_alphanumeric`;
    // bstd::spec::is_name, bstd::grant::same, `Param::new`, the `static MANIFEST` that
    // `#[bstd::main]` makes for `main(cx, io: Io)`.
    w.const_fn("as_bytes", &[("s", "&str")], "&[u8]", "{ transmute::<&str, &[u8]>(s) }");
    w.const_fn("len", &[("s", "&[u8]")], "usize", "{ ptr_metadata(s as *const [u8]) }");
    w.const_fn("is_ascii_digit", &[("b", "u8")], "bool", "{ match b { b'0'..=b'9' => true, _ => false } }");
    w.const_fn(
        "is_ascii_alphanumeric",
        &[("b", "u8")],
        "bool",
        "{ (match b { b'0'..=b'9' => true, _ => false }) | (match b { b'A'..=b'Z' => true, _ => false }) | (match b { b'a'..=b'z' => true, _ => false }) }",
    );
    w.const_fn(
        "is_name",
        &[("raw", "&str")],
        "bool",
        "{ let bytes = as_bytes(raw); if len(bytes) == 0 || len(bytes) > 64 || is_ascii_digit(bytes[0]) { return false; } let mut at = 0; while at < len(bytes) { if !(is_ascii_alphanumeric(bytes[at]) || bytes[at] == b'_') { return false; } at += 1; } true }",
    );
    w.const_fn(
        "same",
        &[("a", "&str"), ("b", "&str")],
        "bool",
        "{ let (a, b) = (as_bytes(a), as_bytes(b)); if len(a) != len(b) { return false; } let mut at = 0; while at < len(a) { if a[at] != b[at] { return false; } at += 1; } true }",
    );
    w.strukt("Param", &[("name", "&str"), ("kind", "Kind")]);
    w.const_fn(
        "param_new",
        &[("name", "&str"), ("kind", "Kind")],
        "Param",
        "{ if (match kind { Kind::Out => true, Kind::Args | Kind::Clock | Kind::Mem | Kind::Spec | Kind::Dir(_) | Kind::Net | Kind::Env | Kind::Everything | Kind::Whole(_) => false }) && !same(name, \"out\") && !same(name, \"err\") { panic_display(\"an `Out` parameter of `main` is named `out` (standard output) or `err` (standard error)\"); } if !is_name(name) { panic_display(\"a parameter of `main` is named by ASCII letters, digits and `_`, at most 64 bytes\"); } Param { name, kind } }",
    );
    w.strukt("Manifest", &[("params", "&[Param]")]);
    w.stat("MANIFEST", "Manifest", "Manifest { params: &[param_new(\"io\", IO_KIND)] }");
    w.konst("BAD_PARAM", "Param", "param_new(\"1o\", Kind::Everything)");
    w.konst("BAD_OUT", "Param", "param_new(\"stdout\", Kind::Out)");
    // bstd::wire::HostTable (`#[repr(C)]`): its six `extern "C" fn` entries stand here as
    // `*const u8`, of the same size and alignment; `checked` compares against its size.
    w.strukt(
        "HostTable",
        &[
            ("version", "u32"),
            ("size", "u32"),
            ("host", "*const u8"),
            ("exchange", "*const u8"),
            ("exchange_len", "usize"),
            ("write", "*const u8"),
            ("clock", "*const u8"),
            ("arg", "*const u8"),
            ("grant", "*const u8"),
            ("effect", "*const u8"),
            ("exit", "*const u8"),
        ],
    );
    w.konst("TABLE_SIZE", "usize", "size_of::<HostTable>()");
    // bstd::out::HELD and the `Held` buffer's `[0; HELD]`.
    w.konst("HELD", "usize", "1024");
    // The fixture's converter takes literal lengths only (a length naming `HELD` is an
    // anonymous constant, `eval_len`'s, in the driver).
    w.konst("HELD_BYTES", "[u8; 1024]", "[0; 1024]");
    w.konst("TAKE", "usize", "{ let len = 1000usize; if len == HELD { 0 } else { HELD - len } }");
    // core's `ptr::null::<u8>()` (`from_raw_parts(without_provenance::<()>(0), ())`), and
    // bstd::guest's `static CURRENT: Cell<*const Run> = Cell::new(ptr::null())`.
    w.const_fn("without_provenance", &[("addr", "usize")], "*const ()", "{ transmute::<usize, *const ()>(addr) }");
    w.const_fn("null", &[], "*const u8", "{ aggregate_raw_ptr(without_provenance(0), ()) }");
    w.strukt("Cell", &[("value", "*const u8")]);
    w.const_fn("cell_new", &[("value", "*const u8")], "Cell", "{ Cell { value } }");
    w.stat("CURRENT", "Cell", "cell_new(null())");
    w.assert_build();

    assert_eq!(eval_int(&mut w, "OFFERS_FS"), Ok(0));
    assert_eq!(eval_int(&mut w, "OFFERS_RNG"), Ok(1));
    let name = w.eval("IO_KIND_NAME").map_err(|e| alloc::format!("IO_KIND_NAME: {e:?}"))?;
    assert_eq!(name.data.allocs[1].bytes.as_slice(), b"everything", "`<Io as Grant>::KIND.name()`");
    let manifest = w.eval("MANIFEST").map_err(|e| alloc::format!("MANIFEST: {e:?}"))?;
    assert_eq!(&manifest.data.allocs[0].bytes[8..], &[1, 0, 0, 0, 0, 0, 0, 0], "one parameter");
    let message = |w: &mut World, name: &str| -> Result<AllocVec<u8>, String> {
        let e = eval_refusal(w, name)?;
        let Refusal::Panic { parts } = &e.refusal else { panic!("{:?}", e.refusal) };
        let [PanicPart::Str(s)] = parts.as_slice() else { panic!("{parts:?}") };
        Ok(s.as_slice().to_vec())
    };
    assert!(message(&mut w, "BAD_PARAM")?.starts_with(b"a parameter of `main` is named by ASCII"), "a name starting with a digit: `Param::new`'s message");
    assert!(message(&mut w, "BAD_OUT")?.starts_with(b"an `Out` parameter"), "an `Out` named other than `out` or `err`");
    assert_eq!(eval_int(&mut w, "TABLE_SIZE"), Ok(80));
    let held = w.eval("HELD_BYTES").map_err(|e| alloc::format!("HELD_BYTES: {e:?}"))?;
    assert_eq!(held.data.allocs[0].bytes.len(), 1024);
    assert_eq!(eval_int(&mut w, "TAKE"), Ok(24), "`Held::take`'s room left");
    let current = w.eval("CURRENT").map_err(|e| alloc::format!("CURRENT: {e:?}"))?;
    assert_eq!(current.data.allocs[0].bytes.as_slice(), &[0; 8], "`ptr::null()` is address 0");
    assert!(current.data.allocs[0].relocs.is_empty(), "and points into nothing");
    Ok(())
}

/// Layout cannot drift between compile time and run time: a constant's record, placed in
/// memory, is read back by code the builder emits (blaze-build's `read_back`: one emitted
/// function loading every scalar leaf through the builder's own offsets), and each leaf is the
/// value the source wrote. Three shapes: a struct repr(Rust) may reorder, an array of a
/// `repr(u8)` enum with explicit and implicit discriminants (the tag's raw bits), and a
/// reference to a tuple holding a slice (two relocations).
#[test]
#[cfg(target_arch = "aarch64")]
fn emitted_code_reads_constants_back() {
    let mut w = world();
    w.strukt("Mixed", &[("a", "u8"), ("b", "u64"), ("c", "u16"), ("s", "&str")]);
    w.enum_("E", Some("u8"), &[("A", &[], Some("3")), ("B", &[], None), ("C", &[], Some("10"))]);
    w.konst("M", "Mixed", "Mixed { a: 7, b: 0x1122_3344_5566_7788, c: 0xBEEF, s: \"hi\" }");
    w.konst("ES", "[E; 4]", "[E::A, E::C, E::B, E::A]");
    w.konst("R", "&(u16, &[u8])", "&(5, &[1, 2, 3])");
    w.assert_build();
    let cases: [(&str, &str, AllocVec<u64>); 3] = [
        ("M", "Mixed", alloc::vec![7, 0x1122_3344_5566_7788, 0xBEEF, 2, u64::from(b'h'), u64::from(b'i')]),
        ("ES", "[E; 4]", alloc::vec![3, 10, 4, 3]),
        ("R", "&(u16, &[u8])", alloc::vec![5, 3, 1, 2, 3]),
    ];
    for (name, ty, want) in cases {
        let t = w.ty(ty);
        w.read_back(name, t, |got| {
            assert_eq!(got, want.as_slice(), "{name}: the emitted code reads what the evaluator wrote");
        }).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    }
}

/// Rule 25: two evaluations of one key write equal bytes, and the record's key and reads are
/// a function of the text.
#[test]
fn records_are_deterministic() -> Result<(), ConstError<'static>> {
    let build = || {
        let mut w = world();
        w.konst("A", "[u8; 3]", "[5, 6, 7]");
        w.konst("R", "&[u8]", "&A");
        w.assert_build();
        let r = w.eval("R")?;
        Ok::<_, ConstError<'static>>((r.key, alloc::format!("{r:?}"), r.reads.len()))
    };
    let (a, b) = (build()?, build()?);
    assert_eq!(a, b);
    assert_eq!(a.2, 2, "R's body and A's record (A's body is A's record's read, not R's): {a:?}");
    Ok(())
}

// ---- The property and the controls ----

/// One drawn integer case: a type, an operator and two operands as written.
struct Case {
    ty: &'static str,
    bits: u32,
    signed: bool,
    op: &'static str,
    a: u128,
    b: u128,
}

const OPS: [&str; 10] = ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"];

fn draw(tape: &Tape) -> Result<Case, Broke> {
    let &(ty, bits, signed) = tape.pick(&INTS, "type").ok_or_else(|| Broke::Harness("empty types list".into()))?;
    let op = *tape.pick(&OPS, "op").ok_or_else(|| Broke::Harness("empty ops list".into()))?;
    let operand = |label| {
        let v = match tape.below(4, label) {
            0 => u128::from(tape.below(8, label)),
            1 => mask(u128::MAX, bits) - u128::from(tape.below(4, label)),
            2 => mask((1u128 << (bits - 1)).wrapping_add(u128::from(tape.below(3, label))).wrapping_sub(1), bits),
            _ => mask(u128::from(tape.next_u64(label)) | u128::from(tape.next_u64(label)) << 64, bits),
        };
        if op == "<<" || op == ">>" { v % u128::from(bits + 2) } else { v }
    };
    Ok(Case { ty, bits, signed, op, a: operand("a"), b: operand("b") })
}

fn written(v: u128, bits: u32, signed: bool) -> String {
    if signed && sext(v, bits) < 0 {
        // The minimum has no positive literal of its type: written as `-MAX - 1`.
        let m = sext(v, bits);
        if m == if bits >= 128 { i128::MIN } else { -(1i128 << (bits - 1)) } { alloc::format!("({} - 1)", m + 1) } else { alloc::format!("({m})") }
    } else {
        alloc::format!("{v}")
    }
}

/// Compute in the host's widest type, then reject arithmetic overflow at
/// the target width. Shifts truncate the result and check only the count.
fn direct(c: &Case) -> Option<u128> {
    let max = u128::MAX >> (128 - c.bits);
    let (a, b) = (c.a & max, c.b & max);
    let bits = |v: i128| u128::from_ne_bytes(v.to_ne_bytes()) & max;
    // Sign-extend independently of the evaluator's shift-based sext.
    let signed = |v: u128| {
        let extended = if v > max / 2 { v | !max } else { v };
        i128::from_ne_bytes(extended.to_ne_bytes())
    };
    match c.op {
        "&" => return Some(a & b),
        "|" => return Some(a | b),
        "^" => return Some(a ^ b),
        "<<" | ">>" if c.b >= u128::from(c.bits) => return None,
        "<<" => return Some((a << c.b) & max),
        ">>" if c.signed => return Some(bits(signed(a) >> c.b)),
        ">>" => return Some(a >> c.b),
        _ => {}
    }
    if c.signed {
        let (a, b) = (signed(a), signed(b));
        let min = i128::MIN >> (128 - c.bits);
        let value = match c.op {
            "+" => a.checked_add(b),
            "-" => a.checked_sub(b),
            "*" => a.checked_mul(b),
            "/" => a.checked_div(b),
            // MIN % -1 overflows even though its mathematical result is zero.
            "%" if a == min && b == -1 => None,
            "%" => a.checked_rem(b),
            _ => panic!("unknown operator"),
        }?;
        let max = i128::MAX >> (128 - c.bits);
        (min..=max).contains(&value).then(|| bits(value))
    } else {
        let value = match c.op {
            "+" => a.checked_add(b),
            "-" => a.checked_sub(b),
            "*" => a.checked_mul(b),
            "/" => a.checked_div(b),
            "%" => a.checked_rem(b),
            _ => panic!("unknown operator"),
        }?;
        (value <= max).then_some(value)
    }
}

fn case_text(c: &Case) -> String {
    let rhs_ty = if c.op == "<<" || c.op == ">>" { "u32" } else { c.ty };
    let b = if rhs_ty == "u32" { alloc::format!("{}", c.b) } else { written(c.b, c.bits, c.signed) };
    alloc::format!("{{ let a: {} = {}; let b: {rhs_ty} = {b}; a {} b }}", c.ty, written(c.a, c.bits, c.signed), c.op)
}

fn eval_case(c: &Case, plant: Plant) -> Result<u128, String> {
    let mut w = world();
    let k = w.konst("C", c.ty, &case_text(c));
    w.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    match value_of_planted(&w, &mut layout, &mut codes, k, &mut ground, plant, alloc) {
        Ok(Answer::Done(r)) => int_of(&r).map_err(|e| alloc::format!("{e:?}")),
        Ok(Answer::Need(n)) => Err(alloc::format!("need {n:?}")),
        Err(ConstError { refusal, .. }) => Err(alloc::format!("{refusal:?}")),
    }
}

fn arithmetic_oracle(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let c = draw(tape)?;
    let got = eval_case(&c, plant);
    let want = direct(&c);
    tape.note(format_args!("{} = {got:?}, direct {want:?}", case_text(&c)));
    match (got, want) {
        (Ok(g), Some(w)) if g == w => Ok(()),
        (Err(_), None) => Ok(()),
        (Ok(g), None) => Err(Broke::Oracle(alloc::format!("an overflow answered {g:#x} where the language makes it an error: {}", case_text(&c)))),
        (got @ (Ok(_) | Err(_)), want @ Some(_)) => {
            Err(Broke::Oracle(alloc::format!("the evaluator differs from direct computation: {got:?} against {want:?}: {}", case_text(&c))))
        }
    }
}

/// The property: every drawn integer expression evaluates to what the host's checked
/// arithmetic computes, and is refused exactly where the host's is `None`.
#[test]
fn evaluator_equals_direct_computation() {
    blaze_sim::check(Config::cases(300), |tape: &Tape| arithmetic_oracle(tape, Plant::None));
}

/// Control: arithmetic that wraps where it must error is caught by the property's oracle.
#[test]
fn control_overflow_that_wraps_is_caught() {
    control(Config::cases(300), Plant::None, Plant::WrapOnOverflow, "where the language makes it an error", arithmetic_oracle);
}

/// Control: comparing pointers of two allocations by their offsets, instead of refusing, is
/// caught (the Reference, "Constant evaluation": pointer comparison is not a constant
/// operation; rustc refuses it).
#[test]
fn control_pointer_comparison_answered_is_caught() {
    control(Config::cases(40), Plant::None, Plant::ComparePointers, "pointer comparison answered", |tape, plant| {
        let mut w = world();
        let n = tape.below(3, "statics") + 2;
        for i in 0..n {
            w.konst(&alloc::format!("K{i}"), "u8", &alloc::format!("{i}"));
        }
        let (i, j) = (tape.below(n, "i"), tape.below(n, "j"));
        let op = *tape.pick(&["==", "!=", "<"], "op").ok_or_else(|| Broke::Harness("empty op list".into()))?;
        let k = w.konst("C", "bool", &alloc::format!("(&K{i} as *const u8) {op} (&K{j} as *const u8)"));
        w.assert_build();
        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let mut layout = Layouts::new_in(alloc);
        let mut codes = Codes::new_in(alloc);
        // The two constants' records first.
        for i in 0..n {
            w.eval(&alloc::format!("K{i}")).map_err(|e| Broke::Harness(alloc::format!("{e}")))?;
        }
        match value_of_planted(&w, &mut layout, &mut codes, k, &mut ground, plant, alloc) {
            Err(ConstError { refusal: Refusal::PointerCompare, .. }) => Ok(()),
            Ok(Answer::Done(r)) => Err(Broke::Oracle(alloc::format!("pointer comparison answered {:?}", int_of(&r)))),
            other @ (Ok(Answer::Need(_)) | Err(_)) => Err(Broke::Harness(alloc::format!("{other:?}"))),
        }
    });
}

/// Control: a discriminant taken from the wrong variant is caught by comparing every
/// variant's discriminant with the rule worked by hand.
#[test]
fn control_discriminant_of_the_wrong_variant_is_caught() {
    control(Config::cases(60), Plant::None, Plant::DiscriminantOffByOne, "wrong discriminant", |tape, plant| {
        let mut w = world();
        let n = tape.below(5, "variants") + 1;
        let mut model = AllocVec::new();
        let mut texts: AllocVec<(String, Option<String>)> = AllocVec::new();
        let mut next: i128 = 0;
        for v in 0..n {
            let explicit = tape.coin("explicit").then(|| i128::from(tape.below(41, "value")) - 20);
            let d = explicit.unwrap_or(next);
            model.push(d);
            next = d + 1;
            texts.push((alloc::format!("V{v}"), explicit.map(|e| alloc::format!("{e}"))));
        }
        let shaped: AllocVec<(&str, &[&str], Option<&str>)> = texts.iter().map(|(n, d)| (n.as_str(), &[] as &[&str], d.as_deref())).collect();
        let e = w.enum_("E", Some("i32"), &shaped);
        w.assert_build();
        for (v, (_, d)) in texts.iter().enumerate() {
            if d.is_some() {
                w.eval(&alloc::format!("E_V{v}_DISC")).map_err(|e| Broke::Harness(alloc::format!("{e}")))?;
            }
        }
        let alloc = blaze_own::testing::heap().alloc();
        let layouts = Layouts::new_in(alloc);
        for (v, &want) in (0u32..).zip(&model) {
            match discriminant_with_plant(&w, &layouts, e, v, plant, alloc) {
                Ok(Answer::Done(got)) if got == want => {}
                Ok(Answer::Done(got)) => return Err(Broke::Oracle(alloc::format!("wrong discriminant for variant {v}: {got}, the rule gives {want}"))),
                other @ (Ok(Answer::Need(_)) | Err(_)) => return Err(Broke::Harness(alloc::format!("{other:?}"))),
            }
        }
        Ok(())
    });
}

/// `int_binop` itself refuses what the language refuses, without the pipeline: the oracle's
/// own unit, for a failure that names the operator.
#[test]
fn int_binop_names_the_operator() {
    let r = int_binop(blaze_typeck::BinOp::Add, 255, 1, 8, false, (8, false), Plant::None);
    assert_eq!(r, Err(Refusal::Overflow { op: Op::Add }));
    let _: ItemKey = ItemKey(0);
}

/// Overlapping `Memory::copy` (`to > from && to < from + size`) must preserve the exact `init`
/// bitmask and relocations without clobbering source bits before reading them, and recycled
/// regions after `kill` must still report `Uninit` on unwritten bytes (zero-memset safety).
#[test]
fn overlapping_memory_copy_preserves_init_and_relocs() -> Result<(), Refusal<'static>> {
    use crate::mem::{Memory, Origin, Pointer, Scalar};
    let alloc = blaze_own::testing::heap().alloc();
    let mut mem = Memory::new_in(4096, alloc);

    // 1. Overlapping forward copy (to > from && to < from + size) with init/uninit holes.
    // Layout of 16 bytes: init at offsets 0, 2, 4; uninit at 1, 3, 5..16.
    // Copy [0..8] -> [2..10]: expected init at 2, 4, 6; uninit at 3, 5, 7, 8, 9.
    let id = mem.allocate(16, 3, true, Origin::Local)?;
    let base = Pointer { alloc: id, offset: 0 };
    mem.write(base.at(0), 1, Scalar::Int(0x11))?;
    mem.write(base.at(2), 1, Scalar::Int(0x22))?;
    mem.write(base.at(4), 1, Scalar::Int(0x33))?;
    mem.copy(base.at(0), base.at(2), 8)?;
    assert_eq!(mem.read(base.at(2), 1), Ok(Scalar::Int(0x11)));
    assert_eq!(mem.read(base.at(3), 1), Err(Refusal::Uninit { offset: 3 }));
    assert_eq!(mem.read(base.at(4), 1), Ok(Scalar::Int(0x22)));
    assert_eq!(mem.read(base.at(5), 1), Err(Refusal::Uninit { offset: 5 }));
    assert_eq!(mem.read(base.at(6), 1), Ok(Scalar::Int(0x33)));
    assert_eq!(mem.read(base.at(7), 1), Err(Refusal::Uninit { offset: 7 }));
    assert_eq!(mem.read(base.at(8), 1), Err(Refusal::Uninit { offset: 8 }));
    assert_eq!(mem.read(base.at(9), 1), Err(Refusal::Uninit { offset: 9 }));

    // 2. Overlapping copy with relocations + sorted reloc lookup.
    let target = mem.allocate(8, 3, false, Origin::Data)?;
    let buf = mem.allocate(32, 3, true, Origin::Local)?;
    let bp = Pointer { alloc: buf, offset: 0 };
    let ptr_val = Scalar::Ptr(Pointer { alloc: target, offset: 4 });
    mem.write(bp.at(0), 8, ptr_val)?;
    mem.write(bp.at(16), 8, Scalar::Ptr(Pointer { alloc: target, offset: 0 }))?;
    // Forward overlap: [0..16] -> [8..24] (shifts reloc from 0 -> 8, overwrites old reloc at 16).
    mem.copy(bp.at(0), bp.at(8), 16)?;
    assert_eq!(mem.read(bp.at(8), 8), Ok(ptr_val));
    assert_eq!(mem.read(bp.at(16), 8), Err(Refusal::Uninit { offset: 16 }));
    assert_eq!(mem.relocs(buf)?, &[(0, target), (8, target)]);

    // 3. Zero-memset recycle: killing `buf` and reallocating reuses heap bytes, but `init`
    //    guards all reads and `zero_unwritten` clears stale bytes.
    let dirty = mem.allocate(16, 0, true, Origin::Local)?;
    let dp = Pointer { alloc: dirty, offset: 0 };
    mem.write(dp, 8, Scalar::Int(0xDEAD_BEEF_CAFE_BABE))?;
    mem.kill(dirty);
    let fresh = mem.allocate(16, 0, true, Origin::Local)?;
    let fp = Pointer { alloc: fresh, offset: 0 };
    assert_eq!(mem.read(fp, 1), Err(Refusal::Uninit { offset: 0 }));
    assert_eq!(mem.read(fp.at(1), 2), Err(Refusal::Uninit { offset: 1 }));
    mem.write(fp.at(2), 2, Scalar::Int(0x1234))?;
    assert_eq!(mem.read(fp.at(2), 2), Ok(Scalar::Int(0x1234)));
    let mut out = [0xFFu8; 16];
    out.copy_from_slice(mem.bytes(fresh)?);
    assert_eq!(mem.zero_unwritten(fresh, &mut out), Ok(()));
    assert_eq!(&out[0..4], &[0, 0, 0x34, 0x12]);
    Ok(())
}

/// Each call borrows a receiver and a frame-local array. Retaining even one
/// array temporary per call would exhaust the budget after 64 iterations.
#[test]
fn repeated_const_calls_release_borrowed_arrays() {
    let mut w = world();
    w.str_method("widen", "u32", "{ 1u32 }");
    w.set_kind("widen", crate::FnKind::Const);
    w.const_fn("step", &[("n", "u32")], "u32", r#"{ let a = [n; 16]; (&a)[15] + "x".widen() }"#);
    w.konst("COUNT", "u32", "{ let mut n = 0u32; while n < 2000 { n = step(n); } n }");
    w.limits.memory = 4096;
    w.limits.steps = 1_000_000;
    w.assert_build();
    assert_eq!(eval_int(&mut w, "COUNT"), Ok(2000));
}

#[test]
fn repeated_shared_array_promotion_fits_in_a_small_budget() {
    let mut w = world();
    w.konst("COUNT", "u32", "{ let mut i = 0u32; while i < 200 { &[1u8; 64]; i += 1; } i }");
    w.limits = Limits { memory: 4096, ..Limits::DEFAULT };
    w.assert_build();
    assert_eq!(eval_int(&mut w, "COUNT"), Ok(200));
}

#[test]
fn identity_does_not_pin_its_callers_array_temporary() {
    // Exercise both an allocation-free return and a return that scans local allocations.
    for body in ["{ r }", "{ let local = [r[0]; 16]; r }"] {
        let mut w = world();
        w.const_fn("identity", &[("r", "&[i32; 16]")], "&[i32; 16]", body);
        w.const_fn("step", &[("n", "i32")], "i32", "{ identity(&[n; 16])[15] + 1 }");
        w.konst("COUNT", "i32", "{ let mut n = 0i32; while n < 2000 { n = step(n); } n }");
        w.limits.memory = 4096;
        w.limits.steps = 1_000_000;
        w.assert_build();
        assert_eq!(eval_int(&mut w, "COUNT"), Ok(2000), "{body}");
    }
}

#[test]
fn callee_at_zero_allocation_floor_releases_local_pointer_targets() -> Result<(), String> {
    let mut w = world();
    w.const_fn("step", &[("n", "u32")], "u32", "{ let refs = [&[n; 16]]; refs[0][0] }");
    // A scalar argument leaves the heap empty when the callee starts.
    let item = w.konst("VALUE", "u32", "step(42u32)");
    assert_integer_and_alloc_count(&mut w, item, 42, 1)
}

#[test]
fn repeated_calls_share_one_promotion_per_site() -> Result<(), String> {
    let mut w = world();
    w.const_fn("one", &[], "&'static i32", "{ &11i32 }");
    w.const_fn("step", &[("n", "i32")], "i32", "{ n + *one() }");
    let item = w.konst("COUNT", "i32", "{ let mut n = 0i32; while n < 22000 { n = step(n); } n }");
    // Retaining four bytes per call would exhaust this budget halfway through.
    w.limits.memory = 4096;
    w.limits.steps = 1_000_000;
    // Only the materialized result and the single promotion in one() remain.
    assert_integer_and_alloc_count(&mut w, item, 22_000, 2)
}

fn assert_integer_and_alloc_count(w: &mut World, item: ItemKey, expected: u128, alloc_count: usize) -> Result<(), String> {
    w.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut layouts = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let mut ground = PortableTys::new_in(alloc);
    match crate::value_of(&*w, &mut layouts, &mut codes, item, blaze_typeck::List::EMPTY, &mut ground, w.limits, alloc) {
        Ok(Answer::Done(record)) => assert_eq!(int_of(&record), Ok(expected)),
        Ok(Answer::Need(need)) => return Err(alloc::format!("unexpected dependency: {need:?}")),
        Err(error) => return Err(alloc::format!("step failed: {error:?}")),
    }
    assert_eq!(codes.alloc_count(), alloc_count);
    Ok(())
}

#[test]
fn frame_local_pointer_chain_reuses_memory() {
    let mut w = world();
    w.const_fn(
        "step",
        &[("n", "u32")],
        "u32",
        "{ let a = [n; 16]; let r = &a; let rr = &r; (**rr)[0] }",
    );
    w.const_fn(
        "count",
        &[("end", "&u32")],
        "u32",
        "{ let mut n = 0u32; while n < *end { n = step(n) + 1; } n }",
    );
    w.konst("COUNT", "u32", "count(&2000u32)");
    // The budget fits only 64 arrays, even before accounting for the references.
    w.limits.memory = 4096;
    w.limits.steps = 1_000_000;
    w.assert_build();
    assert_eq!(eval_int(&mut w, "COUNT"), Ok(2000));
}

#[test]
fn returned_raw_pointer_stays_dangling_after_reallocation() -> Result<(), String> {
    let mut w = world();
    w.const_fn("dangle", &[], "*const i32", "{ let x = 5i32; &raw const x }");
    w.konst(
        "READ",
        "i32",
        "{ let p = dangle(); let a = [42i32; 8]; unsafe { *p + a[0] } }",
    );
    w.assert_build();
    assert_eq!(eval_refusal(&mut w, "READ")?.refusal, Refusal::Dangling);
    Ok(())
}

#[test]
fn raw_borrow_does_not_promote_a_returned_array_temporary() -> Result<(), String> {
    let mut w = world();
    w.const_fn("dangle", &[("n", "i32")], "*const [i32; 1]", "{ &raw const [[n; 1]; 1][0] }");
    w.konst("READ", "i32", "{ let p = dangle(5i32); let a = [42i32; 1]; unsafe { (*p)[0] + a[0] } }");
    w.assert_build();
    assert_eq!(eval_refusal(&mut w, "READ")?.refusal, Refusal::Dangling);
    Ok(())
}

#[test]
fn shared_borrow_of_an_unsafe_cell_temporary_dangles_after_return() -> Result<(), String> {
    let mut w = world();
    let cell = w.strukt("UnsafeCell", &[("value", "i32")]);
    w.unsafe_cell_is(cell);
    w.const_fn("dangle", &[], "*const UnsafeCell", "{ &UnsafeCell { value: 11i32 } as *const UnsafeCell }");
    w.konst("READ", "i32", "{ let p = dangle(); unsafe { (*p).value } }");
    w.assert_build();
    assert_eq!(eval_refusal(&mut w, "READ")?.refusal, Refusal::Dangling);
    Ok(())
}

#[test]
fn shared_borrow_of_a_parameter_dependent_array_dangles_after_return() -> Result<(), String> {
    let mut w = world();
    w.const_fn("f", &[("n", "i32")], "*const [i32; 1]", "{ &[n; 1] as *const [i32; 1] }");
    w.konst("READ", "i32", "{ let p = f(5i32); unsafe { (*p)[0] } }");
    w.assert_build();
    assert_eq!(eval_refusal(&mut w, "READ")?.refusal, Refusal::Dangling);
    Ok(())
}

#[test]
fn promotion_of_a_const_call_requires_promotable_arguments() -> Result<(), String> {
    let mut w = world();
    w.strukt("Cell", &[("value", "i32")]);
    w.const_fn("cell_new", &[("value", "i32")], "Cell", "{ Cell { value } }");
    w.const_fn("literal", &[], "&'static Cell", "{ &cell_new(11i32) }");
    w.const_fn("parameter", &[("n", "i32")], "*const Cell", "{ &cell_new(n) as *const Cell }");
    w.konst("LITERAL", "i32", "(*literal()).value");
    w.konst("PARAMETER", "i32", "{ let p = parameter(11i32); unsafe { (*p).value } }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "LITERAL"), Ok(11));
    assert_eq!(eval_refusal(&mut w, "PARAMETER")?.refusal, Refusal::Dangling);
    Ok(())
}

#[test]
fn assigned_literal_survives_statement_and_return() {
    let mut w = world();
    w.const_fn("assigned", &[], "&'static i32", "{ let mut p = &0i32; p = &11i32; p }");
    w.konst("LOCAL", "i32", "{ let mut p = &0i32; p = &11i32; *p }");
    w.konst("RETURNED", "i32", "*assigned()");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "LOCAL"), Ok(11));
    assert_eq!(eval_int(&mut w, "RETURNED"), Ok(11));
}

#[test]
fn returned_array_keeps_transitive_promotions() {
    let mut w = world();
    w.const_fn(
        "three",
        &[],
        "[&'static &'static i32; 3]",
        "{ [&(&3i32), &(&5i32), &(&10i32)] }",
    );
    w.const_fn("other", &[], "&'static i32", "{ &13i32 }");
    w.konst(
        "SUM",
        "i32",
        "{ let x = &11i32; let a = three(); let y = other(); *x + **a[0] + **a[1] + **a[2] + *y }",
    );
    w.assert_build();
    assert_eq!(eval_int(&mut w, "SUM"), Ok(42));
}

#[test]
fn returned_promoted_references_survive_later_calls() {
    let mut w = world();
    w.const_fn("one", &[], "&'static i32", "{ &11i32 }");
    w.const_fn("two", &[], "(&'static i32, &'static i32)", "{ (&13i32, &18i32) }");
    // The promotion in one() must survive the assignment's statement mark
    // and the return from forward() to the initializer.
    w.const_fn("forward", &[], "&'static i32", "{ let mut p = &0i32; p = one(); p }");
    w.konst("ONE", "&'static i32", "one()");
    w.konst("TWO", "(&'static i32, &'static i32)", "two()");
    w.konst("SUM", "i32", "{ let x = one(); let y = two(); *x + *y.0 + *y.1 }");
    // The assignment ends with Op::Kill before the next call can reuse temporaries.
    w.konst("ASSIGNED", "i32", "{ let mut p = &0i32; p = one(); let y = two(); *p + *y.0 + *y.1 }");
    w.konst("FORWARDED", "i32", "{ let p = forward(); let y = two(); *p + *y.0 + *y.1 }");
    w.konst("INTERNED", "i32", "*ONE + *TWO.0 + *TWO.1");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "SUM"), Ok(42));
    assert_eq!(eval_int(&mut w, "ASSIGNED"), Ok(42));
    assert_eq!(eval_int(&mut w, "FORWARDED"), Ok(42));
    assert_eq!(eval_int(&mut w, "INTERNED"), Ok(42));
}

/// String literals inside a loop must reuse their immutable `Origin::Data` allocation rather
/// than allocating fresh bytes every iteration and tripping `MemoryLimit`.
#[test]
fn str_literal_in_loop_does_not_leak_memory() {
    let mut w = world();
    let s_lit = alloc::format!("\"{}\"", "a".repeat(256));
    let body = alloc::format!(
        "{{ let mut i = 0u32; let mut acc = 0usize; while i < 500 {{ let s: &str = {s_lit}; acc += 1; i += 1; }} acc }}"
    );
    w.konst("LOOP_STR", "usize", &body);
    w.limits.memory = 4096;
    w.assert_build();
    assert_eq!(eval_int(&mut w, "LOOP_STR"), Ok(500));
}

/// `Intrinsic::Offset` must reject overflowing `count * size` and byte offsets exceeding
/// `isize::MAX` with `Refusal::OutOfBounds` instead of panicking.
#[test]
fn offset_intrinsic_overflow_is_refused() {
    let mut w = world();
    let p0 = w.fx.param(0);
    let ptr = w.fx.ty(PNode::Ptr(blaze_typeck::Mutbl::Not, p0));
    let isize_ = w.ty("isize");
    w.intrinsic("offset", 1, &[ptr, isize_], ptr, Intrinsic::Offset);
    w.konst("OVER_MUL", "*const u64", "{ let x = 0u64; offset(&x as *const u64, 9223372036854775807isize) }");
    w.konst("OVER_MIN", "*const u8", "{ let x = 0u8; offset(&x as *const u8, -9223372036854775807isize - 1isize) }");
    w.assert_build();
    assert!(refusal(&mut w, "OVER_MUL").contains("OutOfBounds"));
    assert!(refusal(&mut w, "OVER_MIN").contains("OutOfBounds"));
}

/// `Intrinsic::PtrOffsetFrom` and `Intrinsic::PtrOffsetFromUnsigned` compute element-scaled
/// offsets within one allocation (e.g. `interprocess::os::unix::ud_addr::PATH_OFFSET`), and
/// refuse cross-allocation, ZST, negative unsigned, and non-exact differences.
#[test]
fn ptr_offset_from_and_unsigned_evaluate_and_refuse_invalid() {
    let mut w = world();
    let p0 = w.fx.param(0);
    let ptr = w.fx.ty(PNode::Ptr(blaze_typeck::Mutbl::Not, p0));
    let isize_ = w.ty("isize");
    let usize_ = w.ty("usize");
    w.intrinsic("ptr_offset_from", 1, &[ptr, ptr], isize_, Intrinsic::PtrOffsetFrom);
    w.intrinsic("ptr_offset_from_unsigned", 1, &[ptr, ptr], usize_, Intrinsic::PtrOffsetFromUnsigned);
    w.strukt("Addr", &[("family", "u16"), ("path", "[u8; 8]")]);
    w.konst("POS_U32", "isize", "{ let a = [10u32, 20, 30, 40]; ptr_offset_from(&raw const a[3], &raw const a[1]) }");
    w.konst("NEG_U32", "isize", "{ let a = [10u32, 20, 30, 40]; ptr_offset_from(&raw const a[1], &raw const a[3]) }");
    w.konst("FIELD_OFF", "isize", "{ let s = Addr { family: 1, path: [0; 8] }; ptr_offset_from(&raw const s.path as *const u8, &raw const s as *const u8) }");
    w.konst("UNSIGNED_OK", "usize", "{ let a = [10u32, 20, 30, 40]; ptr_offset_from_unsigned(&raw const a[3], &raw const a[1]) }");
    w.konst("UNSIGNED_NEG", "usize", "{ let a = [10u32, 20, 30, 40]; ptr_offset_from_unsigned(&raw const a[1], &raw const a[3]) }");
    w.konst("DIFF_ALLOC", "isize", "{ let a = 1u32; let b = 2u32; ptr_offset_from(&raw const a, &raw const b) }");
    w.konst("ZST", "isize", "{ let a = (); ptr_offset_from(&raw const a, &raw const a) }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "POS_U32"), Ok(2));
    assert_eq!(eval_int(&mut w, "NEG_U32"), Ok(u128::from(u64::from_ne_bytes((-2i64).to_ne_bytes()))));
    assert_eq!(eval_int(&mut w, "FIELD_OFF"), Ok(2));
    assert_eq!(eval_int(&mut w, "UNSIGNED_OK"), Ok(2));
    assert!(refusal(&mut w, "UNSIGNED_NEG").contains("Overflow"));
    assert!(refusal(&mut w, "DIFF_ALLOC").contains("PointerCompare"));
    assert!(refusal(&mut w, "ZST").contains("DivByZero"));
}

/// The Reference, "Raw borrow operators" (`&raw const`, `&raw mut`): forms a thin or wide raw
/// pointer to a place (locals, struct/tuple fields, array elements, slices/`str`/DST tails,
/// and `static` / `static mut` items) without reading the pointee or requiring a safe
/// reference.
#[test]
fn raw_borrows_of_locals_fields_elements_and_wide_places() {
    let mut w = world();
    let usize_ = w.fx.usize();
    let bytes_ptr = w.ty("*const [u8]");
    let str_ptr = w.ty("*const str");
    w.intrinsic("ptr_metadata_slice", 0, &[bytes_ptr], usize_, Intrinsic::PtrMetadata);
    w.intrinsic("ptr_metadata_str", 0, &[str_ptr], usize_, Intrinsic::PtrMetadata);
    w.strukt("Pair", &[("a", "u32"), ("b", "u32")]);
    w.strukt("Dst", &[("head", "u16"), ("tail", "[u8]")]);
    // Scalar local (restarts from register home to memory slot) & mutable local.
    w.konst("LOCAL_CONST", "u32", "{ let x = 42u32; let p = &raw const x; unsafe { *p } }");
    w.konst("LOCAL_MUT", "u32", "{ let mut x = 10u32; let p = &raw mut x; unsafe { *p = 99; } x }");
    // Uninitialized scalar local initialized through `&raw mut`.
    w.konst("UNINIT_LOCAL", "u32", "{ let mut x: u32; let p = &raw mut x; unsafe { *p = 77; } x }");
    // Struct field, tuple field, and array element raw borrows.
    w.konst(
        "STRUCT_FIELD",
        "u32",
        "{ let mut s = Pair { a: 3, b: 4 }; let pb = &raw mut s.b; unsafe { *pb = 40; } let pa = &raw const s.a; unsafe { *pa + s.b } }",
    );
    w.konst(
        "TUPLE_FIELD",
        "u16",
        "{ let mut t = (1u8, 200u16); let p = &raw mut t.1; unsafe { *p = 300; *(&raw const t.1) } }",
    );
    w.konst(
        "ARRAY_ELEM",
        "u8",
        "{ let mut a = [10u8, 20, 30]; let p = &raw mut a[1]; unsafe { *p = 25; } let q = &raw const a[2]; unsafe { a[1] + *q } }",
    );
    // Wide raw pointers: `[u8]` and `str` keep their length metadata.
    w.konst("BYTES", "[u8; 4]", "[5, 6, 7, 8]");
    w.konst(
        "WIDE_SLICE_LEN",
        "usize",
        "{ let s: &[u8] = &BYTES; let p: *const [u8] = &raw const *s; ptr_metadata_slice(p) }",
    );
    w.konst(
        "WIDE_SLICE_ELEM",
        "u8",
        "{ let mut a = [1u8, 2, 3]; let s: &mut [u8] = &mut a; let p: *mut [u8] = &raw mut *s; unsafe { (*p)[2] = 9; (*(&raw const *p))[2] } }",
    );
    w.konst(
        "WIDE_STR_LEN",
        "usize",
        "{ let s: &str = \"hello\"; let p: *const str = &raw const *s; ptr_metadata_str(p) }",
    );
    // DST struct: `&raw const (*p).tail` keeps length, `&raw const (*p).head` is thin.
    w.konst(
        "DST_TAIL_LEN",
        "usize",
        "{ let s: &[u8] = &BYTES; let d: *const Dst = s as *const [u8] as *const Dst; ptr_metadata_slice(unsafe { &raw const (*d).tail }) }",
    );
    w.konst(
        "DST_HEAD",
        "u16",
        "{ let a = [0x34u8, 0x12, 0x78, 0x56]; let s: &[u8] = &a; let d: *const Dst = s as *const [u8] as *const Dst; unsafe { *(&raw const (*d).head) } }",
    );
    w.assert_build();

    assert_eq!(eval_int(&mut w, "LOCAL_CONST"), Ok(42));
    assert_eq!(eval_int(&mut w, "LOCAL_MUT"), Ok(99));
    assert_eq!(eval_int(&mut w, "UNINIT_LOCAL"), Ok(77));
    assert_eq!(eval_int(&mut w, "STRUCT_FIELD"), Ok(43));
    assert_eq!(eval_int(&mut w, "TUPLE_FIELD"), Ok(300));
    assert_eq!(eval_int(&mut w, "ARRAY_ELEM"), Ok(55));
    assert_eq!(eval_int(&mut w, "WIDE_SLICE_LEN"), Ok(4));
    assert_eq!(eval_int(&mut w, "WIDE_SLICE_ELEM"), Ok(9));
    assert_eq!(eval_int(&mut w, "WIDE_STR_LEN"), Ok(5));
    assert_eq!(eval_int(&mut w, "DST_TAIL_LEN"), Ok(4));
    assert_eq!(eval_int(&mut w, "DST_HEAD"), Ok(0x1234));
}

/// `&raw const (*p).field` / `&raw mut (*p).field` forms the field's address without reading
/// the pointee: uninitialized structs, zero-offset null pointers, and transient dangling raw
/// borrows succeed, while non-zero null offsets, out-of-bounds field projections, escaping
/// dangling pointers, and invalid safe references are refused by name.
#[test]
fn raw_borrow_deref_projection_without_loading_pointee() -> Result<(), String> {
    let mut w = world();
    w.strukt("Pair", &[("a", "u32"), ("b", "u32")]);
    w.const_fn("dangle", &[], "*const u8", "{ let x = 5u8; &raw const x }");
    // Partial initialization through `&raw mut (*p).b`: `s.a` stays uninitialized, never read.
    w.konst(
        "UNINIT_DEREF_FIELD",
        "u32",
        "{ let mut s: Pair; let p = &raw mut s; let pb = unsafe { &raw mut (*p).b }; unsafe { *pb = 123; *pb } }",
    );
    // Null / zero-offset deref raw borrows succeed without reading.
    w.konst("NULL_RAW", "*const u8", "&raw const *(0usize as *const u8)");
    w.konst("NULL_FIELD0", "*const u32", "unsafe { &raw const (*(0usize as *const Pair)).a }");
    // Non-zero offset on a provenance-free pointer is refused.
    w.konst("NULL_FIELD4", "*const u32", "unsafe { &raw const (*(0usize as *const Pair)).b }");
    // Out-of-bounds field projection past a live allocation is refused; one-past-end succeeds.
    w.konst(
        "ONE_PAST_END",
        "bool",
        "{ let x = 1u32; let p = &raw const x as *const Pair; let _pb = unsafe { &raw const (*p).b }; true }",
    );
    w.konst(
        "PAST_END",
        "bool",
        "{ let x = 1u8; let p = &raw const x as *const Pair; let _pb = unsafe { &raw const (*p).b }; true }",
    );
    // Transient dangling raw reborrow succeeds; escaping dangling raw pointer is refused at intern.
    w.konst("TRANSIENT_DANGLE", "u32", "{ let p = dangle(); let _q = &raw const *p; 7 }");
    w.konst("ESCAPING_DANGLE", "*const u8", "{ let p = dangle(); &raw const *p }");
    // Safe references still reject null and dangling pointers immediately.
    w.konst("SAFE_NULL_REF", "u32", "{ let _r: &u8 = unsafe { &*(0usize as *const u8) }; 1 }");
    w.konst("SAFE_DANGLE_REF", "u32", "{ let p = dangle(); let _r: &u8 = unsafe { &*p }; 1 }");
    w.assert_build();

    assert_eq!(eval_int(&mut w, "UNINIT_DEREF_FIELD"), Ok(123));
    let null_raw = w.eval("NULL_RAW").map_err(|e| alloc::format!("NULL_RAW: {e:?}"))?;
    assert_eq!(null_raw.data.allocs[0].bytes.as_slice(), &[0; 8]);
    assert!(null_raw.data.allocs[0].relocs.is_empty());
    let null_f0 = w.eval("NULL_FIELD0").map_err(|e| alloc::format!("NULL_FIELD0: {e:?}"))?;
    assert_eq!(null_f0.data.allocs[0].bytes.as_slice(), &[0; 8]);
    assert!(null_f0.data.allocs[0].relocs.is_empty());
    assert_eq!(eval_refusal(&mut w, "NULL_FIELD4")?.refusal, Refusal::IntAsPointer);
    assert_eq!(eval_int(&mut w, "ONE_PAST_END"), Ok(1));
    assert_eq!(
        eval_refusal(&mut w, "PAST_END")?.refusal,
        Refusal::OutOfBounds { offset: 4, size: 0, len: 1 }
    );
    assert_eq!(eval_int(&mut w, "TRANSIENT_DANGLE"), Ok(7));
    assert_eq!(eval_refusal(&mut w, "ESCAPING_DANGLE")?.refusal, Refusal::Dangling);
    assert_eq!(eval_refusal(&mut w, "SAFE_NULL_REF")?.refusal, Refusal::IntAsPointer);
    assert_eq!(eval_refusal(&mut w, "SAFE_DANGLE_REF")?.refusal, Refusal::Dangling);
    Ok(())
}

#[test]
fn reference_alignment_is_checked_even_without_a_load() -> Result<(), String> {
    let mut w = world();
    let p = w.fx.param(0);
    let ptr = w.fx.ty(PNode::Ptr(blaze_typeck::Mutbl::Not, p));
    let count = w.fx.usize();
    w.intrinsic("offset", 1, &[ptr, count], ptr, Intrinsic::Offset);
    w.stat("A", "[u32; 2]", "[0, 0]");
    w.konst("BAD", "*const u32", "unsafe { offset(&raw const A as *const u8, 1usize) as *const u32 }");
    w.konst("RAW", "*const u32", "unsafe { &raw const *BAD }");
    w.konst("BORROW", "u8", "{ let _r = unsafe { &*BAD }; 7 }");
    w.konst("CAST", "&u32", "unsafe { transmute::<*const u32, &u32>(BAD) }");
    w.assert_build();
    w.eval("RAW").map_err(|e| alloc::format!("raw reborrow permits a misaligned address: {e:?}"))?;
    for name in ["BORROW", "CAST"] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal,
            Refusal::Misaligned { required_log2: 2, actual_log2: 0 });
    }
    Ok(())
}

#[test]
fn reference_extent_is_checked_even_without_a_load() -> Result<(), String> {
    let mut w = world();
    let ptr = w.ty("*const u32");
    let wide = w.ty("*const [u32]");
    let count = w.fx.usize();
    w.intrinsic("offset", 0, &[ptr, count], ptr, Intrinsic::Offset);
    w.intrinsic("aggregate_raw_ptr", 0, &[ptr, count], wide, Intrinsic::AggregateRawPtr);
    w.stat("A", "u32", "1u32 / 0");
    w.konst("VALID", "u8", "{ let _r = &A; 7 }");
    w.konst("END", "u8", "{
        let end = unsafe { offset(&raw const A, 1usize) };
        let _r = unsafe { &*(end as *const u32) };
        7
    }");
    w.konst("CAST_END", "&u32", "unsafe {
        transmute::<*const u32, &u32>(offset(&raw const A, 1usize))
    }");
    w.konst("SLICE", "u8", "{
        let p = aggregate_raw_ptr(&raw const A, 2usize);
        let _r = unsafe { &*p };
        7
    }");
    w.konst("OVERFLOW", "u8", "{
        let p = aggregate_raw_ptr(&raw const A, 0x4000000000000000usize);
        let _r = unsafe { &*p };
        7
    }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "VALID"), Ok(7));
    for name in ["END", "CAST_END"] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal,
            Refusal::OutOfBounds { offset: 4, size: 4, len: 4 });
    }
    assert_eq!(eval_refusal(&mut w, "SLICE")?.refusal,
        Refusal::OutOfBounds { offset: 0, size: 8, len: 4 });
    assert!(matches!(eval_refusal(&mut w, "OVERFLOW")?.refusal,
        Refusal::OutOfBounds { .. }));
    Ok(())
}

#[test]
fn direct_zst_access_requires_a_nonnull_aligned_address() -> Result<(), String> {
    let mut w = world();
    w.konst("GOOD", "[u64; 0]", "unsafe { *(8usize as *const [u64; 0]) }");
    w.konst("REF", "&[u64; 0]", "unsafe { &*(8usize as *const [u64; 0]) }");
    w.konst("BAD_REF", "&[u64; 0]", "unsafe { &*(1usize as *const [u64; 0]) }");
    w.konst("BAD_CAST", "&[u64; 0]", "unsafe { transmute::<usize, &[u64; 0]>(1usize) }");
    w.konst("BAD", "[u64; 0]", "unsafe { *(1usize as *const [u64; 0]) }");
    w.konst("NULL", "[u64; 0]", "unsafe { *(0usize as *const [u64; 0]) }");
    w.konst("STORE", "()", "unsafe { *(8usize as *mut [u64; 0]) = [0u64; 0]; }");
    w.konst("BAD_STORE", "()", "unsafe { *(1usize as *mut [u64; 0]) = [0u64; 0]; }");
    w.assert_build();
    w.eval("GOOD").map_err(|e| alloc::format!("aligned ZST load: {e:?}"))?;
    w.eval("REF").map_err(|e| alloc::format!("aligned ZST reference: {e:?}"))?;
    w.eval("STORE").map_err(|e| alloc::format!("aligned ZST store: {e:?}"))?;
    for name in ["BAD", "NULL", "BAD_STORE", "BAD_REF", "BAD_CAST"] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal, Refusal::IntAsPointer);
    }
    Ok(())
}

#[test]
fn packed_zst_fields_use_the_alignment_of_the_place() {
    let mut w = world();
    let packed = w.strukt("Packed", &[("pad", "u8"), ("z", "[u64; 0]")]);
    w.packed_is(packed);
    w.konst("ACCESS", "u8", "{
        let mut a = Packed { pad: 42, z: [0u64; 0] };
        let p = &raw mut a;
        unsafe { (*p).z = a.z; a.z = (*p).z; }
        a.pad
    }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "ACCESS"), Ok(42));
}

#[test]
fn unloaded_static_projections_use_declared_bounds_without_reading_bytes() -> Result<(), String> {
    let mut w = world();
    w.strukt("Bytes", &[("a", "u8"), ("b", "u8"), ("c", "u8"), ("d", "u8")]);
    // Loading the initializer would fail. Only the declared two-byte layout is needed.
    let item = w.stat("LAZY", "[u8; 2]", "[1u8 / 0, 2]");
    w.konst("BASE", "*const Bytes", "&raw const LAZY as *const Bytes");
    w.konst("INSIDE", "*const u8", "unsafe { &raw const (*BASE).b }");
    w.konst("END", "*const u8", "unsafe { &raw const (*BASE).c }");
    w.konst("PAST", "*const u8", "unsafe { &raw const (*BASE).d }");
    w.assert_build();

    for (name, offset) in [("INSIDE", 1u64), ("END", 2)] {
        let record = w.eval(name).map_err(|e| alloc::format!("{name}: {e:?}"))?;
        assert_eq!(record.data.allocs[0].relocs[0].target, DataTarget::Static(item));
        assert_eq!(record.data.allocs[0].bytes.as_slice(), &offset.to_le_bytes());
    }
    assert_eq!(eval_refusal(&mut w, "PAST")?.refusal, Refusal::OutOfBounds { offset: 3, size: 0, len: 2 });
    Ok(())
}

#[test]
fn repeated_transmutes_share_validation_fuel() -> Result<(), String> {
    let mut w = world();
    w.konst("ONCE", "u8", "{
        let a = [0u8; 512];
        let _one = transmute::<&[u8; 512], &[bool; 512]>(&a);
        7
    }");
    w.konst("TWICE", "u8", "{
        let a = [0u8; 512];
        let _one = transmute::<&[u8; 512], &[bool; 512]>(&a);
        let _two = transmute::<&[u8; 512], &[bool; 512]>(&a);
        7
    }");
    w.assert_build();
    // Room for the repeat, one validation and the surrounding instructions.
    w.limits.steps = 1280;
    assert_eq!(eval_int(&mut w, "ONCE"), Ok(7));
    assert_eq!(eval_refusal(&mut w, "TWICE")?.refusal, Refusal::StepLimit { limit: 1280 });
    w.limits.steps = 2048;
    assert_eq!(eval_int(&mut w, "TWICE"), Ok(7));
    Ok(())
}

#[test]
fn slice_validation_charges_the_length_before_loading_a_static() -> Result<(), String> {
    let mut w = world();
    w.stat("BIG", "[u8; 1048577]", "[0u8; 1048577]");
    w.konst("VIEW", "&[bool]", "transmute::<(&[u8; 1048577], usize), &[bool]>((&BIG, 1048577))");
    w.assert_build();
    assert_eq!(eval_refusal(&mut w, "VIEW")?.refusal,
        Refusal::Unsupported { what: "a value with more than 2^20 parts to validate" });
    assert_eq!(w.record_lookups.get(), 0);
    Ok(())
}

#[test]
fn self_projections_validate_against_the_completed_initializer() -> Result<(), String> {
    let mut w = world();
    w.strukt("Entry", &[("byte", "u8"), ("view", "&bool")]);
    let good = w.stat("GOOD", "Entry", "Entry { byte: 1, view: unsafe { &*(&raw const GOOD.byte as *const bool) } }");
    w.stat("BAD", "Entry", "Entry { byte: 2, view: unsafe { &*(&raw const BAD.byte as *const bool) } }");
    w.assert_build();

    let record = w.eval("GOOD").map_err(|e| alloc::format!("self-projection: {e:?}"))?;
    assert_eq!(record.data.allocs[0].relocs[0].target, DataTarget::Static(good));
    assert_eq!(eval_refusal(&mut w, "BAD")?.refusal, Refusal::InvalidBool { value: 2 });
    Ok(())
}

#[test]
fn self_transmutes_validate_even_discarded_references_after_initialization() -> Result<(), String> {
    let mut w = world();
    w.strukt("Entry", &[("byte", "u8"), ("view", "&bool")]);
    let good = w.stat("GOOD", "Entry", "Entry { byte: 1, view: transmute::<&u8, &bool>(&GOOD.byte) }");
    w.stat("BAD", "Entry", "Entry { byte: 2, view: transmute::<&u8, &bool>(&BAD.byte) }");
    w.stat("DISCARDED", "u8", "{ let _view = transmute::<&u8, &bool>(&DISCARDED); 2 }");
    // Two cold dependencies park the frame after forming the discarded view.
    // Check the completed byte, never the dependency's own result.
    w.konst("TWO", "u8", "2");
    w.konst("ONE", "u8", "1");
    w.stat("RETRY", "u8", "{ let _view = transmute::<&u8, &bool>(&RETRY); TWO - ONE }");
    w.stat("RETRY_BAD", "u8", "{ let _view = transmute::<&u8, &bool>(&RETRY_BAD); TWO * ONE }");
    w.assert_build();

    assert_eq!(eval_int(&mut w, "RETRY"), Ok(1));
    assert_eq!(w.record_lookups.get(), 4, "one miss and one hit for each dependency");
    w.clear_records();
    w.record_lookups.set(0);
    let err = eval_refusal(&mut w, "RETRY_BAD")?;
    assert_eq!(err.constant, w.key("RETRY_BAD"));
    assert_eq!(err.refusal, Refusal::InvalidBool { value: 2 });
    assert_eq!(w.record_lookups.get(), 4);
    for name in ["BAD", "DISCARDED"] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal, Refusal::InvalidBool { value: 2 });
    }
    let record = w.eval("GOOD").map_err(|e| alloc::format!("valid self-transmute: {e:?}"))?;
    assert_eq!(record.data.allocs[0].relocs[0].target, DataTarget::Static(good));
    Ok(())
}

#[test]
fn nonempty_mutable_references_require_writable_storage_at_creation() -> Result<(), String> {
    let mut w = world();
    w.stat("IMMUTABLE_STATIC", "u8", "1");
    w.stat_mut("MUTABLE_STATIC", "u8", "1");
    w.konst("UNLOADED", "u8", "{ let _r = transmute::<&u8, &mut u8>(&IMMUTABLE_STATIC); 7 }");
    w.konst("LOADED", "u8", "{
        let byte = IMMUTABLE_STATIC;
        let _r = transmute::<&u8, &mut u8>(&IMMUTABLE_STATIC);
        byte
    }");
    w.konst("PROMOTED", "u8", "{ let _r = transmute::<&u8, &mut u8>(&1u8); 7 }");
    w.konst("EMPTY", "u8", "{ let _r = transmute::<&(), &mut ()>(&()); 7 }");
    w.konst("LOCAL", "u8", "{
        let mut b = 1u8;
        let shared = &b;
        let previous = *shared;
        let writable = transmute::<&mut u8, &mut u8>(&mut b);
        *writable = previous + 6;
        b
    }");
    w.konst("STATIC_MUT", "u8", "{ let _r = unsafe { transmute::<*mut u8, &mut u8>(&raw mut MUTABLE_STATIC) }; 7 }");
    w.assert_build();

    for name in ["UNLOADED", "LOADED", "PROMOTED"] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal, Refusal::WriteToImmutable);
    }
    for name in ["EMPTY", "LOCAL", "STATIC_MUT"] {
        assert_eq!(eval_int(&mut w, name), Ok(7));
    }
    Ok(())
}

#[test]
fn static_writability_is_confined_to_the_cell_before_and_after_loading() -> Result<(), String> {
    let mut w = world();
    let cell = w.strukt("UnsafeCell", &[("value", "u8")]);
    w.unsafe_cell_is(cell);
    w.strukt("Buffer", &[("data", "u8"), ("cell", "UnsafeCell")]);
    w.stat("BUFFER", "Buffer", "Buffer { data: 7, cell: UnsafeCell { value: 1 } }");
    for (frozen, writable, first) in [
        ("DATA", "CELL", "7u8"),
        ("READ_DATA", "READ_CELL", "BUFFER.data"),
    ] {
        for (name, field) in [(frozen, "data"), (writable, "cell.value")] {
            w.konst(name, "u8", &alloc::format!(
                "{{ let byte = {first}; let _r = transmute::<&u8, &mut u8>(&BUFFER.{field}); byte }}"
            ));
        }
    }
    for (name, field) in [("TEMP_DATA", "data"), ("TEMP_CELL", "cell.value")] {
        w.konst(name, "u8", &alloc::format!(
            "{{ let _r = transmute::<&u8, &mut u8>(&(Buffer {{ data: 7, cell: UnsafeCell {{ value: 1 }} }}).{field}); 7 }}"
        ));
    }
    w.konst("WHOLE", "u8", "{ let _r = transmute::<&Buffer, &mut [u8; 2]>(&BUFFER); 7 }");
    // Even two adjacent cells do not contain the whole range in a single cell.
    w.stat("CELLS", "[UnsafeCell; 2]", "[UnsafeCell { value: 1 }, UnsafeCell { value: 2 }]");
    w.konst("SPANNING", "u8", "{ let _r = transmute::<&[UnsafeCell; 2], &mut [u8; 2]>(&CELLS); 7 }");
    w.assert_build();

    for name in ["DATA", "READ_DATA", "TEMP_DATA", "WHOLE", "SPANNING"] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal, Refusal::WriteToImmutable);
    }
    for name in ["CELL", "READ_CELL", "TEMP_CELL"] {
        assert_eq!(eval_int(&mut w, name), Ok(7));
    }
    Ok(())
}

#[test]
fn discarded_typed_loads_check_reference_addresses_and_metadata() -> Result<(), String> {
    let mut w = world();
    let ptr = w.ty("*const u8");
    let count = w.fx.usize();
    w.intrinsic("offset", 0, &[ptr, count], ptr, Intrinsic::Offset);
    w.const_fn("dangle", &[], "*const u8", "{ let x = 5u8; &raw const x }");
    w.stat("BYTE", "u8", "1");
    w.stat("WORDS", "[u32; 2]", "[0, 0]");
    // The fixture declares the concrete instance Option<&u64>.
    w.enum_("Option", None, &[("None", &[], None), ("Some", &["&u64"], None)]);
    for (name, storage, target) in [
        ("NULL", "0usize", "&u8"),
        ("INTEGER", "1usize", "&u8"),
        ("DANGLING", "dangle()", "&u8"),
        ("MISALIGNED", "unsafe { offset(&raw const WORDS as *const u8, 1usize) }", "&u32"),
        ("ONE_PAST", "unsafe { offset(&raw const BYTE, 1usize) }", "&u8"),
        ("FROZEN", "&raw const BYTE", "&mut u8"),
        ("EMPTY", "1usize", "&mut ()"),
        ("NULL_SLICE", "(0usize, 0usize)", "&[u8]"),
        ("LONG_SLICE", "(&raw const BYTE, 2usize)", "&[u8]"),
        ("DANGLING_SLICE", "(dangle(), 1usize)", "&[u8]"),
        ("MISALIGNED_SLICE", "(unsafe { offset(&raw const WORDS as *const u8, 1usize) }, 1usize)", "&[u32]"),
        ("FROZEN_SLICE", "(&raw const BYTE, 1usize)", "&mut [u8]"),
        ("BAD_SLICE_LEN", "(&raw const BYTE, &raw const BYTE)", "&[u8]"),
        ("BAD_STR_LEN", "(&raw const BYTE, &raw const BYTE)", "&str"),
        ("SLICE", "(&raw const BYTE, 1usize)", "&[u8]"),
        ("PAIR", "(0u64, 2u64)", "(u64, u64)"),
        ("NONE", "0usize", "Option"),
        ("SOME", "&42u64", "Option"),
    ] {
        w.konst(name, "u8", &alloc::format!(
            "{{ let bits = {storage}; let _r = unsafe {{ *(&raw const bits as *const {target}) }}; 7 }}"
        ));
    }
    w.assert_build();

    for name in ["NULL", "NULL_SLICE"] {
        assert!(matches!(eval_refusal(&mut w, name)?.refusal, Refusal::InvalidRange { value: 0, .. }));
    }
    for (name, expected) in [
        ("INTEGER", Refusal::IntAsPointer),
        ("DANGLING", Refusal::Dangling),
        ("MISALIGNED", Refusal::Misaligned { required_log2: 2, actual_log2: 0 }),
        ("ONE_PAST", Refusal::OutOfBounds { offset: 1, size: 1, len: 1 }),
        ("FROZEN", Refusal::WriteToImmutable),
        ("LONG_SLICE", Refusal::OutOfBounds { offset: 0, size: 2, len: 1 }),
        ("DANGLING_SLICE", Refusal::Dangling),
        ("MISALIGNED_SLICE", Refusal::Misaligned { required_log2: 2, actual_log2: 0 }),
        ("FROZEN_SLICE", Refusal::WriteToImmutable),
        ("BAD_SLICE_LEN", Refusal::PointerAsInt),
        ("BAD_STR_LEN", Refusal::PointerAsInt),
    ] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal, expected, "{name}");
    }
    for name in ["EMPTY", "SLICE", "PAIR", "NONE", "SOME"] {
        assert_eq!(eval_int(&mut w, name), Ok(7), "{name}");
    }
    Ok(())
}

#[test]
fn a_reference_to_a_reinterpreted_static_checks_its_bytes() -> Result<(), String> {
    let mut w = world();
    w.stat("BYTE", "u8", "2");
    w.konst("BAD", "&bool", "transmute::<&u8, &bool>(&BYTE)");
    w.konst("GOOD", "&u8", "&BYTE");
    w.assert_build();

    assert_eq!(eval_refusal(&mut w, "BAD")?.refusal, Refusal::InvalidBool { value: 2 });
    w.eval("GOOD").map_err(|e| alloc::format!("same byte is a valid u8: {e:?}"))?;
    Ok(())
}

#[test]
fn decoded_mutable_static_supports_offsets_and_empty_copies_only() -> Result<(), String> {
    let mut w = world();
    let p = w.fx.param(0);
    let src = w.fx.ty(PNode::Ptr(blaze_typeck::Mutbl::Not, p));
    let dst = w.fx.ty(PNode::Ptr(blaze_typeck::Mutbl::Mut, p));
    let count = w.fx.usize();
    let unit = w.ty("()");
    // The fixture exposes pointer add through its underlying unsigned offset intrinsic.
    w.intrinsic("offset", 1, &[src, count], src, Intrinsic::Offset);
    w.intrinsic("copy_nonoverlapping", 1, &[src, dst, count], unit, Intrinsic::CopyNonoverlapping);
    w.stat_mut("S", "[u8; 2]", "[1, 2]");
    // Evaluating this initializer would fail even though its layout is known.
    w.stat("LAZY", "[u8; 2]", "[1u8 / 0, 2]");
    w.konst("LAZY_PTR", "*const u8", "&raw const LAZY as *const u8");
    w.konst("LAZY_EMPTY", "()", "{
        let mut x = 0u8;
        unsafe { copy_nonoverlapping::<u8>(offset(LAZY_PTR, 1usize), &raw mut x, 0) }
    }");
    w.konst("A", "*const u8", "unsafe { &raw const S as *const u8 }");
    w.konst("B", "*const u8", "unsafe { offset(A, 1usize) }");
    w.konst("OOB", "*const u8", "unsafe { offset(A, 3usize) }");
    w.konst("EMPTY", "u8", "{
        let mut x = 42u8;
        unsafe { copy_nonoverlapping::<u8>(A, &raw mut x, 0); }
        x
    }");
    w.konst("READ", "u8", "unsafe { *B }");
    w.konst("WRITE", "()", "unsafe { *(B as *mut u8) = 3; }");
    w.assert_build();
    let item = w.key("S");
    w.eval("LAZY_EMPTY").map_err(|e| alloc::format!("layout without static contents: {e:?}"))?;
    w.eval("A").map_err(|e| alloc::format!("mutable static pointer record: {e:?}"))?;
    let b = w.eval("B").map_err(|e| alloc::format!("in-bounds pointer addition: {e:?}"))?;
    assert_eq!(b.data.allocs[0].relocs[0].target, DataTarget::Static(item));
    assert_eq!(b.data.allocs[0].bytes.as_slice(), &1u64.to_le_bytes());
    assert!(matches!(eval_refusal(&mut w, "OOB")?.refusal, Refusal::OutOfBounds { len: 2, .. }));
    assert_eq!(eval_int(&mut w, "EMPTY"), Ok(42));
    for name in ["READ", "WRITE"] {
        assert_eq!(eval_refusal(&mut w, name)?.refusal, Refusal::MutableStatic { item });
    }
    Ok(())
}

#[test]
fn records_preserve_mutable_static_targets_through_repeated_decoding() -> Result<(), String> {
    let mut w = world();
    w.stat_mut("M", "u32", "7");
    w.stat("S", "u32", "42");
    w.konst("PTR", "*const u32", "unsafe { &raw const M }");
    w.konst("AGAIN", "[*const u32; 3]", "[PTR, &raw const S, PTR]");
    w.konst("BAD", "u32", "unsafe { *AGAIN[2] }");
    w.konst("GOOD", "u32", "unsafe { *AGAIN[1] }");
    w.assert_build();
    let item = w.key("M");
    let immutable = w.key("S");
    let rec = w.eval("AGAIN").map_err(|e| alloc::format!("{e:?}"))?;
    assert_eq!(rec.mut_statics.as_slice(), &[item]);
    assert!(!rec.is_mut_static(immutable));
    assert_eq!(eval_refusal(&mut w, "BAD")?.refusal, Refusal::MutableStatic { item });
    assert_eq!(eval_int(&mut w, "GOOD"), Ok(42));
    Ok(())
}

#[test]
fn record_padding_is_still_uninitialized_after_copying() -> Result<(), String> {
    let mut w = world();
    w.strukt("Pad", &[("a", "u8"), ("b", "u16")]);
    w.konst("PAD", "Pad", "Pad { a: 0, b: 42 }");
    w.konst("COPY_PAD", "Pad", "PAD");
    w.konst("FIELD", "u16", "COPY_PAD.b");
    w.konst("BITS", "u32", "transmute::<Pad, u32>(COPY_PAD)");
    w.assert_build();
    let rec = w.eval("COPY_PAD").map_err(|e| alloc::format!("{e:?}"))?;
    assert_eq!(rec.data.allocs[0].bytes.as_slice(), &[42, 0, 0, 0]);
    assert_eq!(rec.init_masks[0].as_slice(), &[0b0111]);
    assert_eq!(eval_int(&mut w, "FIELD"), Ok(42));
    assert_eq!(eval_refusal(&mut w, "BITS")?.refusal, Refusal::Uninit { offset: 3 });
    Ok(())
}

/// Raw borrows of `static` and `static mut` items in `static` initializers (the shape of
/// `ANTITHESIS_GUIDANCE_CATALOG`) produce `DataTarget::Static` relocations with the field
/// offset without reading the target static's bytes; reading or writing a `static mut` through
/// the raw pointer is still refused with `Refusal::MutableStatic`.
#[test]
fn raw_borrows_of_statics_in_static_initializers() -> Result<(), String> {
    let mut w = world();
    w.strukt("Pair", &[("a", "u32"), ("b", "u32")]);
    w.strukt("Catalog", &[("id", "u32"), ("ro", "*const u32"), ("rw", "*mut u32"), ("slice", "*const [u8]")]);
    w.stat("S", "Pair", "Pair { a: 1, b: 2 }");
    w.stat_mut("SM", "Pair", "Pair { a: 3, b: 4 }");
    w.stat("ARR", "[u8; 3]", "[9, 8, 7]");
    w.stat(
        "ANTITHESIS_GUIDANCE_CATALOG",
        "Catalog",
        "Catalog { id: 1, ro: &raw const S.b, rw: unsafe { &raw mut SM.b }, slice: &raw const ARR }",
    );
    w.stat("LOCAL_MUT_PTR", "*mut u32", "&raw mut (Pair { a: 5, b: 6 }).b");
    w.konst("READ_SM_RAW", "u32", "unsafe { *(&raw const SM.b) }");
    w.konst("WRITE_SM_RAW", "()", "unsafe { *(&raw mut SM.a) = 99; }");
    w.assert_build();

    let s_key = w.key("S");
    let sm_key = w.key("SM");
    let arr_key = w.key("ARR");
    let cat = w.eval("ANTITHESIS_GUIDANCE_CATALOG").map_err(|e| alloc::format!("ANTITHESIS_GUIDANCE_CATALOG: {e:?}"))?;
    assert_eq!(cat.data.allocs.len(), 1, "only static relocations, no extra local allocs");
    let relocs = &cat.data.allocs[0].relocs;
    assert_eq!(relocs.len(), 3, "ro, rw, and slice pointers");
    assert!(relocs.iter().any(|r| r.target == DataTarget::Static(s_key)));
    assert!(relocs.iter().any(|r| r.target == DataTarget::Static(sm_key)));
    assert!(relocs.iter().any(|r| r.target == DataTarget::Static(arr_key)));
    // Each `.b` pointer relocation carries field offset 4 as its little-endian addend.
    for r in relocs.iter().filter(|r| r.target == DataTarget::Static(s_key) || r.target == DataTarget::Static(sm_key)) {
        let off = usize::try_from(r.offset).map_err(|e| alloc::format!("offset fits usize: {e:?}"))?;
        let addend = u64::from_le_bytes(cat.data.allocs[0].bytes[off..off + 8].try_into().map_err(|e| alloc::format!("8-byte word: {e:?}"))?);
        assert_eq!(addend, 4, "field `b` offset");
    }
    // The slice raw pointer carries length 3 in the word right after its data pointer.
    let slice_reloc = relocs.iter().find(|r| r.target == DataTarget::Static(arr_key)).ok_or("ARR reloc")?;
    let slice_off = usize::try_from(slice_reloc.offset).map_err(|e| alloc::format!("offset fits usize: {e:?}"))?;
    let slice_len = u64::from_le_bytes(cat.data.allocs[0].bytes[slice_off + 8..slice_off + 16].try_into().map_err(|e| alloc::format!("8-byte len: {e:?}"))?);
    assert_eq!(slice_len, 3);

    // `&raw mut` to a local/promoted allocation inside a static marks the target allocation mutable.
    let local_mut = w.eval("LOCAL_MUT_PTR").map_err(|e| alloc::format!("LOCAL_MUT_PTR: {e:?}"))?;
    assert_eq!(local_mut.data.allocs.len(), 2);
    assert_eq!(local_mut.data.allocs[0].relocs[0].target, DataTarget::Local(1));
    assert!(local_mut.data.allocs[1].mutable, "target of `*mut` in a static is writable");

    // Reading or writing a `static mut` through a raw pointer is still refused.
    assert_eq!(eval_refusal(&mut w, "READ_SM_RAW")?.refusal, Refusal::MutableStatic { item: sm_key });
    assert_eq!(eval_refusal(&mut w, "WRITE_SM_RAW")?.refusal, Refusal::MutableStatic { item: sm_key });
    Ok(())
}

/// Trait-object unsizing coercions in `blaze-consteval`:
/// - `&S -> &dyn Tr` (non-ZST concrete struct)
/// - `&Unit -> &dyn Tr` (ZST concrete struct)
/// - `*const S -> *const dyn Tr` and `*mut S -> *mut dyn Tr`
/// - `static CALLSITE: S; static META: Meta = Meta { callsite: &CALLSITE };` (exact `tracing` shape)
/// - `&*x` reborrow preserving vtable metadata + `&dyn Sub -> &dyn Super` upcast
/// - `&Wrap<S> -> &Wrap<dyn Tr>` pointee struct-tail unsizing
#[test]
fn dyn_trait_unsizing_coercions_produce_vtable_relocs() -> Result<(), String> {
    use blaze_ids::ContentId;
    use blaze_own::Alloc;
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{
        Adt, Checked, Expr, Fetch, InferCtx, IntSuffix, LangItem, List, Mutbl, Needs, Outcome, Range, UintTy, UnOp, check,
    };

    use crate::layout::{LayoutFacts, Missing, ReprAttrs, ValidRange};
    use crate::machine::{Codes, value_of};
    use crate::record::{ConstRecord, RecordKey};
    use crate::{ConstWorld, FnKind, Lits, Typed};

    let alloc = blaze_own::testing::heap().alloc();
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 0, AllocVec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unsize = fx.tr("Unsize", 1, AllocVec::new(), &[]);
    fx.lang(LangItem::Unsize, unsize);
    let coerce = fx.tr("CoerceUnsized", 1, AllocVec::new(), &[]);
    fx.lang(LangItem::CoerceUnsized, coerce);
    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let ref_t = fx.r(Mutbl::Not, p0);
    let ref_u = fx.r(Mutbl::Not, p1);
    let ptr_c_t = fx.ty(PNode::Ptr(Mutbl::Not, p0));
    let ptr_c_u = fx.ty(PNode::Ptr(Mutbl::Not, p1));
    let ptr_m_t = fx.ty(PNode::Ptr(Mutbl::Mut, p0));
    let ptr_m_u = fx.ty(PNode::Ptr(Mutbl::Mut, p1));
    let unsize_bound = fx.bound(unsize, &[p0, p1]);
    let imp_ref = fx.imp("coerce_ref", 2, ref_t, Some((coerce, &[ref_u])), &[], AllocVec::from([unsize_bound]));
    fx.unsized_param(imp_ref, 0);
    fx.unsized_param(imp_ref, 1);
    let imp_cptr = fx.imp("coerce_cptr", 2, ptr_c_t, Some((coerce, &[ptr_c_u])), &[], AllocVec::from([unsize_bound]));
    fx.unsized_param(imp_cptr, 0);
    fx.unsized_param(imp_cptr, 1);
    let imp_mptr = fx.imp("coerce_mptr", 2, ptr_m_t, Some((coerce, &[ptr_m_u])), &[], AllocVec::from([unsize_bound]));
    fx.unsized_param(imp_mptr, 0);
    fx.unsized_param(imp_mptr, 1);

    let super_tr = fx.tr("Super", 0, AllocVec::new(), &[]);
    let super_bound = fx.bound(super_tr, &[p0]);
    let sub_tr = fx.tr("Sub", 0, AllocVec::from([super_bound]), &[]);
    let send = fx.tr("Send", 1, AllocVec::new(), &[]);
    fx.auto(send);
    let source = fx.tr("Source", 1, AllocVec::new(), &["Item"]);
    let u32_ = fx.u32();
    let s_adt = fx.tuple_strukt("S", 0, &[u32_]);
    let s_ty = fx.adt(s_adt, &[]);
    let unit_adt = fx.tuple_strukt("Unit", 0, &[]);
    let unit_ty = fx.adt(unit_adt, &[]);
    let wrap_adt = fx.tuple_strukt("Wrap", 1, &[u32_, p0]);
    fx.imp("s_sized", 0, s_ty, Some((sized, &[])), &[], AllocVec::new());
    fx.imp("unit_sized", 0, unit_ty, Some((sized, &[])), &[], AllocVec::new());
    fx.imp("s_super", 0, s_ty, Some((super_tr, &[])), &[], AllocVec::new());
    fx.imp("s_sub", 0, s_ty, Some((sub_tr, &[])), &[], AllocVec::new());
    fx.imp("s_send", 0, s_ty, Some((send, &[])), &[], AllocVec::new());
    fx.imp("s_source", 0, s_ty, Some((source, &[])), &[("Item", u32_)], AllocVec::new());
    fx.imp("unit_super", 0, unit_ty, Some((super_tr, &[])), &[], AllocVec::new());
    let wrap_s = fx.adt(wrap_adt, &[s_ty]);
    fx.imp("wrap_s_sized", 0, wrap_s, Some((sized, &[])), &[], AllocVec::new());
    let u64_ = fx.ty(PNode::Uint(UintTy::U64));
    let inner = fx.adt(wrap_adt, &[u64_]);
    let outer = fx.adt(wrap_adt, &[inner]);
    fx.imp("u64_super", 0, u64_, Some((super_tr, &[])), &[], AllocVec::new());
    fx.imp("inner_sized", 0, inner, Some((sized, &[])), &[], AllocVec::new());
    fx.imp("outer_sized", 0, outer, Some((sized, &[])), &[], AllocVec::new());
    let bool_ty = fx.ty(PNode::Bool);
    let flag_adt = fx.tuple_strukt("AlignedFlag", 0, &[bool_ty]);
    let flag = fx.adt(flag_adt, &[]);
    let inner_flag = fx.adt(wrap_adt, &[flag]);
    let outer_flag = fx.adt(wrap_adt, &[inner_flag]);
    fx.imp("flag_super", 0, flag, Some((super_tr, &[])), &[], AllocVec::new());
    for (name, ty) in [("flag_sized", flag), ("inner_flag_sized", inner_flag), ("outer_flag_sized", outer_flag)] {
        fx.imp(name, 0, ty, Some((sized, &[])), &[], AllocVec::new());
    }

    let ex_super = fx.ty(PNode::ExTrait(super_tr, List::EMPTY));
    let ex_super_list = fx.list(&[ex_super]);
    let dyn_super = fx.ty(PNode::Dynamic(ex_super_list));
    let ex_sub = fx.ty(PNode::ExTrait(sub_tr, List::EMPTY));
    let dyn_sub = fx.t.dynamic(&[ex_sub]).map_err(|e| alloc::format!("Sub: {e:?}"))?;
    let ex_send = fx.ty(PNode::ExAuto(send));
    let dyn_send = fx.t.dynamic(&[ex_super, ex_send]).map_err(|e| alloc::format!("Super + Send: {e:?}"))?;
    let dyn_sub_send = fx.t.dynamic(&[ex_sub, ex_send]).map_err(|e| alloc::format!("Sub + Send: {e:?}"))?;
    let ref_dyn_send = fx.r(Mutbl::Not, dyn_send);
    let ex_source = fx.ty(PNode::ExTrait(source, List::EMPTY));
    let mut source_of = |term| {
        let item = fx.ty(PNode::ExProj {
            trait_: source, name: blaze_typeck::Name::of("Item"), args: List::EMPTY, term,
        });
        fx.t.dynamic(&[ex_source, item])
    };
    let source_u32 = source_of(u32_).map_err(|e| alloc::format!("Source<Item = T>: {e:?}"))?;
    let source_u64 = source_of(u64_).map_err(|e| alloc::format!("Source<Item = T>: {e:?}"))?;

    let ref_dyn_super = fx.r(Mutbl::Not, dyn_super);
    let ptr_c_dyn_super = fx.ty(PNode::Ptr(Mutbl::Not, dyn_super));
    let ptr_m_dyn_super = fx.ty(PNode::Ptr(Mutbl::Mut, dyn_super));
    let wrap_dyn_super = fx.adt(wrap_adt, &[dyn_super]);
    let ref_wrap_dyn = fx.r(Mutbl::Not, wrap_dyn_super);
    let nested_dyn = fx.adt(wrap_adt, &[wrap_dyn_super]);
    let ref_nested_dyn = fx.r(Mutbl::Not, nested_dyn);
    let meta_adt = fx.tuple_strukt("Meta", 0, &[u32_, ref_dyn_super]);
    let meta_ty = fx.adt(meta_adt, &[]);
    fx.imp("meta_sized", 0, meta_ty, Some((sized, &[])), &[], AllocVec::new());

    fx.finish();
    let s_ctor = fx.adt_of(s_adt).ok_or("S adt")?.variants[0].key;
    let wrap_ctor = fx.adt_of(wrap_adt).ok_or("Wrap adt")?.variants[0].key;
    let meta_ctor = fx.adt_of(meta_adt).ok_or("Meta adt")?.variants[0].key;
    fx.use_path("S", blaze_typeck::Def::Fn(s_ctor));
    fx.use_path("Unit", blaze_typeck::Def::Ctor { adt: unit_adt, variant: 0, kind: blaze_typeck::CtorKind::Unit });
    fx.use_path("Wrap", blaze_typeck::Def::Fn(wrap_ctor));
    fx.use_path("Meta", blaze_typeck::Def::Fn(meta_ctor));
    let ctors = [(s_ctor, s_adt), (wrap_ctor, wrap_adt), (meta_ctor, meta_adt)];
    let callsite_item = fx.konst("_callsite_static", s_ty);
    fx.use_path("CALLSITE", blaze_typeck::Def::Static(callsite_item, Mutbl::Not));
    let callsite_mut_item = fx.konst("_callsite_mut_static", s_ty);
    fx.use_path("CALLSITE_MUT", blaze_typeck::Def::Static(callsite_mut_item, Mutbl::Mut));
    let c_non_zst = fx.konst("C_NON_ZST", ref_dyn_super);
    let c_unit = fx.konst("C_UNIT", ref_dyn_super);
    let c_raw_c = fx.konst("C_RAW_C", ptr_c_dyn_super);
    let c_raw_m = fx.konst("C_RAW_M", ptr_m_dyn_super);
    let c_meta = fx.konst("META", meta_ty);
    let c_upcast = fx.konst("C_UPCAST", ref_dyn_super);
    let c_upcast_send = fx.konst("C_UPCAST_SEND", ref_dyn_send);
    let c_tail = fx.konst("C_TAIL", ref_wrap_dyn);
    let c_nested = fx.konst("C_NESTED", ref_dyn_super);
    let c_publish = fx.konst("C_PUBLISH", ref_nested_dyn);
    let c_load = fx.konst("C_LOAD", u32_);
    fx.finish();

    struct DynWorld<'b> {
        fx: &'b Fx,
        item: ItemKey,
        typed: Typed<'b>,
        ctors: &'b [(ItemKey, ItemKey)],
        statics: &'b [ItemKey],
        is_root_static: bool,
    }
    impl LayoutFacts for DynWorld<'_> {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { self.fx.adt_of(key) }
        fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
            let align = (key == self.fx.key_of("AlignedFlag")).then_some(3);
            Ok(ReprAttrs { align, ..ReprAttrs::RUST })
        }
        fn discriminant(&self, _: ItemKey, _: u32) -> Result<Option<i128>, Missing> { Ok(None) }
        fn valid_range(&self, _: ItemKey) -> Result<ValidRange, Missing> { Ok(ValidRange::default()) }
    }
    impl ConstWorld for DynWorld<'_> {
        fn code_signature(&self, _: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
            None
        }

        fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> {
            Ok((item == self.item).then_some(self.typed))
        }
        fn fn_kind(&self, item: ItemKey) -> FnKind {
            let constructor = self.ctors.iter().find(|&&(ctor, _)| ctor == item);
            if let Some(&(_, adt)) = constructor {
                FnKind::Ctor { adt, variant: 0 }
            } else {
                FnKind::NotConst
            }
        }
        fn code_id(&self, item: ItemKey) -> ContentId { ContentId::of("dyn-test", &item.0.to_le_bytes()) }
        fn is_static(&self, item: ItemKey) -> bool {
            self.statics.contains(&item) || (self.is_root_static && item == self.item)
        }
        fn record(&self, _: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> { Err(blaze_typeck::Missing) }
        fn explicit_discriminant(&self, _: ItemKey, _: u32) -> Option<ItemKey> { None }
    }

    let eval_case = |owner: ItemKey, bb: &Bb, root: blaze_typeck::ExprId, lit_text: &str, lit_exprs: (&[blaze_typeck::ExprId], &[Range]), is_root_static: bool, ground: &mut PortableTys<'static>| -> Result<ConstRecord<Alloc<'static>>, Refusal<'static>> {
        let bv = bb.view(owner, root);
        let mut cx = InferCtx::new_in(alloc);
        let checked: Checked<'static> = match check(&bv, &fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => {
                assert!(c.diags.is_empty(), "check diags for {owner:?}: {:?}", c.diags);
                c
            }
            Ok(Outcome::Need(n)) => panic!("check missed {:?}", n.questions),
            Err(e) => panic!("check error: {e:?}"),
        };
        let lits = Lits { text: lit_text, exprs: lit_exprs, pats: (&[], &[]) };
        let typed = Typed::new(bv, &checked, lit_text, lits, ContentId::of("dyn-body", &owner.0.to_le_bytes()));
        let statics = [callsite_item, callsite_mut_item];
        let world = DynWorld { fx: &fx, item: owner, typed, ctors: &ctors, statics: &statics, is_root_static };
        let mut layouts = Layouts::new_in(alloc);
        let mut codes = Codes::new_in(alloc);
        match value_of(&world, &mut layouts, &mut codes, owner, List::EMPTY, ground, Limits::DEFAULT, alloc) {
            Ok(Answer::Done(rec)) => Ok(rec),
            Ok(Answer::Need(n)) => panic!("eval {owner:?} missed {n:?}"),
            Err(e) => Err(e.refusal),
        }
    };

    let mut ground = PortableTys::new_in(alloc);
    let u32_suf = Some(IntSuffix::Uint(UintTy::U32));
    // Bb's general expression builder is private to typeck.
    let expr = |bb: &mut Bb, node| {
        let id = bb.bool();
        bb.exprs[crate::host_index(id.0)] = node;
        id
    };

    // Read a wide pointer through a retyped pointer to its storage. Only the
    // integer escapes, so checking the final record cannot catch a bad load.
    for (from, to, reference) in [
        (dyn_super, dyn_super, false),
        (dyn_super, dyn_sub, false),
        (dyn_super, dyn_super, true),
        (dyn_super, dyn_sub, true),
        (dyn_send, dyn_send, false),
        (dyn_super, dyn_send, false),
        (source_u32, source_u32, false),
        (source_u32, source_u64, false),
    ] {
        let mut bb = Bb::new();
        let from_ty = bb.t.copy_from(fx.t.view(), from, None).map_err(|e| alloc::format!("source object: {e:?}"))?;
        let to_ty = bb.t.copy_from(fx.t.view(), to, None).map_err(|e| alloc::format!("target object: {e:?}"))?;
        let ptr = bb.ty(PNode::Ptr(Mutbl::Not, from_ty));
        let target = if reference {
            bb.ty(PNode::Ref(Mutbl::Not, to_ty))
        } else {
            bb.ty(PNode::Ptr(Mutbl::Not, to_ty))
        };
        let ty = bb.ty(PNode::Ptr(Mutbl::Not, target));
        let site = bb.path(&["CALLSITE"]);
        let raw = expr(&mut bb, Expr::RawRef { mutbl: Mutbl::Not, operand: site });
        let p = bb.bind("p");
        let init = bb.let_(p, Some(ptr), raw);
        let local = bb.local(p);
        let address = expr(&mut bb, Expr::RawRef { mutbl: Mutbl::Not, operand: local });
        let cast = expr(&mut bb, Expr::Cast { operand: address, ty });
        let load = expr(&mut bb, Expr::Unary { op: UnOp::Deref, operand: cast });
        let unused = bb.bind("_unused");
        let discard = bb.let_(unused, Some(target), load);
        let n = bb.int(u32_suf);
        let root = bb.block(&[init, discard], Some(n));
        let result = eval_case(c_load, &bb, root, "7u32", (&[n], &[Range { start: 0, end: 4 }]), false, &mut ground);
        if from == to {
            assert_eq!(int_of(&result.map_err(|e| alloc::format!("matching vtable: {e:?}"))?), Ok(7));
        } else {
            assert_eq!(result.err(), Some(Refusal::Malformed {
                what: "trait-object metadata for a different vtable",
            }));
        }
    }

    // 1. Non-ZST `&S(42) -> &dyn Super`
    let mut bb = Bb::new();
    let v42 = bb.int(u32_suf);
    let s_fn = bb.path(&["S"]);
    let s_val = bb.call(s_fn, &[v42]);
    let root = bb.borrow(Mutbl::Not, s_val);
    let rec = eval_case(c_non_zst, &bb, root, "42u32", (&[v42], &[Range { start: 0, end: 5 }]), false, &mut ground)
        .map_err(|e| alloc::format!("valid dyn coercion: {e:?}"))?;
    assert_eq!(rec.data.allocs.len(), 2);
    assert_eq!(rec.data.allocs[0].bytes.len(), 16);
    assert_eq!(rec.data.allocs[0].relocs.len(), 2);
    assert_eq!(rec.data.allocs[0].relocs[0].offset, 0);
    assert_eq!(rec.data.allocs[0].relocs[0].target, DataTarget::Local(1));
    assert_eq!(rec.data.allocs[0].relocs[1].offset, 8);
    let DataTarget::Vtable(vk) = rec.data.allocs[0].relocs[1].target else { panic!("expected Vtable reloc") };
    assert_eq!(rec.data.allocs[1].bytes.as_slice(), &42u32.to_le_bytes());
    let cv = rec.vtable_named(vk).ok_or("vtable named in ConstRecord::vtables")?;
    assert_eq!(cv.vtable.principal, super_tr);
    assert_eq!(ground.view().node(cv.vtable.concrete), Ok(PNode::Adt(s_adt, List::EMPTY)));

    // 2. ZST `&Unit -> &dyn Super`
    let mut bb = Bb::new();
    let u_val = bb.path(&["Unit"]);
    let root = bb.borrow(Mutbl::Not, u_val);
    let rec = eval_case(c_unit, &bb, root, "", (&[], &[]), false, &mut ground)
        .map_err(|e| alloc::format!("valid dyn coercion: {e:?}"))?;
    assert_eq!(rec.data.allocs.len(), 2);
    assert_eq!(rec.data.allocs[0].bytes.len(), 16);
    assert!(rec.data.allocs[1].bytes.is_empty(), "ZST concrete allocation has 0 bytes");
    let DataTarget::Vtable(vk_u) = rec.data.allocs[0].relocs[1].target else { panic!("expected Vtable reloc") };
    let cv_u = rec.vtable_named(vk_u).ok_or("ZST vtable named")?;
    assert_eq!(cv_u.vtable.principal, super_tr);
    assert_eq!(ground.view().node(cv_u.vtable.concrete), Ok(PNode::Adt(unit_adt, List::EMPTY)));

    // 3. Raw `*const S -> *const dyn Super` and `*mut S -> *mut dyn Super`
    let mut bb = Bb::new();
    let cs_path = bb.path(&["CALLSITE"]);
    let raw_c = expr(&mut bb, Expr::RawRef { mutbl: Mutbl::Not, operand: cs_path });
    let rec = eval_case(c_raw_c, &bb, raw_c, "", (&[], &[]), false, &mut ground)
        .map_err(|e| alloc::format!("valid dyn coercion: {e:?}"))?;
    assert_eq!(rec.data.allocs[0].relocs.len(), 2);
    assert_eq!(rec.data.allocs[0].relocs[0].target, DataTarget::Static(callsite_item));
    assert!(matches!(rec.data.allocs[0].relocs[1].target, DataTarget::Vtable(k) if k == vk));

    let mut bb = Bb::new();
    let csm_path = bb.path(&["CALLSITE_MUT"]);
    let raw_m = expr(&mut bb, Expr::RawRef { mutbl: Mutbl::Mut, operand: csm_path });
    let rec = eval_case(c_raw_m, &bb, raw_m, "", (&[], &[]), false, &mut ground)
        .map_err(|e| alloc::format!("valid dyn coercion: {e:?}"))?;
    assert_eq!(rec.data.allocs[0].relocs.len(), 2);
    assert_eq!(rec.data.allocs[0].relocs[0].target, DataTarget::Static(callsite_mut_item));
    assert!(matches!(rec.data.allocs[0].relocs[1].target, DataTarget::Vtable(k) if k == vk));

    // 4. Exact `tracing` static META shape: `static META: Meta = Meta(5, &CALLSITE)`
    let mut bb = Bb::new();
    let tag5 = bb.int(u32_suf);
    let cs_path = bb.path(&["CALLSITE"]);
    let cs_ref = bb.borrow(Mutbl::Not, cs_path);
    let m_fn = bb.path(&["Meta"]);
    let meta_val = bb.call(m_fn, &[tag5, cs_ref]);
    let rec = eval_case(c_meta, &bb, meta_val, "5u32", (&[tag5], &[Range { start: 0, end: 4 }]), true, &mut ground)
        .map_err(|e| alloc::format!("valid dyn coercion: {e:?}"))?;
    assert_eq!(rec.data.allocs.len(), 1, "META points to static CALLSITE and vtable, no local allocs");
    assert_eq!(rec.data.allocs[0].relocs.len(), 2);
    assert!(rec.data.allocs[0].relocs.iter().any(|r| r.target == DataTarget::Static(callsite_item)));
    assert!(rec.data.allocs[0].relocs.iter().any(|r| r.target == DataTarget::Vtable(vk)));

    // 5. Reborrow and upcast, retaining the target's auto-trait bound.
    for (owner, from, to) in [(c_upcast, dyn_sub, dyn_super), (c_upcast_send, dyn_sub_send, dyn_send)] {
        let mut bb = Bb::new();
        let v9 = bb.int(u32_suf);
        let s_fn = bb.path(&["S"]);
        let s_val = bb.call(s_fn, &[v9]);
        let s_ref = bb.borrow(Mutbl::Not, s_val);
        let p_sub = bb.bind("sub");
        let sub_ty = bb.t.copy_from(fx.t.view(), from, None).map_err(|e| alloc::format!("upcast source: {e:?}"))?;
        let sub_ref = bb.ty(PNode::Ref(Mutbl::Not, sub_ty));
        let s1 = bb.let_(p_sub, Some(sub_ref), s_ref);
        let operand = bb.local(p_sub);
        let derefed = expr(&mut bb, Expr::Unary { op: UnOp::Deref, operand });
        let reborrowed = bb.borrow(Mutbl::Not, derefed);
        let blk = bb.block(&[s1], Some(reborrowed));
        let rec = eval_case(owner, &bb, blk, "9u32", (&[v9], &[Range { start: 0, end: 4 }]), false, &mut ground)
            .map_err(|e| alloc::format!("valid upcast: {e:?}"))?;
        assert_eq!(rec.data.allocs[0].relocs.len(), 2);
        let DataTarget::Vtable(vk_up) = rec.data.allocs[0].relocs[1].target else { panic!("expected upcast Vtable reloc") };
        let named = rec.vtable_named(vk_up).ok_or("upcast vtable")?;
        assert_eq!(named.vtable.principal, super_tr);
        assert_eq!(named.object, ground.copy_from(fx.t.view(), to, None).map_err(|e| alloc::format!("upcast target: {e:?}"))?);
        if to == dyn_super {
            assert_eq!(vk_up, vk, "upcast to Super produces the direct Super vtable");
        }
    }

    // 6. Pointee struct-tail unsizing: `&Wrap<S> -> &Wrap<dyn Super>`
    let mut bb = Bb::new();
    let tag3 = bb.int(u32_suf);
    let v11 = bb.int(u32_suf);
    let s_fn = bb.path(&["S"]);
    let s_val = bb.call(s_fn, &[v11]);
    let w_fn = bb.path(&["Wrap"]);
    let w_val = bb.call(w_fn, &[tag3, s_val]);
    let w_ref = bb.borrow(Mutbl::Not, w_val);
    let rec = eval_case(c_tail, &bb, w_ref, "3u3211u32", (&[tag3, v11], &[Range { start: 0, end: 4 }, Range { start: 4, end: 9 }]), false, &mut ground)
        .map_err(|e| alloc::format!("valid dyn coercion: {e:?}"))?;
    assert_eq!(rec.data.allocs[0].relocs.len(), 2);
    let DataTarget::Vtable(vk_tail) = rec.data.allocs[0].relocs[1].target else { panic!("expected tail Vtable reloc") };
    assert_eq!(vk_tail, vk, "struct-tail unsizing `&Wrap<S> -> &Wrap<dyn Super>` carries `(S, Super)`'s vtable");

    // 7. Both four-byte prefixes must round up to the concrete u64 alignment.
    // let p: &Wrap<Wrap<dyn Super>> = &Wrap(1, Wrap(2, 3u64)); &(*p).1.1
    let nested_value = || {
        let mut bb = Bb::new();
        let a = bb.int(u32_suf);
        let b = bb.int(u32_suf);
        let c = bb.int(Some(IntSuffix::Uint(UintTy::U64)));
        let inner_ctor = bb.path(&["Wrap"]);
        let inner_val = bb.call(inner_ctor, &[b, c]);
        let outer_ctor = bb.path(&["Wrap"]);
        let outer_val = bb.call(outer_ctor, &[a, inner_val]);
        (bb, [a, b, c], outer_val)
    };
    let (mut bb, literals, outer_val) = nested_value();
    let init = bb.borrow(Mutbl::Not, outer_val);
    let nested_ref = bb.t.copy_from(fx.t.view(), ref_nested_dyn, None).map_err(|e| alloc::format!("nested reference: {e:?}"))?;
    let p = bb.bind("p");
    let stmt = bb.let_(p, Some(nested_ref), init);
    let operand = bb.local(p);
    let mut base = expr(&mut bb, Expr::Unary { op: UnOp::Deref, operand });
    for _ in 0..2 {
        base = expr(&mut bb, Expr::TupleField { base, index: 1 });
    }
    let projected = bb.borrow(Mutbl::Not, base);
    let root = bb.block(&[stmt], Some(projected));
    let ranges = [Range { start: 0, end: 4 }, Range { start: 4, end: 8 }, Range { start: 8, end: 12 }];
    let rec = eval_case(c_nested, &bb, root, "1u322u323u64", (&literals, &ranges), false, &mut ground)
        .map_err(|e| alloc::format!("valid dyn coercion: {e:?}"))?;
    let ptr = &rec.data.allocs[0];
    assert_eq!(ptr.relocs[0].target, DataTarget::Local(1));
    assert_eq!(&ptr.bytes[..8], &16u64.to_le_bytes());
    assert_eq!(&rec.data.allocs[1].bytes[16..24], &3u64.to_le_bytes());
    let DataTarget::Vtable(key) = ptr.relocs[1].target else { panic!("projected vtable") };
    let vt = rec.vtable_named(key).ok_or("projected vtable record")?;
    assert_eq!(ground.view().node(vt.vtable.concrete), Ok(PNode::Uint(UintTy::U64)));

    // Publish the whole &Wrap<Wrap<dyn Super>> without projecting its fields.
    // AlignedFlag(bool) has the size and alignment of u64. Neither prefix
    // is a valid bool, so only reading byte 16 accepts the first case.
    let (mut bb, literals, outer_val) = nested_value();
    let flag_wrap = bb.t.copy_from(fx.t.view(), outer_flag, None).map_err(|e| alloc::format!("nested flag: {e:?}"))?;
    let ty = bb.ty(PNode::Ptr(Mutbl::Not, flag_wrap));
    let storage = bb.t.copy_from(fx.t.view(), outer, None).map_err(|e| alloc::format!("nested u64: {e:?}"))?;
    let storage_ptr = bb.ty(PNode::Ptr(Mutbl::Not, storage));
    let borrowed = bb.borrow(Mutbl::Not, outer_val);
    let raw = expr(&mut bb, Expr::Cast { operand: borrowed, ty: storage_ptr });
    let cast = expr(&mut bb, Expr::Cast { operand: raw, ty });
    let place = expr(&mut bb, Expr::Unary { op: UnOp::Deref, operand: cast });
    let root = bb.borrow(Mutbl::Not, place);
    let mut publish = |text: &str| eval_case(c_publish, &bb, root, text, (&literals, &ranges), false, &mut ground);
    let rec = publish("3u324u321u64").map_err(|e| alloc::format!("valid nested bool: {e:?}"))?;
    assert_eq!(publish("3u324u322u64").err(), Some(Refusal::InvalidBool { value: 2 }));
    let relocs = &rec.data.allocs[0].relocs;
    assert_eq!(relocs.len(), 2);
    assert_eq!(relocs[0].offset, 0);
    assert_eq!(relocs[0].target, DataTarget::Local(1));
    assert_eq!(relocs[1].offset, 8);
    let DataTarget::Vtable(key) = relocs[1].target else { panic!("nested vtable") };
    let named = rec.vtable_named(key).ok_or("nested vtable record")?;
    assert_eq!(ground.view().node(named.vtable.concrete), Ok(PNode::Adt(flag_adt, List::EMPTY)));
    assert_eq!(named.object, ground.copy_from(fx.t.view(), dyn_super, None).map_err(|e| alloc::format!("dyn Super: {e:?}"))?);
    assert_eq!(&rec.data.allocs[0].bytes[..8], &0u64.to_le_bytes());
    assert_eq!(rec.data.allocs[1].bytes[16], 1);
    Ok(())
}

/// `offset_of!` through an enum variant (`offset_of_enum`): tuple variants, nested struct-in-enum
/// and enum-in-struct paths, tagged `#[repr(u8)]` layout, niche-encoded layout (`NonNull`-like
/// non-zero field), and a single-present-variant enum with an absent 1-ZST uninhabited variant.
#[test]
fn offset_of_through_enum_variants() -> Result<(), String> {
    let mut w = world();
    w.strukt("Inner", &[("a", "u8"), ("b", "u32")]);
    // Tagged `#[repr(u8)]` enum: tag byte at offset 0, `Inner` (align 4) starts at offset 4.
    w.enum_("Tagged", Some("u8"), &[("Empty", &[], None), ("Pair", &["u8", "u32"], None), ("Wrap", &["Inner"], None)]);
    // Outer struct holding `Tagged` after a `u8` (align 4 -> `Tagged` sits at offset 4).
    w.strukt("Outer", &[("tag", "u8"), ("en", "Tagged")]);
    // Uninhabited 1-ZST enum + single-present-variant enum (`Variants::Single { index: 0 }`).
    w.enum_("Never", None, &[]);
    w.enum_("LiveOrDead", None, &[("Live", &["u32"], None), ("Dead", &["Never"], None)]);
    // Niche-encoded enum: `bool` has a niche so `MaybeBool` fits in 1 byte with `Some.0` at 0.
    w.enum_("MaybeBool", None, &[("None", &[], None), ("Some", &["bool"], None)]);

    w.konst("PAIR_0", "usize", "builtin # offset_of(Tagged, Pair.0)");
    w.konst("PAIR_1", "usize", "builtin # offset_of(Tagged, Pair.1)");
    w.konst("WRAP_A", "usize", "builtin # offset_of(Tagged, Wrap.0.a)");
    w.konst("WRAP_B", "usize", "builtin # offset_of(Tagged, Wrap.0.b)");
    w.konst("OUTER_WRAP_B", "usize", "builtin # offset_of(Outer, en.Wrap.0.b)");
    w.konst("LIVE_0", "usize", "builtin # offset_of(LiveOrDead, Live.0)");
    w.konst("DEAD_0", "usize", "builtin # offset_of(LiveOrDead, Dead.0)");
    w.konst("MAYBE_BOOL_0", "usize", "builtin # offset_of(MaybeBool, Some.0)");
    w.assert_build();

    // `Tagged` with `#[repr(u8)]`: tag at 0, `Pair(u8, u32)` places `u32` (align 4) at 4 and
    // `u8` at 1 (decreasing-alignment order after 1-byte tag) — verify against `Tagged`'s actual
    // variant layout and check nested additivity.
    let pair_0 = eval_int(&mut w, "PAIR_0")?;
    let pair_1 = eval_int(&mut w, "PAIR_1")?;
    assert!(pair_0 >= 1 && pair_1 >= 4 && pair_0 != pair_1, "Tagged::Pair fields follow tag: pair_0={pair_0}, pair_1={pair_1}");

    let wrap_a = eval_int(&mut w, "WRAP_A")?;
    let wrap_b = eval_int(&mut w, "WRAP_B")?;
    assert_eq!(wrap_a, 8, "Inner has b:u32 at 0 and a:u8 at 4, after 4-byte aligned start at 4 => 8");
    assert_eq!(wrap_b, 4, "Inner::b (u32) at offset 0 inside Inner at offset 4 => 4");

    let outer_wrap_b = eval_int(&mut w, "OUTER_WRAP_B")?;
    assert_eq!(outer_wrap_b, wrap_b, "Outer puts en:Tagged (align 4) at 0 and tag:u8 after it");

    assert_eq!(eval_int(&mut w, "LIVE_0"), Ok(0));
    assert_eq!(eval_int(&mut w, "DEAD_0"), Ok(0));
    assert_eq!(eval_int(&mut w, "MAYBE_BOOL_0"), Ok(0));
    Ok(())
}

/// Overloaded `Deref` and `DerefMut` in constants: explicit `*w`, `&*w`, `&mut *w` / `*w = v`,
/// autoderef field access `w.x`, chained deref through `&Wrapper`, unsized target (`[u8]`),
/// absent/pending trait refusals, and non-const `Deref::deref` refusal.
#[test]
fn overloaded_deref_and_deref_mut_in_constants() -> Result<(), String> {
    use blaze_typeck::{LangItem, Mutbl};

    let mut w = world();
    let deref_tr = w.fx.tr("Deref", 1, AllocVec::new(), &["Target"]);
    w.fx.lang(LangItem::Deref, deref_tr);
    let p0 = w.fx.param(0);
    let sup = w.fx.bound(deref_tr, &[p0]);
    let deref_mut_tr = w.fx.tr("DerefMut", 1, AllocVec::from([sup]), &[]);
    w.fx.lang(LangItem::DerefMut, deref_mut_tr);
    let r_p0 = w.fx.r(Mutbl::Not, p0);
    let m_p0 = w.fx.r(Mutbl::Mut, p0);
    let deref_tr_fn = w.fx.trait_fn(deref_tr, "deref", true, &[r_p0], r_p0);
    let deref_mut_tr_fn = w.fx.trait_fn(deref_mut_tr, "deref_mut", true, &[m_p0], m_p0);

    // `Point { x: u32, y: u32 }` wrapped by `Wrap { inner: Point }`.
    let point_k = w.strukt("Point", &[("x", "u32"), ("y", "u32")]);
    let point_ty = w.fx.adt(point_k, &[]);
    let wrap_k = w.strukt("Wrap", &[("inner", "Point")]);
    let wrap_ty = w.fx.adt(wrap_k, &[]);
    w.fx.imp("impl Deref for Wrap", 0, wrap_ty, Some((deref_tr, &[])), &[("Target", point_ty)], AllocVec::new());
    w.fx.imp("impl DerefMut for Wrap", 0, wrap_ty, Some((deref_mut_tr, &[])), &[], AllocVec::new());
    let wrap_deref = w.const_fn("wrap_deref", &[("s", "&Wrap")], "&Point", "{ &s.inner }");
    let wrap_deref_mut = w.const_fn("wrap_deref_mut", &[("s", "&mut Wrap")], "&mut Point", "{ &mut s.inner }");
    w.resolve_to(deref_tr_fn, wrap_k, wrap_deref);
    w.resolve_to(deref_mut_tr_fn, wrap_k, wrap_deref_mut);

    // `SliceBox { data: [u8; 3] }` implementing `Deref<Target = [u8]>` (unsized target!).
    let slice_box_k = w.strukt("SliceBox", &[("data", "[u8; 3]")]);
    let slice_box_ty = w.fx.adt(slice_box_k, &[]);
    let slice_u8_ty = w.ty("[u8]");
    w.fx.imp("impl Deref for SliceBox", 0, slice_box_ty, Some((deref_tr, &[])), &[("Target", slice_u8_ty)], AllocVec::new());
    let slice_box_deref = w.const_fn("slice_box_deref", &[("s", "&SliceBox")], "&[u8]", "{ &s.data }");
    w.resolve_to(deref_tr_fn, slice_box_k, slice_box_deref);

    // `NonConstWrap { v: u32 }` whose `Deref::deref` is NOT `const fn`.
    let nc_k = w.strukt("NonConstWrap", &[("v", "u32")]);
    let nc_ty = w.fx.adt(nc_k, &[]);
    let u32_ty = w.ty("u32");
    w.fx.imp("impl Deref for NonConstWrap", 0, nc_ty, Some((deref_tr, &[])), &[("Target", u32_ty)], AllocVec::new());
    let nc_deref = w.plain_fn("nc_deref", &[("s", "&NonConstWrap")], "&u32", "{ &s.v }");
    w.resolve_to(deref_tr_fn, nc_k, nc_deref);

    // 1. Autoderef field access (`w.x + w.y`) and chained deref (`(&w).x`).
    w.konst("AUTODEREF", "u32", "{ let x = Wrap { inner: Point { x: 10, y: 32 } }; let r = &x; x.x + r.y }");
    // 2. Explicit `*w` (value copy) and `&*w` (place borrow).
    w.konst("EXPLICIT_STAR", "u32", "{ let x = Wrap { inner: Point { x: 7, y: 8 } }; let p = *x; let rp = &*x; p.x + rp.y }");
    // 3. Mutable overloaded deref: `&mut *x`, `x.y = ...`, `*x = ...`.
    w.konst(
        "DEREF_MUT",
        "u32",
        "{ let mut x = Wrap { inner: Point { x: 1, y: 2 } }; (*x).x = 20; (&mut *x).y = 22; x.x + x.y }",
    );
    // 4. Unsized target `[u8]` through `&*sb` and autoderef indexing `sb[2]`.
    w.konst("UNSIZED_TARGET", "u8", "{ let sb = SliceBox { data: [4, 9, 15] }; (&*sb)[1] + sb[2] }");
    // 5. Non-const `Deref::deref` refused as `NotConstFn`.
    w.konst("NON_CONST", "u32", "{ let n = NonConstWrap { v: 5 }; *n }");
    // 6. Separate constant to check `FnTraitMethod::Absent` (`Final` refusal caches its code).
    w.konst("ABSENT_CHECK", "u32", "{ let x = Wrap { inner: Point { x: 1, y: 2 } }; x.x }");
    w.const_fn("maybe_read", &[("take", "bool")], "u32",
        "{ if take { let x = Wrap { inner: Point { x: 1, y: 2 } }; x.x } else { 3 } }");
    w.konst("LEFT", "u32", "4");
    w.konst("RIGHT", "u32", "5");
    w.konst("PENDING_PREFIX", "u32", "maybe_read(false) + LEFT + RIGHT");
    w.assert_build();

    // First verify `FnTraitMethod::Absent` refuses cleanly.
    let e = eval_refusal(&mut w, "ABSENT_CHECK")?;
    assert!(matches!(e.refusal, Refusal::Unsupported { .. }), "expected Unsupported, got {:?}", e.refusal);

    // Next verify `FnTraitMethod::Pending { trait_ }` returns `Refusal::Missing { item: trait_ }`
    // and recompiles cleanly once loaded.
    w.deref = crate::FnTraitMethod::Pending { trait_: deref_tr };
    // The call returns, but its untaken arm leaves replaceable code. Both
    // misses must restart the root, so LEFT is looked up again after RIGHT.
    w.record_lookups.set(0);
    assert_eq!(eval_int(&mut w, "PENDING_PREFIX"), Ok(12));
    assert_eq!(w.record_lookups.get(), 5);
    let e = eval_refusal(&mut w, "AUTODEREF")?;
    assert!(matches!(e.refusal, Refusal::Missing { item, .. } if item == deref_tr), "expected Missing(Deref), got {:?}", e.refusal);

    // Now wire both `Deref::deref` and `DerefMut::deref_mut`.
    w.deref_is(Mutbl::Not, deref_tr_fn);
    w.deref_is(Mutbl::Mut, deref_mut_tr_fn);

    assert_eq!(eval_int(&mut w, "AUTODEREF"), Ok(42));
    assert_eq!(eval_int(&mut w, "EXPLICIT_STAR"), Ok(15));
    assert_eq!(eval_int(&mut w, "DEREF_MUT"), Ok(42));
    assert_eq!(eval_int(&mut w, "UNSIZED_TARGET"), Ok(24));

    let e = eval_refusal(&mut w, "NON_CONST")?;
    assert!(matches!(e.refusal, Refusal::NotConstFn { item } if item == nc_deref), "expected NotConstFn, got {:?}", e.refusal);
    w.blaze_edition(blaze_typeck::BlazeEdition::Blaze2026_11);
    w.fn_effects(nc_deref, blaze_ty::effect_ty::EffectRow::PURE, blaze_air::const_eval_seam::ConstUsingCaps::EMPTY);
    assert_eq!(eval_int(&mut w, "NON_CONST"), Ok(5));
    Ok(())
}

/// The Reference, "Literal patterns": a byte-string literal pattern `b"..."` matches `&[u8]`
/// (as a wide pointer `(ptr, len)`), `&[u8; N]` (by value of its `N` bytes, never pointer
/// address), and `&str` / `&CStr` continue to match by length and bytes; a byte-string
/// expression coerced to `&[u8]` still widens once via `AdjustKind::Unsize`.
#[test]
fn byte_string_and_string_literal_patterns() {
    let mut w = world();
    let cstr = w.strukt("CStr", &[("inner", "[i8]")]);
    w.fx.lang(blaze_typeck::LangItem::CStr, cstr);

    // Core's `str::as_bytes`: `&str` and `&[u8]` share layout `(ptr, len)`.
    w.const_fn("as_bytes", &[("s", "&str")], "&[u8]", "{ transmute(s) }");

    // 1. `const fn` matching `s.as_bytes()` (`&[u8]`) against `b"newfunc"`, `b""`, same-length
    //    non-matching `b"abcdefg"`, different-length `b"hi"`, and an or-pattern.
    w.const_fn(
        "classify_bytes",
        &[("s", "&str")],
        "u32",
        r#"{
            match as_bytes(s) {
                b"newfunc" => 1,
                b"" => 2,
                b"abcdefg" => 3,
                b"hi" | b"yo" => 4,
                _ => 9,
            }
        }"#,
    );
    w.konst("SLICE_MATCH", "u32", r#"classify_bytes("newfunc")"#);
    w.konst("SLICE_EMPTY", "u32", r#"classify_bytes("")"#);
    w.konst("SLICE_SAME_LEN_MISS", "u32", r#"classify_bytes("newfunx")"#);
    w.konst("SLICE_DIFF_LEN_MISS", "u32", r#"classify_bytes("longer_string")"#);
    w.konst("SLICE_OR_SECOND", "u32", r#"classify_bytes("yo")"#);
    w.konst("SLICE_SAME_LEN_HIT", "u32", r#"classify_bytes("abcdefg")"#);

    // 2. `const fn` matching `&[u8; 3]` against `b"abc"` (matching + non-matching) and `&[u8; 0]`
    //    against `b""`.
    w.const_fn(
        "match_arr3",
        &[("x", "&[u8; 3]")],
        "u32",
        r#"{
            match x {
                b"abc" => 10,
                b"xyz" => 20,
                _ => 30,
            }
        }"#,
    );
    w.const_fn("match_arr0", &[("x", "&[u8; 0]")], "u32", r#"{ match x { b"" => 7, _ => 0 } }"#);
    w.konst("ARR3_HIT", "u32", r#"match_arr3(&[b'a', b'b', b'c'])"#);
    w.konst("ARR3_HIT2", "u32", r#"match_arr3(b"xyz")"#);
    w.konst("ARR3_MISS", "u32", r#"match_arr3(b"abd")"#);
    w.konst("ARR0_HIT", "u32", r#"match_arr0(&[])"#);

    // 3. `const fn` matching `&str` against `"hello"` and `""`.
    w.const_fn(
        "match_str",
        &[("s", "&str")],
        "u32",
        r#"{ match s { "hello" => 11, "" => 22, _ => 33 } }"#,
    );
    w.konst("STR_HIT", "u32", r#"match_str("hello")"#);
    w.konst("STR_EMPTY", "u32", r#"match_str("")"#);
    w.konst("STR_MISS", "u32", r#"match_str("world")"#);

    // 4. `const fn` matching `&CStr` against `c"hi"` and `c""`.
    w.const_fn(
        "match_cstr",
        &[("s", "&CStr")],
        "u32",
        r#"{ match s { c"hi" => 41, c"" => 42, _ => 43 } }"#,
    );
    w.konst("CSTR_HIT", "u32", r#"match_cstr(c"hi")"#);
    w.konst("CSTR_EMPTY", "u32", r#"match_cstr(c"")"#);
    w.konst("CSTR_MISS", "u32", r#"match_cstr(c"no")"#);

    // 5. Expression `let s: &[u8] = b"hello";` inside `const fn` (no double-widening!).
    w.const_fn(
        "coerce_bstr",
        &[],
        "u32",
        r#"{
            let s: &[u8] = b"hello";
            match s {
                b"hello" => (s[0] as u32) * 1000 + (s[4] as u32),
                _ => 0,
            }
        }"#,
    );
    w.konst("EXPR_COERCE", "u32", "coerce_bstr()");

    w.assert_build();

    assert_eq!(eval_int(&mut w, "SLICE_MATCH"), Ok(1));
    assert_eq!(eval_int(&mut w, "SLICE_EMPTY"), Ok(2));
    assert_eq!(eval_int(&mut w, "SLICE_SAME_LEN_MISS"), Ok(9));
    assert_eq!(eval_int(&mut w, "SLICE_DIFF_LEN_MISS"), Ok(9));
    assert_eq!(eval_int(&mut w, "SLICE_OR_SECOND"), Ok(4));
    assert_eq!(eval_int(&mut w, "SLICE_SAME_LEN_HIT"), Ok(3));

    assert_eq!(eval_int(&mut w, "ARR3_HIT"), Ok(10));
    assert_eq!(eval_int(&mut w, "ARR3_HIT2"), Ok(20));
    assert_eq!(eval_int(&mut w, "ARR3_MISS"), Ok(30));
    assert_eq!(eval_int(&mut w, "ARR0_HIT"), Ok(7));

    assert_eq!(eval_int(&mut w, "STR_HIT"), Ok(11));
    assert_eq!(eval_int(&mut w, "STR_EMPTY"), Ok(22));
    assert_eq!(eval_int(&mut w, "STR_MISS"), Ok(33));

    assert_eq!(eval_int(&mut w, "CSTR_HIT"), Ok(41));
    assert_eq!(eval_int(&mut w, "CSTR_EMPTY"), Ok(42));
    assert_eq!(eval_int(&mut w, "CSTR_MISS"), Ok(43));

    assert_eq!(eval_int(&mut w, "EXPR_COERCE"), Ok(u128::from(b'h') * 1000 + u128::from(b'o')));
}

/// Or-pattern bindings (`Reason::A(ed, _) | Reason::B(ed, _) | Reason::C(ed, _) => Some(ed)`):
/// every alternative must write into the canonical first binding's home (both memory-resident
/// enums like `Edition` and scalar register bindings like `u32`). Previously alternatives 2+
/// wrote into distinct slots, leaving alternative 1's slot uninitialized (`Refusal::Uninit`).
#[test]
fn or_pattern_bindings_share_one_home_across_alternatives() {
    let mut w = world();
    w.enum_(
        "Edition",
        Some("u8"),
        &[("E2015", &[], Some("0")), ("E2018", &[], Some("1")), ("E2021", &[], Some("2")), ("E2024", &[], Some("3"))],
    );
    w.enum_(
        "OptEd",
        None,
        &[("None", &[], None), ("Some", &["Edition"], None)],
    );
    w.enum_(
        "Reason",
        None,
        &[
            ("A", &["Edition", "u32"], None),
            ("B", &["Edition", "u32"], None),
            ("C", &["Edition", "u32"], None),
            ("Other", &["u32"], None),
        ],
    );
    w.const_fn(
        "reason_edition",
        &[("r", "Reason")],
        "OptEd",
        "{ match r { Reason::A(ed, _) | Reason::B(ed, _) | Reason::C(ed, _) => OptEd::Some(ed), Reason::Other(_) => OptEd::None } }",
    );
    w.const_fn(
        "reason_code",
        &[("r", "Reason")],
        "u32",
        "{ match r { Reason::A(_, n) | Reason::B(_, n) | Reason::C(_, n) | Reason::Other(n) => n } }",
    );
    w.const_fn(
        "ed_num",
        &[("r", "Reason")],
        "u8",
        "{ match reason_edition(r) { OptEd::Some(e) => e as u8, OptEd::None => 99 } }",
    );
    w.konst("ED_A", "u8", "ed_num(Reason::A(Edition::E2015, 10))");
    w.konst("ED_B", "u8", "ed_num(Reason::B(Edition::E2018, 20))");
    w.konst("ED_C", "u8", "ed_num(Reason::C(Edition::E2024, 30))");
    w.konst("ED_OTHER", "u8", "ed_num(Reason::Other(40))");
    w.konst("CODE_A", "u32", "reason_code(Reason::A(Edition::E2015, 10))");
    w.konst("CODE_B", "u32", "reason_code(Reason::B(Edition::E2018, 20))");
    w.konst("CODE_C", "u32", "reason_code(Reason::C(Edition::E2024, 30))");
    w.konst("CODE_OTHER", "u32", "reason_code(Reason::Other(40))");
    w.assert_build();

    assert_eq!(eval_int(&mut w, "ED_A"), Ok(0));
    assert_eq!(eval_int(&mut w, "ED_B"), Ok(1));
    assert_eq!(eval_int(&mut w, "ED_C"), Ok(3));
    assert_eq!(eval_int(&mut w, "ED_OTHER"), Ok(99));
    assert_eq!(eval_int(&mut w, "CODE_A"), Ok(10));
    assert_eq!(eval_int(&mut w, "CODE_B"), Ok(20));
    assert_eq!(eval_int(&mut w, "CODE_C"), Ok(30));
    assert_eq!(eval_int(&mut w, "CODE_OTHER"), Ok(40));
}

#[test]
fn const_unstable_callee_denied_and_allowed_by_feature_or_attr() -> Result<(), String> {
    // 1. Calling a `#[rustc_const_unstable(feature = "foo")]` const fn without the feature
    //    must be refused with `Refusal::UnstableConstFn`.
    let mut w = world();
    let unstable = w.const_fn("unstable_foo", &[], "u32", "{ 42 }");
    w.set_const_unstable(unstable, "foo", Some("bar"));
    w.const_fn("caller", &[], "u32", "{ unstable_foo() }");
    w.konst("K", "u32", "caller()");
    w.assert_build();
    let err = eval_refusal(&mut w, "K")?;
    assert!(
        err.refusal
            == Refusal::UnstableConstFn { item: unstable, feature: blaze_typeck::Name::of("foo") }
    );

    // 2. Adding `#[rustc_allow_const_fn_unstable(foo)]` on `caller` allows the call.
    let mut w2 = world();
    let unstable2 = w2.const_fn("unstable_foo", &[], "u32", "{ 42 }");
    w2.set_const_unstable(unstable2, "foo", Some("bar"));
    let caller2 = w2.const_fn("caller", &[], "u32", "{ unstable_foo() }");
    w2.allow_const_fn_unstable(caller2, "foo");
    w2.konst("K", "u32", "caller()");
    w2.assert_build();
    assert!(eval_int(&mut w2, "K") == Ok(42));

    // 3. Enabling `#![feature(foo)]` on the crate allows the call.
    let mut w3 = world();
    let unstable3 = w3.const_fn("unstable_foo", &[], "u32", "{ 42 }");
    w3.set_const_unstable(unstable3, "foo", Some("bar"));
    w3.enable_feature("foo");
    w3.const_fn("caller", &[], "u32", "{ unstable_foo() }");
    w3.konst("K", "u32", "caller()");
    w3.assert_build();
    assert!(eval_int(&mut w3, "K") == Ok(42));

    // 4. Enabling `implied_by = "bar"` allows the call.
    let mut w4 = world();
    let unstable4 = w4.const_fn("unstable_foo", &[], "u32", "{ 42 }");
    w4.set_const_unstable(unstable4, "foo", Some("bar"));
    w4.enable_feature("bar");
    w4.const_fn("caller", &[], "u32", "{ unstable_foo() }");
    w4.konst("K", "u32", "caller()");
    w4.assert_build();
    assert!(eval_int(&mut w4, "K") == Ok(42));

    // 5. `#![feature(staged_api)]` allows the call.
    let mut w5 = world();
    let unstable5 = w5.const_fn("unstable_foo", &[], "u32", "{ 42 }");
    w5.set_const_unstable(unstable5, "foo", None);
    w5.set_staged_api(true);
    w5.const_fn("caller", &[], "u32", "{ unstable_foo() }");
    w5.konst("K", "u32", "caller()");
    w5.assert_build();
    assert!(eval_int(&mut w5, "K") == Ok(42));

    // 6. Calling a non-const fn still fails with `Refusal::NotConstFn`.
    let mut w6 = world();
    let plain = w6.plain_fn("plain_rt", &[], "u32", "{ 7 }");
    w6.konst("K_NC", "u32", "plain_rt()");
    w6.assert_build();
    let err6 = eval_refusal(&mut w6, "K_NC")?;
    assert!(err6.refusal == Refusal::NotConstFn { item: plain });
    Ok(())
}

#[test]
fn invalid_widths_and_signed_division_boundaries_are_refused() {
    use blaze_typeck::BinOp;
    for width in [0, 129, u32::MAX] {
        assert!(matches!(
            int_binop(BinOp::Shl, 1, 0, width, false, (8, false), Plant::None),
            Err(Refusal::Malformed { .. })
        ));
    }
    for (op, expected) in [(BinOp::Div, Op::Div), (BinOp::Rem, Op::Rem)] {
        assert_eq!(
            int_binop(op, 1u128 << 127, u128::MAX, 128, true, (128, true), Plant::None),
            Err(Refusal::Overflow { op: expected })
        );
    }
    // Nonzero padding does not make a zero divisor nonzero.
    for signed in [false, true] {
        assert_eq!(int_binop(BinOp::Div, 1, 256, 8, signed, (8, signed), Plant::None), Err(Refusal::DivByZero));
        assert_eq!(int_binop(BinOp::Rem, 1, 256, 8, signed, (8, signed), Plant::None), Err(Refusal::RemByZero));
    }
    assert!(matches!(
        int_binop(BinOp::Shr, 1, 128, 128, false, (32, false), Plant::None),
        Err(Refusal::ShiftTooFar { amount: 128, bits: 128 })
    ));
}

#[test]
fn long_float_literal_rounds_without_truncating() {
    let literal = alloc::format!("0.{}5e129", "0".repeat(128));
    assert_eq!(int("f64", &literal), Ok(u128::from(5.0f64.to_bits())));
}

#[test]
fn identity_float_cast_preserves_signaling_nan_bits() {
    let half = PNode::Float(blaze_typeck::FloatTy::F16);
    assert_eq!(crate::arith::num_cast(half, half, 0x7c01), Ok(0x7c01));
}

#[test]
fn missing_literal_ranges_are_absent() {
    let expr = blaze_typeck::ExprId(0);
    let pat = blaze_typeck::PatId(0);
    let lits = crate::Lits { text: "1", exprs: (&[expr], &[]), pats: (&[pat], &[]) };
    assert_eq!(lits.expr(expr), None);
    assert_eq!(lits.pat(pat), None);
}

#[test]
fn discriminant_successors_use_target_word_width() -> Result<(), ConstError<'static>> {
    let mut w = world();
    let signed = w.enum_("Signed", None, &[("A", &[], Some("2147483647")), ("B", &[], None)]);
    let unsigned = w.enum_("Unsigned", Some("usize"), &[("A", &[], Some("4294967295")), ("B", &[], None)]);
    w.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    for width in [4, 8] {
        w.reset_with_ptr_bytes(width);
        w.eval("Signed_A_DISC")?;
        w.eval("Unsigned_A_DISC")?;
        let layouts = Layouts::with_ptr_bytes_in(width, alloc);
        for (adt, max) in [(signed, i128::from(i32::MAX)), (unsigned, i128::from(u32::MAX))] {
            assert!(matches!(eval_discriminant(&w, &layouts, adt, 0, alloc)?, Answer::Done(d) if d == max));
            let next = eval_discriminant(&w, &layouts, adt, 1, alloc);
            if width == 4 {
                assert!(matches!(next, Err(ConstError { refusal: Refusal::DiscriminantOverflow { variant: 1 }, .. })));
            } else {
                assert!(matches!(next?, Answer::Done(d) if d == max + 1));
            }
        }
    }
    Ok(())
}

#[test]
fn discriminant_reads_require_the_target_record() -> Result<(), ConstError<'static>> {
    use blaze_typeck::List;
    use crate::{Need, NeedKind};

    let alloc = blaze_own::testing::heap().alloc();
    let mut w = world();
    let adt = w.enum_("Word", Some("usize"), &[("Bytes", &[], Some("size_of::<usize>()")), ("Next", &[], None)]);
    w.konst("IS_BYTES", "bool", "match Word::Bytes { Word::Bytes => true, Word::Next => false }");
    w.assert_build();
    let item = w.key("Word_Bytes_DISC");
    for (width, other) in [(8, 4), (4, 8)] {
        w.reset_with_ptr_bytes(width);
        let key = w.eval_item(item)?.key;
        assert!(matches!(
            crate::LayoutFacts::discriminant_for_target(&w, adt, 0, u64::from(other)),
            Err(missing) if missing.item == item
        ));
        let foreign = Layouts::with_ptr_bytes_in(other, alloc);
        let expected = Need { kind: NeedKind::Value, item, args: List::EMPTY };
        assert!(matches!(eval_discriminant(&w, &foreign, adt, 0, alloc)?, Answer::Need(need) if need == expected));
        let layouts = Layouts::with_ptr_bytes_in(width, alloc);
        assert!(matches!(eval_discriminant(&w, &layouts, adt, 0, alloc)?, Answer::Done(d) if d == i128::from(width)));
        let record = w.eval("IS_BYTES")?;
        assert_eq!(int_of(record), Ok(1));
        assert!(record.reads.contains(&key.0));
    }
    Ok(())
}
