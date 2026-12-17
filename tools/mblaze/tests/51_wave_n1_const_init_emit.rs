// Wave N-1 E2E test: comprehensive const/static initializer emission in emit_c99.c
// plus unmasked C99 backend fixes (u128 consts, C99 keyword fields, str closure
// predicates, array ptr::write & unwrap_or_else, Iterator::eq on structs, and
// MapIter/Layout::align_to emission).

use core::cell::Cell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicU8, Ordering};

// 1. Module-scoped const fn + local variable shadowing + cast_unsigned + unsuffixed u32 wrapping
mod hash_mod {
    const BLOCK: usize = 64;
    const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];

    pub const fn mix(seed: u32, delta: i32) -> u32 {
        let mut words = [0; 4];
        let mut i = 0;
        while i < 4 {
            words[i] = IV[i].wrapping_add(seed);
            i += 1;
        }
        let word = words[0].wrapping_add(words[1]);
        let word = word ^ delta.cast_unsigned();
        let word = word.rotate_right(7).wrapping_add(BLOCK as u32);
        word
    }
}

const MIXED_HASH: u32 = hash_mod::mix(0x1234_5678, -16);

// 2. Unit enum variant sharing a name with an associated const item (`Ty::I1` vs `Scalar::I1`)
#[derive(Copy, Clone, PartialEq, Eq)]
#[repr(u16)]
enum Scalar {
    None,
    I1,
    I8,
    I32,
}

#[derive(Copy, Clone, PartialEq, Eq)]
struct Ty(u16);

impl Ty {
    pub const I1: Ty = Ty::scalar(Scalar::I1);
    pub const I8: Ty = Ty::scalar(Scalar::I8);
    pub const I32: Ty = Ty::scalar(Scalar::I32);

    pub const fn scalar(s: Scalar) -> Ty {
        Ty(s as u16)
    }
}

// 3. Const blocks with bool |= / &= / ^=, trailing_ones / leading_ones, and enum array repeat length
#[derive(Copy, Clone, PartialEq, Eq)]
#[repr(u8)]
enum Kind {
    Alpha = 0,
    Beta = 1,
    Gamma = 2,
    __LAST = 3,
}

const EVENT_MASK: u32 = 0x00FF;
const EVENT_SHIFT: u32 = EVENT_MASK.trailing_ones();
const HIGH_MASK: u8 = 0xE0;
const HIGH_ONES: u32 = HIGH_MASK.leading_ones();

const WATCHED: [bool; Kind::__LAST as usize + 1] = {
    let mut table = [false; Kind::__LAST as usize + 1];
    let mut i = 0;
    while i <= Kind::__LAST as usize {
        let mut flag = false;
        flag |= i == Kind::Alpha as usize;
        flag |= i == Kind::Gamma as usize;
        table[i] = flag;
        i += 1;
    }
    table
};

// Verify eager evaluation of boolean `|` / `|=` RHS even when LHS already determines the result
const EAGER_BIT_OR_COUNT: u32 = {
    let mut count = 0u32;
    let mut flag = true;
    flag |= {
        count += 1;
        false
    };
    let _combined = flag | {
        count += 1;
        false
    };
    count
};

// 4. Const slice pattern matching (`[digits @ .., b'\n']`)
const fn strip_newline(text: &[u8]) -> &[u8] {
    match text {
        [body @ .., b'\n'] => body,
        _ => text,
    }
}

const STRIPPED: &[u8] = strip_newline(b"blaze\n");
const UNCHANGED: &[u8] = strip_newline(b"c99");

// 5. Const logical & comparison operators (`&&`, `||`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`)
const FLAG_A: bool = true;
const FLAG_B: bool = false;
const LOGIC_AND: bool = FLAG_A && !FLAG_B;
const LOGIC_OR: bool = FLAG_B || (3u32 < 5u32 && 5u32 >= 5u32 && 2u32 != 4u32);

// 6. Const enum-to-int cast inside static AtomicU8::new (no GCC statement expression at file scope)
#[derive(Copy, Clone, PartialEq, Eq)]
#[repr(u8)]
enum CopyPlant {
    Off,
    On,
}

static PLANT: AtomicU8 = AtomicU8::new(CopyPlant::On as u8);

// 7. File-scope u128 / i128 consts (brace initializer, never function call at file scope)
const BIG_U128: u128 = 16383;
const BIG_SHIFT_U128: u128 = (1u128 << 80) | 42u128;
const NEG_I128: i128 = -12345;

// 8. Zero-arg const fn returning struct with Atomic/Cell/MaybeUninit in static array repeat
struct Slot {
    state: AtomicU8,
    value: Cell<u32>,
    buf: MaybeUninit<u64>,
}

impl Slot {
    const fn new() -> Slot {
        Slot {
            state: AtomicU8::new(0),
            value: Cell::new(0),
            buf: MaybeUninit::uninit(),
        }
    }
}

static SLOTS: [Slot; 4] = [const { Slot::new() }; 4];

// 9. Const function pointers (stateless closures) in static table
struct OpTable {
    add: fn(u32, u32) -> u32,
    mul: fn(u32, u32) -> u32,
}

const OPS: &OpTable = &OpTable {
    add: |a, b| a + b,
    mul: |a, b| a * b,
};

// 10. C99 keyword field (`signed`) in struct, enum variant, const initializer, and closure capture
#[derive(Copy, Clone, PartialEq, Eq)]
struct SubByteInt {
    bits: u8,
    signed: bool,
}

const I6_SPEC: SubByteInt = SubByteInt { bits: 6, signed: true };
const U6_SPEC: SubByteInt = SubByteInt { bits: 6, signed: false };

enum ColKind {
    SubByte { bits: u8, signed: bool },
}

fn check_keyword_capture(signed: bool, base: u32) -> u32 {
    let f = |x: u32| -> u32 {
        if signed { x + 100 } else { x + 1 }
    };
    f(base)
}

// 11. u128 bit methods (`count_ones`, `trailing_zeros`, `is_power_of_two`)
fn check_u128_bits() -> bool {
    let v: u128 = (1u128 << 70) | (1u128 << 4);
    let p: u128 = 1u128 << 72;
    v.count_ones() == 2 && v.trailing_zeros() == 4 && p.is_power_of_two() && !v.is_power_of_two()
}

// 12. Iterator::eq on structs + str::starts_with/ends_with with closure predicate + array unwrap_or_else + ptr::write
#[derive(Copy, Clone, PartialEq, Eq)]
struct ItemId(u32);

fn unwrap_array_or(opt: Option<[u8; 4]>) -> [u8; 4] {
    opt.unwrap_or_else(|| [9u8, 8u8, 7u8, 6u8])
}

fn unwrap_or_diverge(opt: Option<u32>) -> u32 {
    opt.unwrap_or_else(|| unreachable!())
}

// Resolving an associated constant through a long field list used to exhaust
// the ASan stack by reserving call-resolution temporaries at every level.
trait FieldList {
    const VALID: bool;
}
impl FieldList for () {
    const VALID: bool = true;
}
impl<T: FieldList> FieldList for (u8, T) {
    const VALID: bool = match true {
        true => { true && T::VALID }
        false => false,
    };
}
type Eight<T> = (u8, (u8, (u8, (u8, (u8, (u8, (u8, (u8, T))))))));
type Fields = Eight<Eight<Eight<Eight<Eight<Eight<()>>>>>>;

fn main() -> i32 {
    assert!(<Fields as FieldList>::VALID);
    // Verify 1: const fn hash matches runtime call bit-for-bit
    if MIXED_HASH != hash_mod::mix(0x1234_5678, -16) {
        return 1;
    }
    // Verify 2: unit enum variant vs const item collision
    if Ty::I1.0 != 1 || Ty::I8.0 != 2 || Ty::I32.0 != 3 {
        return 2;
    }
    // Verify 3: const blocks + trailing_ones + leading_ones + bool |=
    if EVENT_SHIFT != 8 || HIGH_ONES != 3 {
        return 3;
    }
    if !WATCHED[0] || WATCHED[1] || !WATCHED[2] || WATCHED[3] || EAGER_BIT_OR_COUNT != 2 {
        return 4;
    }
    // Verify 4: slice pattern desugaring in const eval
    if STRIPPED.len() != 5 || STRIPPED[0] != b'b' || STRIPPED[4] != b'e' || UNCHANGED.len() != 3 {
        return 5;
    }
    // Verify 5: const logical & comparison operators
    if !LOGIC_AND || !LOGIC_OR {
        return 6;
    }
    // Verify 6: static AtomicU8 enum cast
    if PLANT.load(Ordering::Relaxed) != 1 {
        return 7;
    }
    // Verify 7: u128/i128 consts
    if BIG_U128 != 16383u128 || BIG_SHIFT_U128 != ((1u128 << 80) | 42u128) || NEG_I128 != -12345i128 {
        return 8;
    }
    // Verify 8: static array of const { Slot::new() }
    SLOTS[2].state.store(1, Ordering::Relaxed);
    SLOTS[2].value.set(77);
    if SLOTS[2].state.load(Ordering::Relaxed) != 1 || SLOTS[2].value.get() != 77 {
        return 9;
    }
    // Verify 9: const fn pointer table
    if (OPS.add)(10, 5) != 15 || (OPS.mul)(6, 7) != 42 {
        return 10;
    }
    // Verify 10: C99 keyword `signed`
    if !I6_SPEC.signed || U6_SPEC.signed || I6_SPEC.bits != 6 {
        return 11;
    }
    let ck = ColKind::SubByte { bits: 4, signed: true };
    let ok_ck = match ck {
        ColKind::SubByte { bits, signed } => bits == 4 && signed,
    };
    if !ok_ck || check_keyword_capture(true, 5) != 105 || check_keyword_capture(false, 5) != 6 {
        return 12;
    }
    // Verify 11: u128 bit methods
    if !check_u128_bits() {
        return 13;
    }
    // Verify 12: Iterator::eq on structs, str closure predicates, array unwrap_or_else & ptr::write
    let a = [ItemId(1), ItemId(2), ItemId(3)];
    let b = [ItemId(1), ItemId(2), ItemId(3)];
    let c = [ItemId(1), ItemId(9), ItemId(3)];
    if !a.iter().copied().eq(b.iter().copied()) || a.iter().copied().eq(c.iter().copied()) {
        return 14;
    }
    let s = "\u{2003}hello!";
    if !s.starts_with(char::is_whitespace) || s.starts_with(|ch| ch == 'x') {
        return 15;
    }
    if !s.ends_with(|ch: char| ch == '!') || s.ends_with(|ch: char| ch == '?') {
        return 16;
    }
    let boundary = '\u{2003}';
    let matches_boundary = |ch: char| ch == boundary;
    assert_eq!(s.strip_prefix(matches_boundary).unwrap(), "hello!");
    assert_eq!("x\u{2003}".strip_suffix(|ch| ch == boundary).unwrap(), "x");
    assert!(s.strip_suffix(matches_boundary).is_none());
    assert!("".strip_prefix(matches_boundary).is_none());
    assert_eq!(s.strip_prefix(boundary).unwrap(), "hello!");
    assert_eq!("prefix".strip_suffix("fix").unwrap(), "pre");
    let arr1 = unwrap_array_or(None);
    let arr2 = unwrap_array_or(Some([1u8, 2u8, 3u8, 4u8]));
    if arr1[0] != 9 || arr1[3] != 6 || arr2[0] != 1 || arr2[3] != 4 {
        return 17;
    }
    if unwrap_or_diverge(Some(55)) != 55 {
        return 18;
    }
    let mut target: [u32; 4] = [0, 0, 0, 0];
    let src: [u32; 4] = [11, 22, 33, 44];
    unsafe {
        (&mut target as *mut [u32; 4]).write(src);
    }
    if target[0] != 11 || target[1] != 22 || target[2] != 33 || target[3] != 44 {
        return 19;
    }
    0
}
