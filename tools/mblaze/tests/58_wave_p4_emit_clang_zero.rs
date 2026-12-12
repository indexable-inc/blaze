use core::cmp::Ordering;
use core::fmt;

/* 1A: Display::fmt with f.write_str(word) on &&str bound via match ergonomics. */
enum Tok<'a> {
    Word(&'a str),
    Num(u32),
}

fn write_num(f: &mut fmt::Formatter<'_>) -> Result<(), fmt::Error> {
    f.write_str("num")?;
    Ok(())
}

impl<'a> fmt::Display for Tok<'a> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Word(word) => f.write_str(word),
            Tok::Num(_) => write_num(f),
        }?;
        Ok(())
    }
}

/* 1B: Matching on &&Enum (double reference) with unit, tuple, and struct variants. */
#[derive(Clone, Copy)]
enum Op {
    Ret,
    Br,
    Add(u32),
    Load { reg: u32 },
}

type Opcode = Op;

fn is_term(op: &&Op) -> bool {
    match op {
        Op::Ret | Op::Br => true,
        _ => false,
    }
}

fn extract_double_ref(op: &&Op) -> u32 {
    match op {
        Op::Ret => 1,
        Op::Br => 2,
        Op::Add(v) => *v,
        Op::Load { reg } => *reg + 10,
        _ => 0,
    }
}

/* 2: Nested unnamed tuple in match with early-return arms (`let (a, b) = match ...`). */
#[derive(Clone, Copy, PartialEq, Eq)]
struct Helper {
    id: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lowered {
    Const(bool),
    Pair(Helper, Option<(bool, Helper)>),
}

fn lower_cond(tag: u32) -> Lowered {
    let mk = |id| Helper { id };
    let (first, second) = match tag {
        0 => return Lowered::Const(false),
        1 => return Lowered::Const(true),
        2 => (mk(10), None),
        _ => (mk(20), Some((true, mk(30)))),
    };
    Lowered::Pair(first, second)
}

/* 4A: Const initializer calling nested const fns using cast_unsigned + Option/enum match. */
const STP64_PRE: (u32, u32) = (0xFFC0_0000, 0xA980_0000);

#[derive(Clone, Copy)]
struct Reg(u32);

impl Reg {
    const FP: Reg = Reg(29);
    const LR: Reg = Reg(30);
    const SP: Reg = Reg(31);
    const fn number(self) -> u32 {
        self.0
    }
}

const fn pair_offset(off: i32) -> Option<u32> {
    match off % 8 == 0 && off >= -512 && off <= 504 {
        true => Some((off / 8).cast_unsigned() & 0x7F),
        false => None,
    }
}

const fn stp_pre(rt: Reg, rt2: Reg, rn: Reg, off: i32) -> Option<u32> {
    match pair_offset(off) {
        Some(imm) => Some(
            STP64_PRE.1 | (imm << 15) | (rt2.number() << 10) | (rn.number() << 5) | rt.number(),
        ),
        None => None,
    }
}

const fn pair_instruction(word: Option<u32>) -> u32 {
    match word {
        Some(word) => word,
        None => panic!("invalid immediate"),
    }
}

const STP_FP_LR_32: u32 = pair_instruction(stp_pre(Reg::FP, Reg::LR, Reg::SP, -32));

/* 5A: Option::map_or(&[], ...) / unwrap_or(&[]) with empty slice default coerced to &[Fact]. */
#[derive(Clone, Copy, PartialEq, Eq)]
struct Fact {
    a: u32,
    b: u32,
}

fn slice_from_opt<'a>(opt: Option<&'a [Fact]>) -> &'a [Fact] {
    opt.map_or(&[], |s| s)
}

/* 5C: Taking reference to tuple-index field of a function-call rvalue. */
#[derive(Clone, Copy)]
struct Key(u64);

fn make_key(x: u64) -> Key {
    Key(x ^ 0x55AA)
}

fn read_ref(k: &u64) -> u64 {
    *k
}

/* 5D: Result::map and Result::map_err returning fixed-size array [u8; 4]. */
fn map_to_array(r: Result<(u8, u8), u8>) -> Result<[u8; 4], u8> {
    r.map(|(a, b)| [a, b, a + b, a ^ b])
}

fn map_err_to_array(r: Result<u8, u8>) -> Result<u8, [u8; 4]> {
    r.map_err(|e| [e, e + 1, e + 2, e + 3])
}

fn delayed_array(first: bool) -> u32 {
    let pair: [u32; 2];
    let part: &[u32] = if first {
        pair = [11, 22];
        &pair[..1]
    } else {
        pair = [33, 44];
        &pair[1..]
    };
    part[0]
}

fn main() {
    assert_eq!(delayed_array(true), 11u32);
    assert_eq!(delayed_array(false), 44u32);
    assert_eq!(10u64.saturating_pow(4), 10000u64);
    assert_eq!(10u64.saturating_pow(32), u64::MAX);
    assert_eq!((-5i8).saturating_pow(5), i8::MIN);
    assert_eq!(0u32.saturating_pow(0), 1u32);
    assert_eq!(2u128.saturating_pow(128), u128::MAX);
    let mut wide = [0; 2];
    for (dst, &src) in wide.iter_mut().zip(&[1i128, 2i128]) {
        *dst = src;
    }
    assert_eq!(wide[1], 2i128);
    /* 1A */
    let tok = Tok::Word("hello");
    let formatted = tok.to_string();
    assert_eq!(formatted.as_str(), "hello");
    let number = Tok::Num(7);
    assert_eq!(number.to_string().as_str(), "num");

    /* 1B */
    let ops = [Opcode::Ret, Op::Br, Op::Add(7), Op::Load { reg: 5 }];
    let r0 = &ops[0];
    let r2 = &ops[2];
    let r3 = &ops[3];
    assert!(is_term(&r0));
    assert!(!is_term(&r2));
    assert_eq!(extract_double_ref(&r0), 1);
    assert_eq!(extract_double_ref(&r2), 7);
    assert_eq!(extract_double_ref(&r3), 15);
    let ord = Ordering::Greater;
    let r_ord = &ord;
    let ord_code = match &r_ord {
        Ordering::Less => -1i32,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
        _ => 99,
    };
    assert_eq!(ord_code, 1);

    /* 2 */
    assert!(lower_cond(0) == Lowered::Const(false));
    assert!(lower_cond(1) == Lowered::Const(true));
    assert!(lower_cond(2) == Lowered::Pair(Helper { id: 10 }, None));
    assert!(lower_cond(3) == Lowered::Pair(Helper { id: 20 }, Some((true, Helper { id: 30 }))));

    /* 3: MbU128 & (MbI128, u16) sort + binary_search */
    let mut bigs: [u128; 4] = [
        (3u128 << 70) + 1,
        (1u128 << 70) + 9,
        (3u128 << 70) + 0,
        (2u128 << 70) + 5,
    ];
    bigs.as_mut_slice().sort_unstable();
    assert_eq!(bigs[0], (1u128 << 70) + 9);
    assert_eq!(bigs[1], (2u128 << 70) + 5);
    assert_eq!(bigs[2], (3u128 << 70) + 0);
    assert_eq!(bigs[3], (3u128 << 70) + 1);
    let target_u128 = (2u128 << 70) + 5;
    assert_eq!(bigs.as_slice().binary_search(&target_u128), Ok(1usize));

    let mut pairs: [(i128, u16); 4] = [
        (5i128, 2u16),
        (-10i128, 9u16),
        (5i128, 1u16),
        (-(1i128 << 80), 4u16),
    ];
    pairs.as_mut_slice().sort_unstable();
    assert_eq!(pairs[0].0, -(1i128 << 80));
    assert_eq!(pairs[1].0, -10i128);
    assert_eq!(pairs[2].1, 1u16);
    assert_eq!(pairs[3].1, 2u16);

    /* 4A */
    assert_eq!(STP_FP_LR_32, 0xA9BE_7BFD);

    /* 4B */
    let max_u32 = u32::from(char::MAX);
    let repl_u32 = u32::from(char::REPLACEMENT_CHARACTER);
    let min_u32 = u32::from(char::MIN);
    assert_eq!(max_u32, 0x10FFFFu32);
    assert_eq!(repl_u32, 0xFFFDu32);
    assert_eq!(min_u32, 0u32);

    /* 5A */
    let facts = [Fact { a: 1, b: 2 }];
    assert_eq!(slice_from_opt(None).len(), 0);
    assert_eq!(slice_from_opt(Some(&facts)).len(), 1);
    let no_facts: Option<&[Fact]> = None;
    let unwrapped: &[Fact] = no_facts.unwrap_or(&[]);
    assert_eq!(unwrapped.len(), 0);

    /* 5B: Fixed-size array element sort_unstable + binary_search */
    let mut rows: [[u8; 4]; 3] = [
        [2, 0, 0, 1],
        [1, 9, 9, 9],
        [2, 0, 0, 0],
    ];
    rows.as_mut_slice().sort_unstable();
    assert_eq!(rows[0][0], 1);
    assert_eq!(rows[1][3], 0);
    assert_eq!(rows[2][3], 1);
    let needle: [u8; 4] = [2, 0, 0, 0];
    assert_eq!(rows.as_slice().binary_search(&needle), Ok(1usize));

    /* 5C */
    assert_eq!(read_ref(&make_key(0x1234).0), 0x1234 ^ 0x55AA);

    /* 5D */
    match map_to_array(Ok((3, 5))) {
        Ok(arr) => {
            assert_eq!(arr[0], 3);
            assert_eq!(arr[1], 5);
            assert_eq!(arr[2], 8);
            assert_eq!(arr[3], 6);
        }
        Err(_) => panic!("expected Ok"),
    }
    match map_err_to_array(Err(10)) {
        Ok(_) => panic!("expected Err"),
        Err(arr) => {
            assert_eq!(arr[0], 10);
            assert_eq!(arr[3], 13);
        }
    }
}
