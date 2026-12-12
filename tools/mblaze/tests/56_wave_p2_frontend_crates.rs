use core::cell::RefCell;
use core::fmt::{self, Write};
use core::iter;

/* 1. Associated const disambiguation: primitive MAX + trait-bound T::SCHEMA */
trait LenIdx: Copy {
    const MAX: Self;
}

impl LenIdx for u16 {
    const MAX: Self = u16::MAX;
}

impl LenIdx for u32 {
    const MAX: Self = u32::MAX;
}

trait Scalar: Copy {
    const SCHEMA: u64;
}

trait FieldSpec {
    const SCHEMA: u64;
}

impl<T: Scalar> FieldSpec for T {
    const SCHEMA: u64 = T::SCHEMA;
}

impl Scalar for u64 {
    const SCHEMA: u64 = 0x1234_5678_9abc_def0;
}

struct SliceWrap<T>(core::marker::PhantomData<T>);

trait RecordLike {
    const SCHEMA: u64;
}

impl RecordLike for u64 {
    const SCHEMA: u64 = 0xfeed_face_cafe_babe;
}

impl<T: RecordLike> RecordLike for SliceWrap<T> {
    const SCHEMA: u64 = T::SCHEMA ^ 1;
}

const MAX_U16_CONST: u16 = <u16 as LenIdx>::MAX;
const MAX_U32_CONST: u32 = <u32 as LenIdx>::MAX;
const FIELD_U64_SCHEMA: u64 = <u64 as FieldSpec>::SCHEMA;
const SLICE_U64_SCHEMA: u64 = <SliceWrap<u64> as RecordLike>::SCHEMA;

/* 2. Function returning a function pointer */
struct ParseState {
    hits: u32,
}

fn parse_alpha(s: &mut ParseState) {
    s.hits += 10;
}

fn parse_beta(s: &mut ParseState) {
    s.hits += 20;
}

#[derive(Debug, Clone, Copy)]
enum Entry {
    Alpha,
    Beta,
}

impl Entry {
    fn entry_fn(&self) -> fn(&mut ParseState) {
        match self {
            Entry::Alpha => parse_alpha,
            Entry::Beta => parse_beta,
        }
    }
}

/* 3. Tuple enum variant used as a first-class fn value */
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Input(u32),
    Other,
}

/* 4. Derived Debug + fmt::Write::write_char + :02x / :02X formatting */
#[derive(Debug, Clone, Copy)]
struct ShapeTag(u32);

struct ShapeDisplay(ShapeTag);

impl fmt::Display for ShapeDisplay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

struct BufWriter {
    bytes: Vec<u8>,
}

impl fmt::Write for BufWriter {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for &b in s.as_bytes() {
            self.bytes.push(b);
        }
        Ok(())
    }
}

/* 5. Custom BitOrAssign */
#[derive(Clone, Copy, PartialEq, Eq)]
struct Flags(u32);

impl core::ops::BitOrAssign for Flags {
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

/* 6. Inherent vs trait method disambiguation with distinct parameter types */
#[derive(Clone, Copy)]
struct Binding(u32);

struct Bindings {
    base: u32,
}

impl Bindings {
    fn child(&self, node: u32, idx: u32) -> u32 {
        self.base + node * 10 + idx
    }
}

trait Values {
    fn child(&self, b: Binding, idx: u32) -> u32;
}

impl Values for Bindings {
    fn child(&self, b: Binding, idx: u32) -> u32 {
        self.base + b.0 * 100 + idx
    }
}

/* 7. filter_map closure with early return Some(..) + tail None */
fn find_ranges(nums: &[u32]) -> Vec<u32> {
    nums.iter()
        .copied()
        .filter_map(|x| {
            if x % 2 == 0 {
                return Some(x * 3);
            }
            None
        })
        .collect()
}

/* 8. match arm containing `if cond { None } else { continue }` */
fn pick_after_zero(xs: &[u32]) -> Option<u32> {
    let mut i = 0usize;
    let mut out = None;
    while i < xs.len() {
        let v = match xs[i] {
            0 => {
                i += 1;
                if i == xs.len() {
                    None
                } else {
                    continue;
                }
            }
            n => {
                i += 1;
                Some(n)
            }
        };
        out = v;
    }
    out
}

/* 9. Result::map_err + Option::ok_or */
#[derive(Clone, Copy, PartialEq, Eq)]
enum OuterErr {
    Wrapped(u32),
    Missing,
}

fn check_err_chain(v: Option<u32>) -> Result<u32, OuterErr> {
    let inner: Result<u32, u32> = v.ok_or(7u32);
    inner.map_err(OuterErr::Wrapped)
}

fn check_missing(v: Option<u32>) -> Result<u32, OuterErr> {
    let x = v.ok_or(OuterErr::Missing)?;
    Ok(x + 1)
}

/* 10. Generic enum variant with a fixed payload inferred through map_err + ? */
#[derive(Clone, Copy, PartialEq, Eq)]
enum E<T> {
    Fixed(i32),
    Other(T),
}

fn check_generic_fixed(v: Result<i32, i32>) -> Result<i32, E<bool>> {
    let x = v.map_err(E::Fixed)?;
    Ok(x)
}

fn main() {
    /* 1. Associated consts */
    assert_eq!(MAX_U16_CONST, 65535u16);
    assert_eq!(MAX_U32_CONST, 4294967295u32);
    assert_eq!(FIELD_U64_SCHEMA, 0x1234_5678_9abc_def0);
    assert_eq!(SLICE_U64_SCHEMA, 0xfeed_face_cafe_babf);

    /* 2. Function returning fn pointer */
    let mut st = ParseState { hits: 5 };
    let f1 = Entry::Alpha.entry_fn();
    let f2 = Entry::Beta.entry_fn();
    f1(&mut st);
    f2(&mut st);
    assert_eq!(st.hits, 35);

    /* 3. Tuple variant as fn value + CopiedIter::enumerate */
    let raw = [2u32, 5u32, 9u32];
    let origins: Vec<Origin> = raw.iter().copied().map(Origin::Input).collect();
    assert_eq!(origins.len(), 3);
    assert!(origins[0] == Origin::Input(2));
    assert!(origins[2] == Origin::Input(9));
    let mut enum_sum = 0usize;
    for (idx, val) in raw.iter().copied().enumerate() {
        enum_sum += idx * 10 + val as usize;
    }
    assert_eq!(enum_sum, 46);

    /* 4. slice::chunk_by (non-empty and empty) */
    let runs = [1u32, 1, 2, 2, 2, 3];
    let mut chunk_lens: Vec<usize> = Vec::new();
    for chunk in runs.chunk_by(|a, b| *a == *b) {
        chunk_lens.push(chunk.len());
    }
    assert_eq!(chunk_lens.len(), 3);
    assert_eq!(chunk_lens[0], 2);
    assert_eq!(chunk_lens[1], 3);
    assert_eq!(chunk_lens[2], 1);
    let empty: &[u32] = &[];
    let mut empty_chunks = 0usize;
    for _ in empty.chunk_by(|a, b| *a == *b) {
        empty_chunks += 1;
    }
    assert_eq!(empty_chunks, 0);

    /* 5. Range::min_by_key / max_by_key */
    let weights = [40u32, 12, 99, 7, 55];
    assert_eq!((0..weights.len()).min_by_key(|&i| weights[i]), Some(3));
    assert_eq!((0..weights.len()).max_by_key(|&i| weights[i]), Some(2));
    assert_eq!((0..0usize).min_by_key(|&i| i), None);

    /* 6. iter::repeat_n + vec![val; runtime_len] + Vec::drain(..).rev() */
    let rep: Vec<u32> = iter::repeat_n(42u32, 4).collect();
    assert_eq!(rep.len(), 4);
    assert_eq!(rep[0] + rep[3], 84);
    let n = 3usize;
    let mut v = vec![7u32; n];
    v[0] = 1;
    v[1] = 2;
    v[2] = 3;
    let mut rev_acc = 0u32;
    for x in v.drain(..).rev() {
        rev_acc = rev_acc * 10 + x;
    }
    assert_eq!(rev_acc, 321);
    assert_eq!(v.len(), 0);

    /* 7. RefCell::borrow_mut through immutable &RefCell */
    let cell = RefCell::new(10u32);
    let cref: &RefCell<u32> = &cell;
    *cref.borrow_mut() += 5;
    assert_eq!(*cref.borrow(), 15);

    /* 8. str::find / rfind with closure predicate */
    let text = "abc:def:ghi";
    assert_eq!(text.find(|c| c == ':'), Some(3));
    assert_eq!(text.rfind(|c| c == ':'), Some(7));
    assert_eq!(text.find(|c| c == '!'), None);

    /* 9. write_char + :02x / :02X + derived Debug */
    let mut w = BufWriter { bytes: Vec::new() };
    let _ = w.write_char('#');
    assert_eq!(w.bytes.as_slice(), b"#");
    let hex = format!("{:02x}-{:02X}", 0x0au8, 0x0fu8);
    assert_eq!(hex.as_str(), "0a-0F");
    let wrapper = ShapeDisplay(ShapeTag(1));
    let rendered = format!("{}", wrapper);
    assert!(!rendered.as_str().is_empty());
    let kind = Entry::Beta;
    let message = format!("expected {kind:?}");
    assert_eq!(message.as_str(), "expected Beta");

    /* 10. BitOrAssign + inherent vs trait method disambiguation */
    let mut fl = Flags(0x10);
    fl |= Flags(0x05);
    assert_eq!(fl.0, 0x15);
    let b = Bindings { base: 1 };
    assert_eq!(b.child(2u32, 3u32), 24);
    assert_eq!(b.child(Binding(2), 3u32), 204);

    /* 11. filter_map + match-if-continue + ok_or/map_err */
    let evens = find_ranges(&[1, 2, 3, 4, 5]);
    assert_eq!(evens.len(), 2);
    assert_eq!(evens[0], 6);
    assert_eq!(evens[1], 12);
    assert_eq!(pick_after_zero(&[0, 0, 9]), Some(9));
    assert_eq!(pick_after_zero(&[4, 0]), None);
    assert!(check_err_chain(None) == Err(OuterErr::Wrapped(7)));
    assert!(check_err_chain(Some(5)) == Ok(5));
    assert!(check_missing(None) == Err(OuterErr::Missing));
    assert!(check_missing(Some(9)) == Ok(10));

    /* 12. Generic enum fixed-payload variant inferred through map_err + ? */
    assert!(check_generic_fixed(Err(7)) == Err(E::Fixed(7)));
    assert!(check_generic_fixed(Ok(5)) == Ok(5));
}
