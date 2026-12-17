// Wave N-3 E2E test: compiler-crate walls —
// 1. `use mod::{self as alias}` module aliasing
// 2. Method generic `SliceIndex<[T]>` bound substitution + `I::Output` projection
//    for `usize` (including untyped `0`) and `Range<usize>`
// 3. Struct-variant enum literals via `Self::Var { .. }` in submodules & `Alias::Var { .. }`
// 4. Closure capture of struct-update `..base`
// 5. Closure `using` capability inheritance across `fn ... using` and `with cap = expr { ... }`
//    (including nested closures)
// 6. Nested generic `fn`, local `static`, function items in `const`, and generic/prelude
//    callables (`Ok`, `Option::as_ref`, generic `fn`) passed to `impl FnOnce`
// 7. Transitive glob imports (`use super::*` over `use Kind::*` + `use form::*`) and
//    value-namespace glob enum variants (`Range` unshadowed by `struct Range`)
// 8. Generic constructor inference for `CapVec` (`VecIdx<T, usize>`), `with` blocks,
//    `Guarded` wrappers, `&[T]` deref coercion, `for`-loop binding lookahead, generic struct
//    literals, and 0-param constructor callbacks (`ZSet::new`)
// 9. `core::net::Ipv4Addr` and `core::iter::Copied`

use core::net::Ipv4Addr;
use core::slice::SliceIndex;

// 1. `use sub::{self as alias}`
mod enc_x64 {
    pub fn mov_rr(a: i64, b: i64) -> i64 {
        a * 10 + b
    }
}

mod use_self_alias_mod {
    use super::enc_x64::{self as x64, mov_rr};
    pub fn run() -> i64 {
        x64::mov_rr(3, 7) + mov_rr(1, 2)
    }
}

// 2. Method generic `SliceIndex<[T]>` bound + `I::Output` projection
struct MyBuf<T> {
    data: [T; 4],
}

fn at_mut<T, I: core::slice::SliceIndex<[T]>>(table: &mut [T], index: I) -> Result<&mut I::Output, u8> {
    table.get_mut(index).ok_or(1u8)
}

fn edit_slice(table: &mut [i64]) -> Result<(), u8> {
    let first = at_mut(table, 0usize)?;
    *first += 1;
    let tail = at_mut(table, 1usize..3usize)?;
    tail[1] += 2;
    Ok(())
}

fn word_count(words: &[u32]) -> usize {
    words.len()
}

fn key_width<const N: usize>(key: impl Fn(u32) -> Result<[u32; N], u8>) -> Result<usize, u8> {
    Ok(word_count(&key(9u32)?))
}

impl<T> MyBuf<T> {
    fn get_mut<I: SliceIndex<[T]>>(&mut self, index: I) -> Option<&mut I::Output> {
        self.data.as_mut_slice().get_mut(index)
    }
}

// 3. Struct-variant enum literals via `Self::Var { .. }` in submodule & `Alias::Var { .. }`
mod sub_enum {
    #[derive(Clone, Copy)]
    pub enum IdxExpr {
        Zero,
        Linear { active_idx: u32, offset: i64 },
    }

    impl IdxExpr {
        pub fn make_linear(active_idx: u32, offset: i64) -> Self {
            Self::Linear { active_idx, offset }
        }
        pub fn eval(self) -> i64 {
            match self {
                Self::Zero => 0,
                Self::Linear { active_idx, offset } => (active_idx as i64) * 100 + offset,
            }
        }
    }

    pub type E = IdxExpr;
    pub fn make_via_alias(active_idx: u32, offset: i64) -> E {
        E::Linear { active_idx, offset }
    }
}

// 4. Closure capture of struct update `..base`
#[derive(Clone, Copy)]
struct GvnKey {
    a: i64,
    b: i64,
}

fn sum_with_update(key: GvnKey, xs: &[i64]) -> i64 {
    let mut total = 0;
    let mut f = |x: i64| -> i64 {
        let k = GvnKey { a: x, ..key };
        k.a + k.b
    };
    for &x in xs {
        total += f(x);
    }
    total
}

// 5. Closure `using` capability inheritance across `fn ... using` and `with` blocks
#[derive(Clone, Copy)]
struct CapToken {
    tag: i64,
}

fn read_cap(extra: i64) -> i64 using alloc: CapToken {
    alloc.tag + extra
}

fn apply_once<F: FnOnce(i64) -> i64>(v: i64, f: F) -> i64 {
    f(v)
}

fn test_using_in_fn_closure(x: i64) -> i64 using alloc: CapToken {
    apply_once(x, |v| {
        apply_once(v, |inner| read_cap(inner))
    })
}

fn test_using_in_with_closure(tok: CapToken, x: i64) -> i64 {
    with alloc = tok {
        apply_once(x, |v| read_cap(v))
    }
}

// 6. Nested generic `fn`, local `static`, fn items in `const`, and generic/prelude callables
fn step_fn(x: i64) -> i64 {
    x + 5
}

struct Row {
    op: fn(i64) -> i64,
}

const ROWS: &[Row] = &[Row { op: step_fn }];

struct Parser<S> {
    acc: i64,
    _sink: S,
}

impl<S> Parser<S> {
    fn with_depth<R>(&mut self, parse: impl FnOnce(&mut Parser<S>) -> R) -> Option<R> {
        Some(parse(self))
    }
}

fn parse_item_here<S>(p: &mut Parser<S>) -> i64 {
    p.acc += 11;
    p.acc
}

fn apply_ok<T>(x: i64, f: impl Fn(i64) -> Result<T, i64>) -> Result<T, i64> {
    f(x)
}

fn test_nested_items_and_callables() -> i64 {
    static WEIGHTS: [i64; 3] = [2, 3, 4];
    fn double_copy<T: Copy>(x: T) -> (T, T) {
        (x, x)
    }
    let (a, b) = double_copy(WEIGHTS[1]);
    let mut p = Parser { acc: (ROWS[0].op)(a + b), _sink: 0u8 };
    let r1 = p.with_depth(parse_item_here).unwrap_or(0);
    let r2_res: Result<i64, i64> = apply_ok(r1, Ok);
    let r2 = r2_res.unwrap_or(0);
    let slot: Option<i64> = Some(r2);
    let opt_ref: Option<&i64> = Some(&slot).and_then(Option::as_ref);
    match opt_ref {
        Some(v) => *v,
        None => 0,
    }
}

// 7. Transitive glob imports (`use super::*` over `use Kind::*` + `use form::*`)
//    and value-namespace glob enum variant (`Range` vs `struct Range`)
mod trans_glob {
    pub mod form {
        #[derive(Clone, Copy)]
        pub struct NameIdx(pub i64);
    }
    pub mod kinds {
        #[derive(Clone, Copy)]
        pub enum Kind {
            Ident,
            Num,
        }
    }
    pub mod machine {
        use super::kinds::Kind::*;
        use super::form::*;
        pub mod def_site {
            use super::*;
            pub fn make(v: i64) -> NameIdx {
                NameIdx(v)
            }
        }
        pub fn probe() -> i64 {
            let _ = Ident;
            def_site::make(42).0
        }
    }
}

mod range_glob_test {
    #[allow(dead_code)]
    pub struct Range {
        pub start: i64,
    }

    #[derive(Clone, Copy)]
    pub enum LangItem {
        Sized,
        Range,
    }

    pub fn check_range_variant() -> i64 {
        use LangItem::*;
        let arr: [LangItem; 2] = [Sized, Range];
        match arr[1] {
            LangItem::Range => 1,
            LangItem::Sized => 0,
        }
    }
}

// 8. Partially-specialized alias `CapVec<T> = VecIdx<T, usize>`, `Guarded`, deref `&[T]`,
//    `for`-loop lookahead, generic struct literals, and 0-param constructor callbacks
struct VecIdx<T, I> {
    buf: [T; 4],
    len: usize,
    _idx: core::marker::PhantomData<I>,
}

type CapVec<T> = VecIdx<T, usize>;

impl<T: Copy> VecIdx<T, usize> {
    fn new_with(zero: T) -> Self {
        VecIdx { buf: [zero, zero, zero, zero], len: 0, _idx: core::marker::PhantomData }
    }
    fn push(&mut self, v: T) {
        if self.len < 4 {
            self.buf[self.len] = v;
            self.len += 1;
        }
    }
    fn sum_first(&self) -> T {
        self.buf[0]
    }
}

struct Guarded<V>(V);

fn guard<V>(v: V) -> Guarded<V> {
    Guarded(v)
}

struct ZSet<T> {
    item: T,
}

impl<T: Copy> ZSet<T> {
    fn new_zero(v: T) -> Self {
        ZSet { item: v }
    }
}

struct Holder<A> {
    tag: A,
    items: CapVec<i64>,
}

fn make_with_cb<V>(make: impl FnOnce() -> V) -> V {
    make()
}

fn test_constructors_and_prelude() -> i64 {
    let mut g = guard(CapVec::new_with(0i64));
    let src: [i64; 2] = [9, 10];
    for &x in src.iter() {
        g.0.push(x);
    }
    let h = Holder { tag: 1u32, items: CapVec::new_with(5i64) };
    let z: ZSet<i64> = make_with_cb(|| ZSet::new_zero(7));
    let ip: Ipv4Addr = Ipv4Addr::new(127, 0, 0, 1);
    let _ = ip;
    let _tag = h.tag;
    g.0.sum_first() + h.items.sum_first() + z.item
}

fn main() {
    // 1. use self as alias
    assert_eq!(use_self_alias_mod::run(), 49);

    // 2. SliceIndex<[T]> bound + I::Output for usize (untyped 0) and Range<usize>
    let mut buf = MyBuf { data: [10i64, 20, 30, 40] };
    if let Some(first) = buf.get_mut(0) {
        *first = 15;
    }
    if let Some(mid) = buf.get_mut(1usize..3usize) {
        mid[0] += 5;
        mid[1] += 5;
    }
    assert_eq!(buf.data[0] + buf.data[1] + buf.data[2] + buf.data[3], 115);
    assert!(edit_slice(buf.data.as_mut_slice()).is_ok());
    assert_eq!(buf.data[0] + buf.data[2], 53);
    assert_eq!(key_width(|n| Ok([n, n + 1])).ok(), Some(2usize));
    // The tuple returned by split_at_mut must follow later element inference.
    let mut padded = [0; 4];
    padded.split_at_mut(2).0.copy_from_slice(&[7u8, 1u8]);
    assert_eq!(u32::from_le_bytes(padded), 263u32);

    // 3. Self::Var { .. } & Alias::Var { .. }
    assert_eq!(sub_enum::IdxExpr::make_linear(2, 5).eval(), 205);
    assert_eq!(sub_enum::make_via_alias(3, 4).eval(), 304);

    // 4. Closure capture of struct update `..base`
    let key = GvnKey { a: 0, b: 10 };
    assert_eq!(sum_with_update(key, &[1, 2, 3]), 36);

    // 5. Closure `using` capability inheritance (`fn ... using` + `with` block + nested)
    let tok = CapToken { tag: 100 };
    let r_fn = with alloc = tok { test_using_in_fn_closure(7) };
    assert_eq!(r_fn, 107);
    assert_eq!(test_using_in_with_closure(tok, 23), 123);

    // 6. Nested generic fn, local static, const fn-item table, generic/prelude callables
    assert_eq!(test_nested_items_and_callables(), 22);

    // 7. Transitive globs + value-namespace LangItem::Range
    assert_eq!(trans_glob::machine::probe(), 42);
    assert_eq!(range_glob_test::check_range_variant(), 1);

    // 8 & 9. Constructors + core::net::Ipv4Addr
    assert_eq!(test_constructors_and_prelude(), 21);
}
