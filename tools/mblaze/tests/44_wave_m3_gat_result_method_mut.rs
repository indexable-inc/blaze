// Wave M-3 E2E test: GAT/assoc projection + blanket specificity, const-generic
// block args, core::slice::from_ref/from_mut, core::mem::transmute/zeroed,
// '_' turbofish & fn(_) casts, Result cross-arm inference & '?' in closures &
// map_or(..., Err), method lookup skipping MB_SELF_NONE blanket `find`,
// `&mut |...|` closure temporaries, and `&mut` struct destructuring.

use core::ops::{Deref, DerefMut};

// 1. Blanket impl specificity + GATs (`derive_record.rs` pattern)
trait Scalar {}
impl Scalar for u32 {}

trait FieldSpec {
    type Input<'a>;
    type ViewField<'b>;
    type GetterOut<'b>;

    fn input_len(input: &Self::Input<'_>) -> usize;
    fn wrap<'b>(v: Self::ViewField<'b>) -> Result<Self::ViewField<'b>, u32>;
    fn get_field<'b>(slot: Self::ViewField<'b>) -> Self::GetterOut<'b>;
}

impl<T: Scalar> FieldSpec for T {
    type Input<'a> = T;
    type ViewField<'b> = ();
    type GetterOut<'b> = T;

    fn input_len(_input: &Self::Input<'_>) -> usize { 4 }
    fn wrap<'b>(_v: Self::ViewField<'b>) -> Result<Self::ViewField<'b>, u32> { Ok(()) }
    fn get_field<'b>(_slot: Self::ViewField<'b>) -> Self::GetterOut<'b> {
        unsafe { core::mem::zeroed() }
    }
}

struct Bytes;
impl FieldSpec for Bytes {
    type Input<'a> = &'a [u8];
    type ViewField<'b> = &'b [u8];
    type GetterOut<'b> = &'b [u8];

    fn input_len(input: &Self::Input<'_>) -> usize { input.len() }
    fn wrap<'b>(v: Self::ViewField<'b>) -> Result<Self::ViewField<'b>, u32> { Ok(v) }
    fn get_field<'b>(slot: Self::ViewField<'b>) -> Self::GetterOut<'b> { slot }
}

struct StrSpec;
impl FieldSpec for StrSpec {
    type Input<'a> = &'a str;
    type ViewField<'b> = &'b str;
    type GetterOut<'b> = &'b str;

    fn input_len(input: &Self::Input<'_>) -> usize { input.len() }
    fn wrap<'b>(v: Self::ViewField<'b>) -> Result<Self::ViewField<'b>, u32> { Ok(v) }
    fn get_field<'b>(slot: Self::ViewField<'b>) -> Self::GetterOut<'b> { slot }
}

// 2. Tuple GATs (`C::Ref<'_>`) + `<C as ColumnAt<{ index_of(...) }>>::T`
const fn index_of(names: &[&str], needle: &str) -> usize {
    let mut i = 0;
    while i < names.len() {
        let a = names[i].as_bytes();
        let b = needle.as_bytes();
        if a.len() == b.len() {
            let mut k = 0;
            while k < a.len() && a[k] == b[k] {
                k += 1;
            }
            if k == a.len() {
                return i;
            }
        }
        i += 1;
    }
    0
}

const FIELDS: &[&str] = &["first", "second"];

trait Columns {
    type Ref<'a>;
}

trait ColumnAt<const I: usize>: Columns {
    type T;
}

impl<A, B> Columns for (A, B) {
    type Ref<'a> = (&'a A, &'a B);
}

impl<A, B> ColumnAt<0> for (A, B) {
    type T = A;
}

impl<A, B> ColumnAt<1> for (A, B) {
    type T = B;
}

struct PairCols<C: Columns> {
    _marker: core::marker::PhantomData<C>,
}

impl<C: Columns> PairCols<C> {
    fn col_size<const I: usize>(&self) -> usize
    where
        C: ColumnAt<I>,
    {
        core::mem::size_of::<<C as ColumnAt<I>>::T>()
    }

    fn take_ref<'a>(&self, r: C::Ref<'a>) -> C::Ref<'a> {
        r
    }
}

// 3. Blanket associated fn `find` without `self` must NOT shadow Iterator::find
trait BlanketFind: Sized {
    fn find(values: &[Self], needle: &Self) -> Option<usize>;
}

impl<T: PartialEq> BlanketFind for T {
    fn find(values: &[T], needle: &T) -> Option<usize> {
        let mut i = 0;
        while i < values.len() {
            if values[i] == *needle {
                return Some(i);
            }
            i += 1;
        }
        None
    }
}

// 4. `_` turbofish & `as fn(_)` cast
fn pair_second<A, B>(_a: A, b: B) -> B { b }
fn inc(x: i32) -> i32 { x + 1 }

// 5. Closure `?`, cross-arm `Result`, `map_or(..., Err)`, `&mut |...|`
type ParseRes<T> = Result<T, i32>;

fn run_with<F>(mut f: F) -> ParseRes<i32>
where
    F: FnMut(i32) -> ParseRes<i32>,
{
    f(10)
}

fn walk_values<F: FnMut(i32)>(xs: &[i32], f: &mut F) {
    for &x in xs {
        f(x);
    }
}

fn check_map_or(err: Option<i32>) -> Result<(), i32> {
    err.map_or(Ok(()), Err)
}

fn check_map_or_else(err: Option<i32>) -> Result<(), i32> {
    err.map_or_else(|| Ok(()), Err)
}

// 6. `&mut` struct destructuring through DerefMut
struct Guard {
    value: (i32, i32),
}

impl Deref for Guard {
    type Target = (i32, i32);
    fn deref(&self) -> &Self::Target { &self.value }
}

impl DerefMut for Guard {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.value }
}

struct Nests {
    tables: Guard,
}

struct Program {
    nests: Nests,
}

fn mutate_nested(program: &mut Program) {
    let Program { nests, .. } = program;
    let slot = &mut nests.tables.0;
    *slot = 77;
}

// 7. `&Vec<T>` -> `&[T]` tail deref coercion
struct Holder {
    items: Vec<u32>,
}

impl Holder {
    fn as_items(&self) -> &[u32] {
        &self.items
    }
}

struct Slot<T>(Option<T>);

impl<T> Slot<T> {
    fn reserve(n: usize) -> Result<Self, usize> {
        if n > 1 { return Err(n); }
        Ok(Slot(None))
    }
}

struct Capture<'a> { drops: &'a mut u32 }
impl<'a> Drop for Capture<'a> {
    fn drop(&mut self) { *self.drops += 1; }
}

fn fail(x: &mut u32) -> Result<u32, u16> {
    *x = 42;
    Err(1)
}

fn nested_array() -> [u8; 1] {
    let tmp = { let a = [1, 2i32]; a };
    assert_eq!(tmp[1], 2i32);
    [0u8]
}

fn main() {
    assert_eq!(nested_array()[0], 0u8);
    let reserve = |n: usize, limit: usize| {
        Slot::<u8>::reserve(n).or_else(|_| Slot::reserve(n.min(limit)))
    };
    assert!(reserve(2, 1).is_ok());
    assert!(reserve(2, 2).is_err());
    // 1. GATs & blanket specificity
    let b: &[u8] = &[1, 2, 3];
    assert!(Bytes::input_len(&b) == 3);
    assert!(Bytes::wrap(b).unwrap().len() == 3);
    assert!(Bytes::get_field(b).len() == 3);
    let s: &str = "blaze";
    assert!(StrSpec::input_len(&s) == 5);
    assert!(StrSpec::get_field(s).len() == 5);

    // 2. Tuple GAT + const-generic block arg
    let pc = PairCols::<(u8, u64)> { _marker: core::marker::PhantomData };
    assert!(pc.col_size::<{ index_of(FIELDS, "first") }>() == 1);
    assert!(pc.col_size::<{ index_of(FIELDS, "second") }>() == 8);
    let a0: u8 = 9;
    let b0: u64 = 99;
    let pr = pc.take_ref((&a0, &b0));
    assert!(*pr.0 == 9 && *pr.1 == 99);

    // 3. core::slice::from_ref / from_mut + core::mem::transmute / zeroed
    let mut x: u32 = 41;
    let s1 = core::slice::from_ref(&x);
    assert!(s1.len() == 1 && s1[0] == 41);
    let sm = core::slice::from_mut(&mut x);
    sm[0] = 42;
    assert!(x == 42);
    let bits: i32 = unsafe { core::mem::transmute::<u32, i32>(x) };
    assert!(bits == 42);
    let z: u64 = unsafe { core::mem::zeroed() };
    assert!(z == 0);

    // 4. `_` turbofish & `as fn(_)`
    let second = pair_second::<u8, _>(1u8, 123i32);
    assert!(second == 123);
    let fp = inc as fn(_) -> _;
    assert!(fp(41) == 42);

    // 5. Cross-arm Result inference in closure + '?' in unannotated closure + map_or(..., Err)
    let whole = |v: i32| match v {
        1 => Ok(10i32),
        2 => Ok(20i32),
        _ => Err(-1i32),
    };
    assert!(whole(1).unwrap() == 10);
    match whole(9) {
        Err(-1) => {}
        _ => panic!("expected Err(-1)"),
    }

    let r = run_with(|n| {
        let v = whole(1)?;
        Ok(v + n)
    });
    assert!(r.unwrap() == 20);
    let mut x = 0u32;
    let observed: Result<u32, u8> = fail(&mut x).or_else(move |_: u16| Ok(x));
    assert_eq!(observed.unwrap(), 42);
    let mut drops = 0u32;
    let capture = Capture { drops: &mut drops };
    let saved: Result<u32, i32> = Ok(13);
    let unchanged: Result<u32, u8> = saved.or_else(move |_| {
        drop(capture);
        panic!("recovery ran for Ok");
        Err(1u8)
    });
    assert_eq!(drops, 1u32);
    assert_eq!(unchanged.unwrap(), 13);
    let mut err_drops = 0u32;
    let err_capture = Capture { drops: &mut err_drops };
    let missing: Result<u32, u16> = Err(7);
    let read: Result<u32, u8> = missing.or_else(move |err| Ok((err as u32) + *err_capture.drops));
    assert_eq!(read.unwrap(), 7u32);
    assert_eq!(err_drops, 1u32);
    let mut explicit_drops = 0u32;
    let owned_capture = Capture { drops: &mut explicit_drops };
    let rejected: Result<u32, u16> = Err(9);
    let consumed: Result<u32, u8> = rejected.or_else(move |err| {
        drop(owned_capture);
        Ok(err as u32)
    });
    assert_eq!(consumed.unwrap(), 9u32);
    assert_eq!(explicit_drops, 1u32);
    let failed: Result<u32, i32> = Err(7);
    let recovered: Result<u32, u8> = failed.or_else(|err| Ok((err as u32) + 1));
    assert_eq!(recovered.unwrap(), 8);
    assert!(check_map_or(None).is_ok());
    match check_map_or(Some(7)) {
        Err(7) => {}
        _ => panic!("expected Err(7)"),
    }
    assert!(check_map_or_else(None).is_ok());
    match check_map_or_else(Some(8)) {
        Err(8) => {}
        _ => panic!("expected Err(8)"),
    }

    // 6. Iterator::find must not be shadowed by blanket assoc fn `find`
    let found = (0usize..10usize).map(|i| i * 3).find(|&v| v == 12);
    assert!(found == Some(12));

    // 7. `&mut |...|` closure temporary + `&mut` struct destructuring
    let mut sum: i32 = 0;
    let arr = [1i32, 2, 3, 4];
    walk_values(&arr, &mut |v| {
        sum += v;
    });
    assert!(sum == 10);

    let mut prog = Program { nests: Nests { tables: Guard { value: (0, 5) } } };
    mutate_nested(&mut prog);
    assert!(prog.nests.tables.value.0 == 77);

    // 8. `&Vec<T>` -> `&[T]` tail deref coercion
    let mut v = Vec::new();
    v.push(11u32);
    v.push(22u32);
    let h = Holder { items: v };
    assert!(h.as_items().len() == 2 && h.as_items()[1] == 22);
}
