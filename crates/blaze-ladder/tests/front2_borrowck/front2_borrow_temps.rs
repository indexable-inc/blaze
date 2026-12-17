//! Temporary scopes and drop order on exit, by cause, each with its twin (rule 23). Every
//! ORACLE case is accepted by rustc; every TWIN refused by it.
//!
//! 1. A constant initializer's extending borrows make `'static` temporaries (rustc region.rs
//!    `resolve_body`: "temporaries ... in constant initializers may be extended to have
//!    'static lifetimes, using the same syntactical rules used for `let` initializers").
//!    blaze-borrow dropped them at the body's end under the returned borrow: a false
//!    "a reference to a local or temporary value is returned" (tempo evm handler/config.rs:60
//!    and eight more).
//!    - `C_EXT`: `const C_EXT: &S = &mk();`: clean.
//!    - TWIN `fn_ext`: the same `&mk()` returned from a fn: E0515.
//! 2. "the argument(s) to an extending tuple struct or tuple variant constructor expression"
//!    are extending (rustc region.rs: "Recurse into tuple constructors"): tempo fuzz-harness
//!    execute.rs:236 (`Contracts(&[&cache.contracts])`), zone_verifier/mod.rs:463.
//!    - `ctor_ext`: `let w = W(&String::new());` then `w` used: clean.
//!    - TWIN `call_noext`: `let w = id(&String::new());` then `w` used: E0716.
//! 3. `&ET` extends down `*ET | ET[..] | ET.f` (rustc `record_subexpr_extended_temp_scopes`):
//!    `&mut *c.borrow_mut()` extends the `RefMut` the overloaded deref borrows (tempo
//!    fuzz-harness invariants/views.rs:155).
//!    - `deref_ext`: `let v = &mut *c.borrow_mut();` then `v` used: clean.
//!    - TWIN `deref_noext`: `let v = first(&mut *c.borrow_mut());` then `v` used: E0716.
//! 4. On an exit (`?`, `return`, `break`) scopes unwind innermost first: a `for` statement's
//!    temporary (`read()?`'s `String`) after the iterator variable borrowing it. The lowering
//!    dropped every temporary before every variable (tempo corpus fuzz.rs:390, :391;
//!    precompiles storage_tests/vecs.rs:28, tip403_registry/mod.rs:1147).
//!    - `exit_order`: `for line in read()?.lines() { n += parse(line)?; }`: clean.
//!    - TWIN `exit_keep`: a variable from before the `for` keeps a borrow of its temporary
//!      past the statement: E0716 (the temporary still dies at the statement's end).
//! 5. An array expression relates each element one way into the element type (the Reference,
//!    "Array and array index expressions"; was one hub, `Unified::AggregateHub`).
//!    - `arr`: `[x, y]` of `&'a u8`, `&'b u8`, `x` returned as `&'a`: clean, not refused.
//!    - TWIN `arr_escape`: `arr[0]` returned as `&'b`: not clean.
//! NOT YET RUN (written 2026-11-21 by a write-only lane). UNSURE: that a `const` item's body is
//! found by name and checked as `BodyRef::Free` as a fn's is.

use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowRefused;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::Covariant;
use blaze_own::cap::Vec;

const SOURCE: &str = r#"
use std::cell::RefCell;

pub struct S {
    pub v: u8,
}

pub const fn mk() -> S {
    S { v: 1 }
}

pub const C_EXT: &S = &mk();

fn fn_ext() -> &'static S {
    &mk()
}

pub struct W<'a>(pub &'a String);

fn id(s: &String) -> &String {
    s
}

fn ctor_ext() -> usize {
    let w = W(&String::new());
    w.0.len()
}

fn call_noext() -> usize {
    let w = id(&String::new());
    w.len()
}

fn first(v: &mut Vec<u8>) -> &mut u8 {
    &mut v[0]
}

fn deref_ext(c: &RefCell<Vec<u8>>) -> usize {
    let v = &mut *c.borrow_mut();
    v.push(1);
    v.len()
}

fn deref_noext(c: &RefCell<Vec<u8>>) -> u8 {
    let v = first(&mut *c.borrow_mut());
    *v
}

fn read() -> Result<String, ()> {
    Ok(String::new())
}

fn parse(s: &str) -> Result<u32, ()> {
    s.parse::<u32>().map_err(|_| ())
}

fn exit_order() -> Result<u32, ()> {
    let mut n = 0;
    for line in read()?.lines() {
        n += parse(line)?;
    }
    Ok(n)
}

fn exit_keep() -> Result<usize, ()> {
    let mut keep: Vec<&str> = Vec::new();
    for line in read()?.lines() {
        keep.push(line);
        parse(line)?;
    }
    Ok(keep.len())
}

fn arr<'a, 'b>(x: &'a u8, y: &'b u8) -> &'a u8 {
    let _arr = [x, y];
    x
}

fn arr_escape<'a, 'b>(x: &'a u8, y: &'b u8) -> &'b u8 {
    let arr = [x, y];
    arr[0]
}

pub struct FieldName<const N: usize>([u8; N]);
impl<const N: usize> FieldName<N> {
    pub const fn new() -> Self {
        Self([b'a'; N])
    }
    pub const fn as_str(&self) -> &str {
        "a"
    }
}

pub struct FieldSet {
    pub names: &'static [&'static str],
}
impl FieldSet {
    pub const fn new(names: &'static [&'static str]) -> Self {
        Self { names }
    }
}

pub struct Meta<'a> {
    pub name: &'a str,
    pub fields: FieldSet,
}
impl<'a> Meta<'a> {
    pub const fn new(name: &'a str, fields: FieldSet) -> Self {
        Self { name, fields }
    }
}

pub static STATIC_META: Meta<'static> = {
    Meta::new(
        "ev",
        FieldSet::new(&[{
            const NAME: FieldName<1> = FieldName::new();
            NAME.as_str()
        }]),
    )
};

fn fn_meta_non_promotable() -> Meta<'static> {
    Meta::new(
        "ev",
        FieldSet::new(&[{
            const NAME: FieldName<1> = FieldName::new();
            NAME.as_str()
        }]),
    )
}

pub static STATIC_LOCAL_BORROW: &'static u8 = {
    let x = 1u8;
    &x
};

pub const fn wrap_str(s: &'static String) -> W<'static> {
    W(s)
}

pub static STATIC_DROP_NONEXT: W<'static> = wrap_str(&String::new());

pub struct CellRef<'a>(pub &'a std::cell::UnsafeCell<u8>);
unsafe impl Sync for CellRef<'_> {}
pub const fn wrap_cell(c: &'static std::cell::UnsafeCell<u8>) -> CellRef<'static> {
    CellRef(c)
}

pub static STATIC_CELL_NONEXT: CellRef<'static> = wrap_cell(&std::cell::UnsafeCell::new(1));

pub const fn id_ref<'a>(r: &'a &'a u8) -> &'a &'a u8 {
    r
}

pub static STATIC_INNER_DANGLING: &'static &'static u8 = id_ref(&{
    let y = 1u8;
    &y
});

struct DropRef<'a>(&'a u8);
impl Drop for DropRef<'_> {
    fn drop(&mut self) {}
}

fn closure_ref_capture_in_arc_drop_order() {
    let holder;
    let names = "field";
    holder = std::sync::Arc::new(|v: u8| (names, v));
    let _ = holder(1);
}

fn closure_drop_capture_in_arc_drop_order() {
    let holder;
    let x = 1u8;
    let g = DropRef(&x);
    holder = std::sync::Arc::new(move || {
        let _ = &g;
    });
    holder();
}

static STATIC_LAZY: std::sync::LazyLock<Vec<u8>> = std::sync::LazyLock::new(Vec::new);
const CONST_VEC: Vec<u8> = Vec::new();

fn slice_id(s: &[u8]) -> &[u8] {
    s
}

fn static_lazylock_deref() -> usize {
    let r = slice_id(&*STATIC_LAZY);
    r.len()
}

fn const_vec_deref_temp() -> usize {
    let r = slice_id(&*CONST_VEC);
    r.len()
}

struct OuterWriter<W: std::io::Write>(std::io::BufWriter<W>);

fn transitive_strict_drop_in_outer(c: bool) -> Vec<u8> {
    let mut out = Vec::new();
    let w = OuterWriter(std::io::BufWriter::new(&mut out));
    if c {
        drop(w);
    }
    out
}

fn side_effect_u32() -> u32 {
    1
}

fn mut_empty_array_iter_mut<'a>() -> core::slice::IterMut<'a, u32> {
    [].iter_mut()
}

fn mut_empty_array_ref() -> &'static mut [u32] {
    &mut []
}

fn mut_empty_array_as_mut_slice() -> &'static mut [u32] {
    [].as_mut_slice()
}

fn mut_empty_repeat_const<'a>() -> core::slice::IterMut<'a, u32> {
    [0u32; 0].iter_mut()
}

fn mut_nonempty_array_iter_mut<'a>() -> core::slice::IterMut<'a, u32> {
    [1u32].iter_mut()
}

fn mut_empty_repeat_side_effect<'a>() -> core::slice::IterMut<'a, u32> {
    [side_effect_u32(); 0].iter_mut()
}

fn mut_empty_repeat_local_ref<'a>() -> &'static mut [&'a mut u32] {
    let mut x = 1u32;
    &mut [&mut x; 0]
}

#[repr(align(8))]
struct AlignedData<T>(T);

impl<T> std::ops::Deref for AlignedData<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> std::ops::DerefMut for AlignedData<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

const TEST_DATA: AlignedData<[u8; 4]> = AlignedData([1, 2, 3, 4]);
const CELL_DATA: AlignedData<std::cell::Cell<u8>> = AlignedData(std::cell::Cell::new(1));

struct DropWrap([u8; 4]);
impl Drop for DropWrap {
    fn drop(&mut self) {}
}
impl std::ops::Deref for DropWrap {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}
const DROP_DATA: DropWrap = DropWrap([1, 2, 3, 4]);

fn const_freeze_deref_explicit() -> &'static [u8] {
    &*TEST_DATA
}

fn const_freeze_deref_call() -> usize {
    let r = slice_id(&*TEST_DATA);
    r.len()
}

fn const_freeze_deref_autoderef() -> &'static [u8] {
    TEST_DATA.as_slice()
}

fn const_cell_deref_not_promoted() -> &'static std::cell::Cell<u8> {
    &*CELL_DATA
}

fn const_drop_deref_not_promoted() -> &'static [u8] {
    &*DROP_DATA
}

fn const_deref_mut_not_promoted() -> &'static mut [u8] {
    &mut *TEST_DATA
}

fn main() {}
"#;

type Verdict = (Covariant<'static, Vec<&'static str>>, Option<BorrowRefused>);

fn verdicts(names_wanted: impl Iterator<Item = &'static str>) -> Covariant<'static, Vec<(&'static str, Verdict)>> {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/temps/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "temps",
        dir: "/temps/",
        root,
        files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "body checker");
    let mut out = Covariant::new(Vec::new(), alloc);
    for name in names_wanted {
        let key = crate::must_some(names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key)), "fixture body");
        let (types, borrows) = world.check_borrows(BodyRef::Free(key), alloc);
        assert!(types.is_clean(), "{name}'s types: {types:?}");
        with alloc = alloc {
            let mut codes = Covariant::new(Vec::with_capacity(borrows.findings.len()), alloc);
            codes.extend_from_iter(borrows.findings.iter().map(|d| d.code));
            out.push((name, (codes, borrows.refused)));
        }
    }
    out
}

fn of<'r>(rows: &'r [(&'static str, Verdict)], n: &str) -> &'r Verdict {
    &crate::must_some(rows.iter().find(|r| r.0 == n), "checked above").1
}

#[test]
fn temporaries_live_and_die_where_rust_says() {
    let oracles = [
        "C_EXT",
        "ctor_ext",
        "deref_ext",
        "exit_order",
        "arr",
        "STATIC_META",
        "closure_ref_capture_in_arc_drop_order",
        "static_lazylock_deref",
        "mut_empty_array_iter_mut",
        "mut_empty_array_ref",
        "mut_empty_array_as_mut_slice",
        "mut_empty_repeat_const",
        "const_freeze_deref_explicit",
        "const_freeze_deref_call",
        "const_freeze_deref_autoderef",
    ];
    let twins = [
        "fn_ext",
        "call_noext",
        "deref_noext",
        "exit_keep",
        "arr_escape",
        "fn_meta_non_promotable",
        "STATIC_LOCAL_BORROW",
        "STATIC_DROP_NONEXT",
        "STATIC_CELL_NONEXT",
        "STATIC_INNER_DANGLING",
        "closure_drop_capture_in_arc_drop_order",
        "const_vec_deref_temp",
        "transitive_strict_drop_in_outer",
        "mut_nonempty_array_iter_mut",
        "mut_empty_repeat_side_effect",
        "mut_empty_repeat_local_ref",
        "const_cell_deref_not_promoted",
        "const_drop_deref_not_promoted",
        "const_deref_mut_not_promoted",
    ];
    let rows = verdicts(oracles.into_iter().chain(twins));
    for n in oracles {
        let (codes, refused) = of(&rows, n);
        assert!(codes.is_empty() && refused.is_none(), "ORACLE `{n}`: rustc accepts it; checked clean: {codes:?} {refused:?}");
    }
    for n in twins {
        let (codes, refused) = of(&rows, n);
        assert!(!codes.is_empty(), "TWIN `{n}`: rustc refuses it; a finding must be reported: {codes:?} {refused:?}");
    }
}
