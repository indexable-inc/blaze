//! A closure expected as a fn pointer through a block's tail, an inline const, an `if`'s
//! branches or a `match`'s arms takes its signature from that fn pointer (blaze-borrow
//! closure.rs `fn_ptr_expectation`'s `reaches`), and a closure laid from the fn pointer it is
//! coerced to is tied to it slot by slot (lib.rs, the `ClosureFnPointer` arm,
//! `sig_laid_from_fn_ptr`).
//!
//! The case it comes from: blaze-shell layout.rs `with_cached_open_preview` and
//! `with_cached_help_doc` (check-13, "borrowed data escapes outside of closure: a region each
//! call chooses must outlive one the closure keeps"). std's lazy `thread_local!` arm writes
//! `LocalKey::new(const { if needs_drop::<T>() { |init| VAL.get_or_init(init, ..) } else { .. }
//! })` (library/std/src/sys/thread_local/native/mod.rs). Before, the closure's expecting fn
//! pointer (`LocalKey::new(inner: fn(Option<&mut Option<T>>) -> *const T)`) was found only when
//! the closure WAS the argument (through parentheses), so every position of its input was laid
//! per call, the `'static` inside `T` too; `init` handed to the `'static` storage then needed
//! a per-call region to outlive `'static`: a false E0521. rustc accepts it: the expected type
//! reaches each coercion site (the Reference, "Type coercions", "Coercion sites").
//!
//! Rows (each body named; rustc's verdict the oracle):
//! - `CACHE`: a lazy `thread_local!` whose `T` holds `'static` and needs drop: CLEAN.
//! - `direct`: `make(|i| HELD.put(i))`: the closure needs its `T` position to be `'static`
//!   (`HELD: Holder<&'static str>`, invariant); laid from `make`'s fn pointer that position is
//!   `make`'s `T`, the owner's, tied at the coercion: CLEAN. Before the lib.rs change it was
//!   refused `ClosureSigErased` (the guard ran before the tie).
//! - `blocky`, `branchy`, `matchy`: the same closure through `{ .. }`, `if`/`else`, `match`:
//!   CLEAN.
//! - CONTROL `leaks` (rule 23: the cause kept, the effect must stay): `make_static(if c { |x|
//!   x } else { |x| x })` with `fn make_static(f: fn(&u8) -> &'static u8)`: the closure returns
//!   its per-call input as `'static`. rustc refuses it ("lifetime may not live long enough"). It
//!   must be a FINDING: reading the expectation through the `if` must lay the input per call
//!   and the output `'static`, never make the input the owner's.
//!
//! Needs the installed toolchain under `$HOME/.blaze/toolchain`. NOT RUN by the writer (a
//! write-only lane, 2026-11-28).


use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowVerdict;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const MAIN: &str = "use std::cell::RefCell;
use std::marker::PhantomData;

fn main() {}

thread_local! {
    static CACHE: RefCell<Vec<&'static str>> = RefCell::new(Vec::new());
}

pub struct Holder<T>(PhantomData<fn(T) -> T>);

impl<T> Holder<T> {
    pub const fn new() -> Self {
        Holder(PhantomData)
    }
    pub fn put(&self, i: Option<&mut Option<T>>) -> *const T {
        let _ = i;
        std::ptr::null()
    }
}

static HELD: Holder<&'static str> = Holder::new();

pub fn make<T: 'static>(f: fn(Option<&mut Option<T>>) -> *const T) -> fn(Option<&mut Option<T>>) -> *const T {
    f
}

pub fn make_static(f: fn(&u8) -> &'static u8) -> fn(&u8) -> &'static u8 {
    f
}

pub fn direct() -> fn(Option<&mut Option<&'static str>>) -> *const &'static str {
    make(|i| HELD.put(i))
}

pub fn blocky() -> fn(Option<&mut Option<&'static str>>) -> *const &'static str {
    make({ |i| HELD.put(i) })
}

pub fn branchy(c: bool) -> fn(Option<&mut Option<&'static str>>) -> *const &'static str {
    make(if c { |i| HELD.put(i) } else { |i| { HELD.put(i) } })
}

pub fn matchy(c: bool) -> fn(Option<&mut Option<&'static str>>) -> *const &'static str {
    make(match c {
        true => |i| HELD.put(i),
        false => |i| HELD.put(i),
    })
}

pub fn leaks(c: bool) -> fn(&u8) -> &'static u8 {
    make_static(if c { |x| x } else { |x| x })
}
";

fn shown(item: &str, v: &BorrowVerdict<'_>) -> String {
    let found: Vec<String> = v.findings.iter().map(|d| format!("{} at {:?}: {}", d.code, item.get(crate::must_ok(usize::try_from(d.start), "source offset")..crate::must_ok(usize::try_from(d.end), "source offset")).unwrap_or("<out of range>"), d.text)).collect();
    format!("{found:?} refused {:?}", v.refused)
}

#[test]
fn a_closure_expected_as_a_fn_pointer_through_blocks_and_branches_takes_its_signature() {
    let heap = blaze_own::testing::heap();
    let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let files = [("/sites/src/main.rs".to_string(), MAIN.to_string())];
    let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
    let user = UserCrate { name: "sites", dir: "/sites/", root: "/sites/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));

    let sources = [SourceFile { path: "src/main.rs", text: MAIN }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the command's frame");
    let mut world = ProjectWorld::new(&names, &frame, &sources, heap.alloc()).unwrap_or_else(|e| panic!("front2: {e}"));
    let bodies = world.bodies(heap.alloc());
    let name_of = |b: &BodyRef<'_>| -> String {
        match b {
            BodyRef::Free(k) => names.item_text(*k).and_then(|t| t.name).unwrap_or("?").to_string(),
            BodyRef::Member { name, .. } => name.to_string(),
        }
    };
    let find = |n: &str| bodies.iter().find(|(b, _)| name_of(b) == n).map(|(b, _)| *b).unwrap_or_else(|| panic!("`{n}` listed"));
    let text_of = |b: BodyRef<'_>| {
        let k = match b {
            BodyRef::Free(k) => k,
            BodyRef::Member { container, .. } => container,
        };
        crate::must_some(names.item_text(k), "the body's item text").text
    };

    // Print every verdict first, so one run shows them all, whichever assertion fails.
    let mut verdicts = Vec::new();
    for n in ["CACHE", "direct", "blocky", "branchy", "matchy", "leaks"] {
        let b = find(n);
        let (types, v) = world.check_borrows(b, heap.alloc());
        let line = shown(text_of(b), &v);
        println!("borrows {n}: types clean {} {line}", types.is_clean());
        verdicts.push((n, types.is_clean(), v.refused.is_none(), v.findings.len(), line));
    }
    let of = |n: &str| crate::must_some(verdicts.iter().find(|row| row.0 == n), "checked above");

    for n in ["CACHE", "direct", "blocky", "branchy", "matchy"] {
        let (_, types, checked, found, line) = of(n);
        assert!(*types, "`{n}`: its types are not clean: {line}");
        assert!(*checked, "`{n}` not borrow-checked (refused): {line}");
        assert_eq!(*found, 0, "ORACLE `{n}`: rustc accepts it: {line}");
    }
    let (_, types, checked, found, line) = of("leaks");
    assert!(*types, "CONTROL `leaks`: its types are not clean: {line}");
    assert!(*checked, "CONTROL `leaks` not borrow-checked (refused): {line}");
    assert!(*found > 0, "CONTROL `leaks`: rustc refuses it (a per-call input returned as 'static), yet it checked clean: {line}");
}
