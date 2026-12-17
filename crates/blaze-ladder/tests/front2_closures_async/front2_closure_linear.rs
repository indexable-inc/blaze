//! Closures in a body that names a `#[blaze::linear]` or `#[blaze::must_handle]` type
//! (linear.md rule 8). The linearity check (borrow_linear.rs `check_body`, blaze-borrow
//! linear.rs `check_linear`) lowers the owner's flow again, then each closure naming a marked
//! value as its own flow (closure.rs `lower_closure_linear`), its parameters and owned captures
//! live on entry; the re-lowering is made with `NestedFacts` (as coroutine_recipes.rs and
//! exact_interior.rs make theirs), so a closure's value is laid instead of refusing the body.
//!
//! - `a_closure_in_a_marked_body_is_checked_not_refused`: `closure_beside_handled`,
//!   `async_block_beside_handled`, `plain_closure` accepted / CONTROLS `closure_beside_dropped`
//!   (the owner's `let _ = f();`), `error_in_closure` (the closure's `let _ = f();`: now the
//!   closure flow's own `Dropped`, no longer the `InClosure` refusal), `conflict_beside_handled`
//!   (E0506 still found in a must-handle body). Removing the `NestedFacts::new(..)` wrap in
//!   borrow_linear.rs turns the accepted ones into `[Closure/BodiesUnchecked]` refusals.
//! - `error_adapters_hand_the_error_on` (the 2,099 blaze-cli rows of check-15): `map_err_wrap`,
//!   `map_err_fields`, `map_err_path`, `unwrap_or_else_panics`, `param_by_variant`,
//!   `ok_or_else_unmarked` accepted / CONTROLS `map_err_wild` (`|_|`: the `_` moves nothing, as
//!   `let _ =`), `map_err_logged` (read by reference, then `Outer::Other`), `map_err_formatted`
//!   (`Said::Text(format!("{e}"))`: formatting reads by reference; CONTROL of it
//!   `map_err_formatted_kept`, formatted then moved into `Outer::Store`), `unwrap_or_else_default`
//!   (`|_| 0`), `param_variant_wild` (an `_` arm), `unwrap_or_else_path` (a fn path where the
//!   closure was: a discard at the call, linear.rs `closure_arg`).
//! - `captures_are_consumed_where_they_live`: `by_ref_capture` (the closure borrows, the owner
//!   returns it), `moved_into_fn_once` (consumed in the body of a closure an `FnOnce` callee
//!   takes), `stored_then_called` (an `FnOnce` local called: the call moves it) accepted /
//!   CONTROLS `by_ref_capture_dropped` (the owner drops it), `moved_not_consumed` (the body only
//!   reads it), `stored_never_called` (the closure value's scope ends holding it),
//!   `held_by_fn` (`HeldByFnClosure`: an `Fn` closure's by-value capture can only be dropped).
//! - `nested_closures_and_returns`: `nested_closure`, `closure_returns_error_handled` accepted /
//!   CONTROLS `nested_closure_dropped` (the inner closure drops its parameter),
//!   `closure_returns_error` (a call's result holds what its type holds: dropped in the caller).
//! - `the_rows_dump_shows_each_statement`: `check_borrows_shown` writes each linear flow's rows
//!   and their bits per statement (linear.rs `Pass::show_rows`).
//! NOT YET RUN (written 2026-11-28 by write-only lanes; needs closure.rs `lower_closure_linear`
//! and borrows.rs passing `show` to `check_body`, the coordinator's patch).

use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowRefused;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const SOURCE: &str = r#"
#[blaze::must_handle]
pub enum E {
    NotFound,
    Other(u32),
}

#[blaze::must_handle]
pub enum Outer {
    Store(E),
    Wrapped { why: E },
    Other,
}

#[blaze::linear]
pub struct Txn {
    id: u32,
}

impl Txn {
    pub fn open() -> Txn {
        Txn { id: 1 }
    }

    #[blaze::consumes]
    pub fn commit(self) {
        let Txn { id: _ } = self;
    }
}

pub fn f() -> Result<u8, E> {
    Ok(1)
}

fn closure_beside_handled() -> Result<u8, E> {
    let n = f()?;
    let add = |x: u8| x + 1;
    Ok(add(n))
}

fn async_block_beside_handled() -> Result<u8, E> {
    let n = f()?;
    let _later = async { 1u8 };
    Ok(n)
}

fn closure_beside_dropped() -> u8 {
    let _ = f();
    let add = |x: u8| x + 1;
    add(1)
}

fn error_in_closure() -> u8 {
    let c = || {
        let _ = f();
        1u8
    };
    c()
}

fn conflict_beside_handled() -> Result<u8, E> {
    let mut v = f()?;
    let read = || v;
    v = 1;
    Ok(read())
}

fn plain_closure(n: u8) -> u8 {
    let add = |x: u8| x + n;
    add(1)
}

fn map_err_wrap() -> Result<u8, Outer> {
    f().map_err(|e| Outer::Store(e))
}

fn map_err_fields() -> Result<u8, Outer> {
    f().map_err(|e| Outer::Wrapped { why: e })
}

fn map_err_path() -> Result<u8, Outer> {
    f().map_err(Outer::Store)
}

fn map_err_wild() -> Result<u8, Outer> {
    f().map_err(|_| Outer::Other)
}

fn map_err_logged() -> Result<u8, Outer> {
    f().map_err(|e| {
        let _seen = &e;
        Outer::Other
    })
}

impl core::fmt::Display for E {
    fn fmt(&self, w: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            E::NotFound => w.write_str("not found"),
            E::Other(n) => write!(w, "other {n}"),
        }
    }
}

pub enum Said {
    Text(String),
}

fn map_err_formatted() -> Result<u8, Said> {
    f().map_err(|e| Said::Text(format!("{e}")))
}

fn map_err_formatted_kept() -> Result<u8, Outer> {
    f().map_err(|e| {
        let _said = format!("{e}");
        Outer::Store(e)
    })
}

fn unwrap_or_else_panics() -> u8 {
    f().unwrap_or_else(|e| {
        let _seen = &e;
        panic!("refused")
    })
}

fn unwrap_or_else_default() -> u8 {
    f().unwrap_or_else(|_| 0)
}

fn zero(e: E) -> u8 {
    match e {
        E::NotFound => 0,
        E::Other(n) => n as u8,
    }
}

fn unwrap_or_else_path() -> u8 {
    f().unwrap_or_else(zero)
}

fn param_by_variant() -> u8 {
    f().unwrap_or_else(|e| match e {
        E::NotFound => 0,
        E::Other(n) => n as u8,
    })
}

fn param_variant_wild() -> u8 {
    f().unwrap_or_else(|e| match e {
        E::NotFound => 0,
        _ => 1,
    })
}

fn ok_or_else_unmarked(o: Option<u8>) -> Result<u8, E> {
    o.ok_or_else(|| E::NotFound)
}

fn by_ref_capture() -> Result<u8, E> {
    let r = f();
    let peek = || r.is_ok();
    let _ok = peek();
    r
}

fn by_ref_capture_dropped() -> Result<u8, E> {
    let r = f();
    let peek = || r.is_ok();
    let _ok = peek();
    Ok(1)
}

fn call_once<F: FnOnce() -> u8>(c: F) -> u8 {
    c()
}

fn moved_into_fn_once() -> u8 {
    let t = Txn::open();
    call_once(move || {
        t.commit();
        1
    })
}

fn moved_not_consumed() -> u8 {
    let t = Txn::open();
    call_once(move || {
        let _seen = &t;
        1
    })
}

fn stored_then_called() {
    let t = Txn::open();
    let c = move || t.commit();
    c();
}

fn stored_never_called() {
    let t = Txn::open();
    let _c = move || t.commit();
}

fn held_by_fn() -> u32 {
    let t = Txn::open();
    let peek = move || {
        let r = &t;
        r.id
    };
    peek() + peek()
}

fn nested_closure() -> Result<u8, Outer> {
    f().map_err(|e| {
        let wrap = |x: E| Outer::Store(x);
        wrap(e)
    })
}

fn nested_closure_dropped() -> Result<u8, Outer> {
    f().map_err(|e| {
        let wrap = |x: E| {
            let _seen = &x;
            Outer::Other
        };
        wrap(e)
    })
}

fn closure_returns_error() -> u8 {
    let make = || E::NotFound;
    let _e = make();
    1
}

fn closure_returns_error_handled() -> Result<u8, E> {
    let make = || E::NotFound;
    Err(make())
}

fn main() {}
"#;

/// Each finding's code and text, and the refusal shown.
type Verdict = (Vec<(&'static str, &'static str)>, Option<String>);

/// Each named body of `SOURCE` handed to `each` with the one world they are checked in.
fn world_rows<T>(names_wanted: &[&str], mut each: impl for<'n, 'a> FnMut(&str, &mut ProjectWorld<'n>, BodyRef<'n>, blaze_own::Alloc<'a>) -> T) -> Vec<(String, T)> {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/closure_linear/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "closure_linear",
        dir: "/closure_linear/",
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
    let mut out = Vec::new();
    for &name in names_wanted {
        let key = crate::must_some(names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key)), "fixture body");
        out.push((name.to_owned(), each(name, &mut world, BodyRef::Free(key), alloc)));
    }
    out
}

fn verdicts(names_wanted: &[&str]) -> Vec<(String, Verdict)> {
    world_rows(names_wanted, |name, world, body, alloc| {
        let (types, borrows) = world.check_borrows(body, alloc);
        assert!(types.is_clean(), "{name}'s types: {types:?}");
        let codes: Vec<(&'static str, &'static str)> = borrows.findings.iter().map(|d| (d.code, d.text)).collect();
        let refused = borrows.refused.as_ref().map(|r: &BorrowRefused| std::format!("{r}"));
        std::println!("{name}: findings {codes:?}, refused {refused:?}");
        (codes, refused)
    })
}

fn of<'r>(rows: &'r [(String, Verdict)], n: &str) -> &'r Verdict {
    &crate::must_some(rows.iter().find(|r| r.0 == n), "checked above").1
}

/// Checked to its end with no finding.
fn clean(rows: &[(String, Verdict)], n: &str) {
    let (codes, refused) = of(rows, n);
    assert!(codes.is_empty() && refused.is_none(), "CLEAN `{n}`: no finding and checked to its end: {codes:?} {refused:?}");
}

/// A `code` finding, and checked to its end (never a refusal standing for a check).
fn found(rows: &[(String, Verdict)], n: &str, code: &str) {
    let (codes, refused) = of(rows, n);
    assert!(codes.iter().any(|&(c, _)| c == code), "FOUND `{n}`: a `{code}` finding: {codes:?} {refused:?}");
    assert!(refused.is_none(), "`{n}`: checked to its end, not refused: {refused:?}");
}

/// A `code` finding whose text says `says`.
fn found_saying(rows: &[(String, Verdict)], n: &str, code: &str, says: &str) {
    found(rows, n, code);
    let (codes, _) = of(rows, n);
    assert!(codes.iter().any(|&(c, t)| c == code && t.contains(says)), "`{n}`: a `{code}` finding saying {says:?}: {codes:?}");
}

#[test]
fn a_closure_in_a_marked_body_is_checked_not_refused() {
    let rows = verdicts(&[
        "closure_beside_handled",
        "async_block_beside_handled",
        "closure_beside_dropped",
        "error_in_closure",
        "conflict_beside_handled",
        "plain_closure",
    ]);
    for n in ["closure_beside_handled", "async_block_beside_handled", "plain_closure"] {
        clean(&rows, n);
    }
    found(&rows, "closure_beside_dropped", "must_handle");
    found_saying(&rows, "error_in_closure", "must_handle", "a must-handle error is dropped here");
    found(&rows, "conflict_beside_handled", "E0506");
}

/// The error adapter: a must-handle error is the closure's parameter, consumed by moving it into
/// the result. Each accepted shape beside the control that drops the error inside the closure.
#[test]
fn error_adapters_hand_the_error_on() {
    let rows = verdicts(&[
        "map_err_wrap",
        "map_err_fields",
        "map_err_path",
        "map_err_wild",
        "map_err_logged",
        "unwrap_or_else_panics",
        "unwrap_or_else_default",
        "unwrap_or_else_path",
        "param_by_variant",
        "param_variant_wild",
        "ok_or_else_unmarked",
        "map_err_formatted",
        "map_err_formatted_kept",
    ]);
    for n in ["map_err_wrap", "map_err_fields", "map_err_path", "unwrap_or_else_panics", "param_by_variant", "ok_or_else_unmarked", "map_err_formatted_kept"] {
        clean(&rows, n);
    }
    // M2: `format!("{e}")` reads `e` by reference (a consume it is not), so the closure that
    // only formats it drops it: `Dropped` inside the closure.
    for n in ["map_err_wild", "map_err_logged", "unwrap_or_else_default", "param_variant_wild", "map_err_formatted"] {
        found_saying(&rows, n, "must_handle", "a must-handle error is dropped here");
    }
    found_saying(&rows, "unwrap_or_else_path", "must_handle", "discards the `Err`");
}

/// A capture by reference changes nothing; one by value is the closure value's, consumed where
/// the closure is called or given on, a finding where it is dropped.
#[test]
fn captures_are_consumed_where_they_live() {
    let rows = verdicts(&[
        "by_ref_capture",
        "by_ref_capture_dropped",
        "moved_into_fn_once",
        "moved_not_consumed",
        "stored_then_called",
        "stored_never_called",
        "held_by_fn",
    ]);
    for n in ["by_ref_capture", "moved_into_fn_once", "stored_then_called"] {
        clean(&rows, n);
    }
    found(&rows, "by_ref_capture_dropped", "must_handle");
    for n in ["moved_not_consumed", "stored_never_called"] {
        found(&rows, n, "linear");
    }
    found_saying(&rows, "held_by_fn", "linear", "`Fn`/`FnMut` closure");
}

#[test]
fn nested_closures_and_returns() {
    let rows = verdicts(&["nested_closure", "nested_closure_dropped", "closure_returns_error", "closure_returns_error_handled"]);
    for n in ["nested_closure", "closure_returns_error_handled"] {
        clean(&rows, n);
    }
    for n in ["nested_closure_dropped", "closure_returns_error"] {
        found(&rows, n, "must_handle");
    }
}

/// The rows dump (linear.rs `Pass::show_layout`, `Pass::show_rows`) for one small body: the
/// owner's flow and the closure's, each row with its type's bits, and per statement the rows
/// still holding a value. `map_err_wild`'s closure keeps its parameter's `M` to its return.
#[test]
fn the_rows_dump_shows_each_statement() {
    let rows = world_rows(&["map_err_wild"], |name, world, body, alloc| {
        let mut shown = String::new();
        let (types, _) = world.check_borrows_shown(body, &mut shown, alloc);
        assert!(types.is_clean(), "{name}'s types: {types:?}");
        shown
    });
    let shown = &rows[0].1;
    std::println!("{shown}");
    assert!(shown.contains("linear flow of the owner:"), "the owner's rows: {shown}");
    assert!(shown.contains("linear flow of closure e"), "the closure's rows: {shown}");
    assert!(shown.contains(" type own M rest -"), "a row typed as a must-handle error: {shown}");
    assert!(shown.contains("=M/-"), "a statement after which a row holds the error: {shown}");
    assert!(shown.contains(" return "), "the closure's return, where the error is still held: {shown}");
}
