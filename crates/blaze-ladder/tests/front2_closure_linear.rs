//! A closure (or a nested async block) in a body that names a `#[blaze::linear]` or
//! `#[blaze::must_handle]` type. The linearity check (borrow_linear.rs `check_body`, blaze-flow-lower
//! linear.rs `check_linear`) lowers the owner's flow again; lowered with the gathered facts alone
//! (front2 borrows.rs `ReadBy`, whose `closure_bodies_checked` is `false`), every closure of the
//! body was refused `Form::Closure` and the body's whole borrow check skipped: 1,031 of the 1,035
//! "borrows not checked: .. form: Closure" notes of blaze's own tree (check-13; 770 in blaze-cli,
//! whose errors are must-handle), plus the one `form: AsyncBlock`. The linearity pass flags a marked
//! value named inside a closure or async block itself (`LinearKind::InClosure`/`InAsyncBlock`) and
//! the same verdict checks each nested body's borrows first (borrows.rs `borrows_of`), so the
//! re-lowering is made with `NestedFacts` (as coroutine_recipes.rs and exact_interior.rs make
//! theirs).
//!
//! - `closure_beside_handled`, `async_block_beside_handled`: accepted (checked to their ends,
//!   no finding). Removing the `NestedFacts::new(..)` wrap in borrow_linear.rs `check_body` turns
//!   them into `[Closure/BodiesUnchecked]` / `AsyncBlock` refusals.
//! - CONTROLS (rule 23): `closure_beside_dropped` (the same with the error dropped: a
//!   `must_handle` finding, not refused), `error_in_closure` (the error dropped inside the closure:
//!   a `must_handle` finding, the closure's), `conflict_beside_handled` (a write while a closure
//!   captured the place by reference: E0506 still found in a must-handle body), `plain_closure`
//!   (no mark: never on the linearity path, accepted before and after).
//! NOT YET RUN (written 2026-11-28 by a write-only lane; red until borrow_linear.rs lowers with
//! `NestedFacts`).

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

fn main() {}
"#;

type Verdict = (Vec<&'static str>, Option<String>);

fn verdicts(names_wanted: &[&str]) -> Vec<(String, Verdict)> {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = std::env::var("HOME").expect("HOME");
    let tc = Toolchain::open(&mut DirShelf::new(format!("{home}/.blaze/v2/toolchain"))).expect("installed toolchain");
    let root = "/closure_linear/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "closure_linear",
        dir: "/closure_linear/",
        root,
        files: &files,
        edition: edition::PackageEdition::of_manifest("2024").expect("Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = Inputs::new(&user, &tc).expect("fixture inputs");
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).expect("fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("checker frame");
    let mut world = ProjectWorld::new(&names, &frame, &sources, alloc).expect("body checker");
    let mut out = Vec::new();
    for &name in names_wanted {
        let key = names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key)).expect("fixture body");
        let (types, borrows) = world.check_borrows(BodyRef::Free(key), alloc);
        assert!(types.is_clean(), "{name}'s types: {types:?}");
        let codes: Vec<&'static str> = borrows.findings.iter().map(|d| d.code).collect();
        let refused = borrows.refused.as_ref().map(|r: &BorrowRefused| std::format!("{r}"));
        std::println!("{name}: codes {codes:?}, refused {refused:?}");
        out.push((name.to_owned(), (codes, refused)));
    }
    out
}

fn of<'r>(rows: &'r [(String, Verdict)], n: &str) -> &'r Verdict {
    &rows.iter().find(|r| r.0 == n).expect("checked above").1
}

/// Checked to its end with no finding.
fn clean(rows: &[(String, Verdict)], n: &str) {
    let (codes, refused) = of(rows, n);
    assert!(codes.is_empty() && refused.is_none(), "CLEAN `{n}`: no finding and checked to its end: {codes:?} {refused:?}");
}

/// A `code` finding, and checked to its end (never the closure refusal standing for a check).
fn found(rows: &[(String, Verdict)], n: &str, code: &str) {
    let (codes, refused) = of(rows, n);
    assert!(codes.contains(&code), "FOUND `{n}`: a `{code}` finding: {codes:?} {refused:?}");
    assert!(refused.is_none(), "`{n}`: checked to its end, not refused: {refused:?}");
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
    found(&rows, "error_in_closure", "must_handle");
    found(&rows, "conflict_beside_handled", "E0506");
}
