//! The linearity check (linear.md, errors-must-be-handled.md phase 2) on the borrow check's
//! path, by case, each beside its control (rule 23): the line named in a case's comment is the
//! one whose removal (or addition) flips it. A refused case carries a `linear` or `must_handle`
//! finding; an accepted one carries neither and is not refused (a check that did not run to its
//! end is a refusal, never a pass).
//!
//! - `scope_end` (refused) / `consumes` (accepted): `t.commit();` flips it.
//! - `into_struct` (refused): the linear value moved into an unmarked struct, the struct
//!   dropped / `into_struct_returned` (accepted): `w` returned.
//! - `returned` (accepted) / `scope_end`.
//! - `q_edge` (refused): `?` exits while `t` is live / `q_consumed_first` (accepted): the
//!   `t.commit();` moved above the `?`.
//! - `overwrite` (refused): `t = Txn::open();` drops the old value / `reassign_after_consume`
//!   (accepted): `t.commit();` before the assignment.
//! - `forget` (refused): `core::mem::forget(t)` / `consumes`.
//! - `drop_with_one`, `drop_with_two`, `drop_with_none` (all refused: the implicit `DropWith`
//!   elaboration is not built, so a linear value at its scope's end is refused whatever is in
//!   scope; drop-with.md) / `drop_with_explicit` (accepted): `b.drop_with(&cx);`.
//! - must-handle: `let_discard` (`let _ = f();`, refused), `ok_discard` (`f().ok();`, refused),
//!   `match_variants` (every `Err` handled by variant or passed up, accepted), `question`
//!   (`f()?`, accepted).
//! - patterns (each accepted case / its control with one subpattern made `_`):
//!   `nested_variants` / `nested_wild` (`Err(Outer::Inner(E::NotFound))`), `or_variants`,
//!   `or_binding` / `or_binding_wild` (an or-pattern that binds), `tuple_variants` /
//!   `tuple_wild` (a tuple of results), `let_else_nested` / `let_else_wild`.
//! - async: `async_handled` / `async_dropped` (`let _ = f();`), `async_consumed_first` /
//!   `async_across_await` (`t.commit();` below the `.await`), `in_async_block` (refused by kind).
//! - a split temporary: `split_question` (`let (a, n, b) = pair()?;`), `split_match` (the same
//!   through `match pair() { Ok(v) => v, .. }`), both accepted / `split_one_left` (refused):
//!   `b.commit();` removed.
//! - `plain`: a program with no mark, unchanged (no finding, not refused).
//! - Generic instantiation (rule 4): `unmarked_generic` (refused by the spec) /
//!   `marked_generic` (accepted): their own test, red until blaze-lower keeps a generic
//!   parameter's attributes (`#[blaze::linear] T`); today a marked value moved into any call is
//!   taken as consumed.
//! NOT YET RUN (written 2026-11-27 by a write-only lane).

use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowRefused;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const SOURCE: &str = r#"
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

pub struct Wrap {
    pub t: Txn,
}

#[blaze::drop_with]
pub trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

pub struct Cx {
    pub n: u32,
}

#[blaze::linear]
pub struct Buf {
    pub len: u32,
}

impl<'a> DropWith<&'a Cx> for Buf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Cx) {
        let Buf { len: _ } = self;
        let _ = cx.n;
    }
}

#[blaze::must_handle]
pub enum E {
    NotFound,
    Other(u32),
}

pub fn f() -> Result<u8, E> {
    Ok(1)
}

fn scope_end() {
    let t = Txn::open();
}

fn consumes() {
    let t = Txn::open();
    t.commit();
}

fn into_struct() {
    let w = Wrap { t: Txn::open() };
}

fn into_struct_returned() -> Wrap {
    let w = Wrap { t: Txn::open() };
    w
}

fn returned() -> Txn {
    Txn::open()
}

fn q_edge(x: Result<u8, u8>) -> Result<u8, u8> {
    let t = Txn::open();
    let v = x?;
    t.commit();
    Ok(v)
}

fn q_consumed_first(x: Result<u8, u8>) -> Result<u8, u8> {
    let t = Txn::open();
    t.commit();
    let v = x?;
    Ok(v)
}

fn overwrite() {
    let mut t = Txn::open();
    t = Txn::open();
    t.commit();
}

fn reassign_after_consume() {
    let mut t = Txn::open();
    t.commit();
    t = Txn::open();
    t.commit();
}

fn forget() {
    let t = Txn::open();
    core::mem::forget(t);
}

fn drop_with_one() {
    let cx = Cx { n: 0 };
    let b = Buf { len: cx.n };
}

fn drop_with_two() {
    let cx = Cx { n: 0 };
    let other = Cx { n: 1 };
    let b = Buf { len: cx.n + other.n };
}

fn drop_with_none() {
    let b = Buf { len: 0 };
}

fn drop_with_explicit() {
    let cx = Cx { n: 0 };
    let b = Buf { len: cx.n };
    b.drop_with(&cx);
}

fn let_discard() {
    let _ = f();
}

fn ok_discard() {
    f().ok();
}

fn match_variants() -> Result<u8, E> {
    let v = match f() {
        Ok(v) => v,
        Err(E::NotFound) => 0,
        Err(e) => return Err(e),
    };
    Ok(v)
}

fn question() -> Result<u8, E> {
    let v = f()?;
    Ok(v)
}

pub enum Outer {
    Inner(E),
    Plain,
}

pub fn g() -> Result<u32, E> {
    Ok(1)
}

fn nested_variants(r: Result<u8, Outer>) -> u8 {
    match r {
        Ok(v) => v,
        Err(Outer::Inner(E::NotFound)) => 0,
        Err(Outer::Inner(E::Other(_))) => 1,
        Err(Outer::Plain) => 2,
    }
}

fn nested_wild(r: Result<u8, Outer>) -> u8 {
    match r {
        Ok(v) => v,
        Err(Outer::Inner(_)) => 0,
        Err(Outer::Plain) => 2,
    }
}

fn or_variants() -> u8 {
    match f() {
        Ok(v) => v,
        Err(E::NotFound | E::Other(_)) => 0,
    }
}

fn or_binding() -> u32 {
    match g() {
        Ok(v) | Err(E::Other(v)) => v,
        Err(E::NotFound) => 0,
    }
}

fn or_binding_wild() -> u32 {
    match g() {
        Ok(v) | Err(E::Other(v)) => v,
        Err(_) => 0,
    }
}

fn tuple_variants() -> Result<u8, E> {
    match (f(), f()) {
        (Ok(a), Ok(b)) => Ok(a + b),
        (Err(e), Ok(_)) => Err(e),
        (Ok(_), Err(e)) => Err(e),
        (Err(e), Err(E::NotFound)) => Err(e),
        (Err(e), Err(E::Other(_))) => Err(e),
    }
}

fn tuple_wild() -> Result<u8, E> {
    match (f(), f()) {
        (Ok(a), Ok(b)) => Ok(a + b),
        (Err(e), Ok(_)) => Err(e),
        (Ok(_), Err(e)) => Err(e),
        (Err(e), Err(_)) => Err(e),
    }
}

fn let_else_nested(r: Result<u8, Outer>) -> u8 {
    let Err(Outer::Inner(E::NotFound)) = r else { panic!("not the one") };
    0
}

fn let_else_wild(r: Result<u8, Outer>) -> u8 {
    let Err(Outer::Inner(_)) = r else { panic!("not the one") };
    0
}

async fn ready() {}

async fn async_handled() -> Result<u8, E> {
    ready().await;
    let v = f()?;
    Ok(v)
}

async fn async_dropped() {
    ready().await;
    let _ = f();
}

async fn async_consumed_first() {
    let t = Txn::open();
    t.commit();
    ready().await;
}

async fn async_across_await() {
    let t = Txn::open();
    ready().await;
    t.commit();
}

fn in_async_block() {
    let _later = async {
        let _ = f();
    };
}

fn plain(xs: &[u8], s: String) -> usize {
    let mut n = 0;
    for x in xs {
        n += *x as usize;
    }
    let t = (s, n);
    t.0.len() + t.1
}

pub fn pair() -> Result<(Txn, u16, Txn), E> {
    Ok((Txn::open(), 7, Txn::open()))
}

fn split_question() -> Result<u16, E> {
    let (a, n, b) = pair()?;
    a.commit();
    b.commit();
    Ok(n)
}

fn split_match() -> Result<u16, E> {
    let (a, n, b) = match pair() {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    a.commit();
    b.commit();
    Ok(n)
}

fn split_one_left() -> Result<u16, E> {
    let (a, n, _b) = pair()?;
    a.commit();
    Ok(n)
}

fn keep<T>(t: T) -> u8 {
    let _held = t;
    0
}

fn keep_marked<#[blaze::linear] T>(t: T) -> T {
    t
}

fn unmarked_generic() -> u8 {
    keep(Txn::open())
}

fn marked_generic() {
    let t = keep_marked(Txn::open());
    t.commit();
}

fn main() {}
"#;

type Verdict = (Vec<&'static str>, Option<BorrowRefused>);

fn verdicts(names_wanted: &[&str]) -> Vec<(String, Verdict)> {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = std::env::var("HOME").expect("HOME");
    let tc = Toolchain::open(&mut DirShelf::new(format!("{home}/.blaze/v2/toolchain"))).expect("installed toolchain");
    let root = "/linear/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "linear",
        dir: "/linear/",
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
        std::println!("{name}: codes {codes:?}, refused {:?}", borrows.refused.as_ref().map(|r| std::format!("{r}")));
        out.push((name.to_owned(), (codes, borrows.refused)));
    }
    out
}

fn of<'r>(rows: &'r [(String, Verdict)], n: &str) -> &'r Verdict {
    &rows.iter().find(|r| r.0 == n).expect("checked above").1
}

fn accepted(rows: &[(String, Verdict)], n: &str) {
    let (codes, refused) = of(rows, n);
    assert!(
        !codes.contains(&"linear") && !codes.contains(&"must_handle") && refused.is_none(),
        "ACCEPTED `{n}`: no linearity finding and checked to its end: {codes:?} {refused:?}"
    );
}

fn refused_by(rows: &[(String, Verdict)], n: &str, code: &str) {
    let (codes, refused) = of(rows, n);
    assert!(codes.contains(&code), "REFUSED `{n}`: a `{code}` finding: {codes:?} {refused:?}");
}

#[test]
fn linear_values_are_consumed_or_returned() {
    let rows = verdicts(&[
        "scope_end",
        "consumes",
        "into_struct",
        "into_struct_returned",
        "returned",
        "q_edge",
        "q_consumed_first",
        "overwrite",
        "reassign_after_consume",
        "forget",
        "drop_with_one",
        "drop_with_two",
        "drop_with_none",
        "drop_with_explicit",
    ]);
    for n in ["consumes", "into_struct_returned", "returned", "q_consumed_first", "reassign_after_consume", "drop_with_explicit"] {
        accepted(&rows, n);
    }
    for n in ["scope_end", "into_struct", "q_edge", "overwrite", "forget", "drop_with_one", "drop_with_two", "drop_with_none"] {
        refused_by(&rows, n, "linear");
    }
}

#[test]
fn must_handle_errors_are_matched_or_passed_up() {
    let rows = verdicts(&["let_discard", "ok_discard", "match_variants", "question"]);
    for n in ["match_variants", "question"] {
        accepted(&rows, n);
    }
    for n in ["let_discard", "ok_discard"] {
        refused_by(&rows, n, "must_handle");
    }
}

/// A switch edge proves its whole pattern (linear.rs `Pass::narrow`): each accepted case beside
/// the control where one subpattern became `_` (the error the `_` drops is the finding).
#[test]
fn patterns_narrow_by_their_whole_shape() {
    let rows = verdicts(&[
        "nested_variants",
        "nested_wild",
        "or_variants",
        "or_binding",
        "or_binding_wild",
        "tuple_variants",
        "tuple_wild",
        "let_else_nested",
        "let_else_wild",
    ]);
    for n in ["nested_variants", "or_variants", "or_binding", "tuple_variants", "let_else_nested"] {
        accepted(&rows, n);
    }
    for n in ["nested_wild", "or_binding_wild", "tuple_wild", "let_else_wild"] {
        refused_by(&rows, n, "must_handle");
    }
}

/// An `async fn`'s root block is checked as a flow (linear.rs, rule 5): a must-handle error
/// passed up across an `.await` is fine, one dropped is not; a linear value consumed before the
/// `.await` is fine, one live across it is not (`t.commit();` moved below the `.await` flips
/// it). A nested `async` block is refused by kind.
#[test]
fn async_bodies_are_checked_as_flows() {
    let rows = verdicts(&["async_handled", "async_dropped", "async_consumed_first", "async_across_await", "in_async_block"]);
    for n in ["async_handled", "async_consumed_first"] {
        accepted(&rows, n);
    }
    refused_by(&rows, "async_dropped", "must_handle");
    refused_by(&rows, "async_across_await", "linear");
    refused_by(&rows, "in_async_block", "must_handle");
}

/// A value moved out of a row with no rows under it (`r?`'s `Continue` field, a `match` arm's
/// binding) into a temporary a tuple pattern splits: each part the pattern covers is that
/// part's row to carry, so once every linear part is consumed the temporary holds nothing
/// (linear.rs `Pass::write_from`; blaze-cli peer.rs `run`'s `let (listener, tcp_port,
/// first_conn) = open_listener(..)?` and `let (udp, joined) = match open_udp(..) { .. }`,
/// check-13). `split_question` and `split_match` are accepted; CONTROL `split_one_left`
/// (rule 23: `b.commit();` removed) is refused, the second `Txn` dropped at its scope's end.
#[test]
fn a_split_temporary_holds_only_what_its_rows_do() {
    let rows = verdicts(&["split_question", "split_match", "split_one_left"]);
    for n in ["split_question", "split_match"] {
        accepted(&rows, n);
    }
    refused_by(&rows, "split_one_left", "linear");
}

#[test]
fn a_program_with_no_mark_is_unchanged() {
    let rows = verdicts(&["plain"]);
    let (codes, refused) = of(&rows, "plain");
    assert!(codes.is_empty() && refused.is_none(), "`plain`: no finding, not refused: {codes:?} {refused:?}");
}

#[test]
fn generic_instantiation_needs_marked_params() {
    let rows = verdicts(&["unmarked_generic", "marked_generic"]);
    accepted(&rows, "marked_generic");
    refused_by(&rows, "unmarked_generic", "linear");
}
