//! The borrow check's fact gathering (front2 borrows.rs `gather_facts`, borrow_fields.rs) keeps
//! what it could not read (`BorrowRefused::FactUnread`): a head the store did not make, a
//! `Copy`/`Drop`/`Clone` answer the selection did not give, a type table's node or list not
//! read, a region column not read, a walk past its bound. Before, each was a default the
//! gathering went on with (`ensure_one`'s dropped `bool`, `has_impl(..).ok()`, an impl with no
//! row read as a positive `Copy`), and the body was checked under it.
//!
//! What this proves, and what it does not:
//! - `correct_bodies_read_every_fact`: over a program whose every fact is readable (derived and
//!   written `Copy`, a bounded `Copy` impl, a `Drop` impl, a generic ADT holding a dropping one,
//!   a `Copy` supertrait of a parameter's bound, a trait with an `impl Trait` return, a std
//!   iterator whose fields hold projections: the instantiated drop evaluator), no body is
//!   refused `FactUnread`: the new refusal changes nothing a correct input computes. Its
//!   control is `moved_twice`: the `Copy` answer is read, not guessed, so a non-`Copy` value
//!   moved twice is still `E0382`, and the `Copy` ones are not.
//! - `the_refusal_names_its_class`: the refusal's line starts with the fact's class, what the
//!   "refused by cause" census counts by.
//! - NO PLANTED FAILURE: a store refusal (a head not made) cannot be planted from a test today:
//!   the store has no refusal hook and `FactsPlant` reaches the lowering's facts, not the
//!   store's answers. Each site's refusal is therefore proven only by its type (the sites
//!   return or note a `FactUnread`; nothing drops one), not by a run.
//!
//! Needs the installed toolchain under `$HOME/.blaze/toolchain`.

#![feature(allocator_api)]

use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::{BorrowRefused, FactUnread};
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const SOURCE: &str = r#"
#[derive(Clone, Copy)]
struct Pair {
    a: u8,
    b: u16,
}

struct Owned {
    v: Vec<u8>,
}

struct Wrap<T> {
    t: T,
}

impl<T: Clone> Clone for Wrap<T> {
    fn clone(&self) -> Self {
        Wrap { t: self.t.clone() }
    }
}

impl<T: Copy> Copy for Wrap<T> {}

struct Guard<'a> {
    r: &'a mut u8,
}

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        *self.r += 1;
    }
}

struct Holds<T> {
    inner: Option<T>,
    n: u32,
}

trait Shape: Copy {
    fn area(self) -> u32;
}

trait Make {
    fn make(&self) -> impl Iterator<Item = u8>;
}

struct Bytes(u8);

impl Make for Bytes {
    fn make(&self) -> impl Iterator<Item = u8> {
        core::iter::once(self.0)
    }
}

fn copy_twice() -> u16 {
    let p = Pair { a: 1, b: 2 };
    let x = p;
    let y = p;
    x.a as u16 + y.b
}

fn wrap_copy_twice() -> u8 {
    let w = Wrap { t: 3u8 };
    let x = w;
    let y = w;
    x.t + y.t
}

fn moved_twice() -> usize {
    let o = Owned { v: Vec::new() };
    let x = o;
    let y = o;
    x.v.len() + y.v.len()
}

fn drop_guard() -> u8 {
    let mut n = 0u8;
    {
        let _g = Guard { r: &mut n };
    }
    n
}

fn holds_drop() -> u32 {
    let h = Holds { inner: Some(String::new()), n: 1 };
    let x = h;
    x.inner.map_or(0, |s| s.len() as u32) + x.n
}

fn param_copy<S: Shape>(s: S) -> u32 {
    let a = s;
    a.area() + s.area()
}

fn made_bytes(b: &Bytes) -> u32 {
    b.make().map(u32::from).sum()
}

fn split_words(text: &str) -> usize {
    let mut n = 0;
    for w in text.split_whitespace() {
        n += w.len();
    }
    n
}

fn main() {}
"#;

/// Every body of the fixture reads every fact it needs: none is refused `FactUnread`; the
/// `Copy` answers are read (no `E0382` for the `Copy` values) and not guessed (`E0382` for
/// `moved_twice`). Prints one line per body: its refusal and findings.
#[test]
fn correct_bodies_read_every_fact() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = std::env::var("HOME").expect("HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let files = [("/fu/src/main.rs".to_owned(), SOURCE.to_owned())];
    let edition = edition::PackageEdition::of_manifest("2024").expect("Rust 2024");
    let user = UserCrate { name: "fu", dir: "/fu/", root: "/fu/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the checker frame");
    let mut world = ProjectWorld::new(&names, &frame, &sources, alloc).unwrap_or_else(|e| panic!("front2: {e}"));

    let bodies = world.bodies(alloc);
    let find = |name: &str| {
        bodies
            .iter()
            .find_map(|&(body, _)| {
                let BodyRef::Free(key) = body else { return None };
                (names.item_text(key)?.name == Some(name)).then_some(body)
            })
            .unwrap_or_else(|| panic!("missing fixture body {name}"))
    };
    let mut unread = Vec::new();
    for name in ["copy_twice", "wrap_copy_twice", "moved_twice", "drop_guard", "holds_drop", "param_copy", "made_bytes", "split_words"] {
        let (types, verdict) = world.check_borrows(find(name), alloc);
        println!("{name}: refused={:?} findings={:?}", verdict.refused, verdict.findings.iter().map(|d| d.code).collect::<Vec<_>>());
        assert!(types.is_clean(), "{name} types: {types:?}");
        if let Some(BorrowRefused::FactUnread(why)) = verdict.refused {
            unread.push(format!("{name}: {why:?}"));
            continue;
        }
        let moved = verdict.findings.iter().any(|d| d.code == "E0382");
        match name {
            // CONTROL: the `Copy` answer of a non-`Copy` ADT is read as no.
            "moved_twice" => assert!(verdict.refused.is_some() || moved, "moved_twice: a non-`Copy` value moved twice passed"),
            // The `Copy` answers of derived, bounded and supertrait `Copy` are read as yes.
            "copy_twice" | "wrap_copy_twice" | "param_copy" => assert!(!moved, "{name}: a `Copy` value reported moved: {:?}", verdict.findings),
            _ => {}
        }
    }
    assert!(unread.is_empty(), "correct bodies refused for a fact not read: {unread:?}");
}

/// The refusal's line begins with the fact's class in brackets (the census's key), then the
/// refusal's words.
#[test]
fn the_refusal_names_its_class() {
    let why = FactUnread::Malformed { item: blaze_typeck::ItemKey(7), what: "a planted row" };
    assert_eq!(why.class(), "Malformed");
    let line = BorrowRefused::FactUnread(why).to_string();
    println!("{line}");
    assert!(line.starts_with("[Malformed] a fact the borrow check reads could not be read: "), "{line}");
    assert!(line.contains("a planted row"), "{line}");
}
