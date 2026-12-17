//! A struct whose drop observes none of its lifetimes keeps no borrow live to its drop at its
//! scope's end, however many ADTs its fields reach (front2 borrow_fields.rs `drop_facts_of`,
//! read by blaze-borrow's drop positions as `Facts::drop_lifetimes`).
//!
//! The rule: the Reference, "Destructors" (a struct with no `Drop` impl is dropped by dropping
//! each field) and NLL's liveness (RFC 2094, "Liveness" and "Drop-live"): a variable that is
//! only dropped later makes live just the regions its type's drop may use, those dropck's
//! outlives components give (RFC 1327: a `Drop` impl uses every lifetime of its type not
//! `#[may_dangle]`; `&'t T` has no drop; a type that names no `'t` puts no constraint on
//! `'t`; a `dyn Trait + 't` may use `'t` in its destructor). So in `Plain<'t> { l: &'t mut L,
//! s: String }` the loan of `l` is dead after the struct's last use, and moving `l` while the
//! struct is still in scope is fine; with `impl Drop` on the struct, or a `Box<dyn Tr + 't>`
//! field, the drop at the scope's end uses `'t`: E0505.
//!
//! - `plain`, `wide`: CLEAN (refused None, no finding).
//! - `dropping`, `boxed`, `wide_boxed`: E0505.
//!
//! `wide` is blaze-cli's shape (store_http_tests.rs / store/take_http_tests.rs `Served<'t>`,
//! whose `HttpOrigin` holds bstd's `Http`, which reaches more ADTs through its `Io` than
//! `MOST_DROP_ADTS`): the field `w: W0` reaches `W0 .. W299`, past the bound. CONTROL (fails
//! without the fix): with borrow_fields.rs `drop_facts_of`'s `Some(root) if capped` arm
//! answering `drop_lifetimes: None` (the return it replaced), `wide` keeps `'t` live to the
//! drop: E0505 at `l.close()` (on main's flow-lower), or refused `Stricter(DropFactUnread {
//! fact: Lifetimes })` (since 8b63ea78a8). `wide_boxed` is the control that the capped walk
//! still marks a lifetime a reached `dyn` holds.
//!
//! Needs the installed toolchain under `$HOME/.blaze/toolchain`. NOT RUN by the writer (a
//! write-only lane).


use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowVerdict;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const EDITION: &str = "blaze-2026.11";

const HEAD: &str = "extern crate alloc;
use alloc::{boxed::Box, string::String};

fn main() {}

pub struct L(u8);

impl L {
    pub fn close(self) {}
}

pub trait Tr {}

pub struct Nothing;

impl Tr for Nothing {}

pub struct Plain<'t> {
    l: &'t mut L,
    s: String,
}

pub fn plain(mut l: L) {
    let p = Plain { l: &mut l, s: String::new() };
    p.l.0 = 1;
    l.close();
}

pub struct Dropping<'t> {
    l: &'t mut L,
    s: String,
}

impl Drop for Dropping<'_> {
    fn drop(&mut self) {}
}

pub fn dropping(mut l: L) {
    let p = Dropping { l: &mut l, s: String::new() };
    p.l.0 = 1;
    l.close();
}

pub struct Boxed<'t> {
    l: &'t mut L,
    b: Box<dyn Tr + 't>,
}

pub fn boxed(mut l: L) {
    let p = Boxed { l: &mut l, b: Box::new(Nothing) };
    p.l.0 = 1;
    l.close();
}

pub struct Wide<'t> {
    l: &'t mut L,
    w: W0,
}

pub fn wide(mut l: L, w: W0) {
    let p = Wide { l: &mut l, w };
    p.l.0 = 1;
    l.close();
}

pub struct WideBoxed<'t> {
    l: &'t mut L,
    w: W0,
    b: Box<dyn Tr + 't>,
}

pub fn wide_boxed(mut l: L, w: W0) {
    let p = WideBoxed { l: &mut l, w, b: Box::new(Nothing) };
    p.l.0 = 1;
    l.close();
}
";

/// The most ADTs the chain reaches: past borrow_fields.rs `MOST_DROP_ADTS` (256).
const CHAIN: usize = 300;

/// `HEAD`, then `pub struct W<i> { next: W<i + 1>, s: String }` for `i < CHAIN` and a last
/// `pub struct W<CHAIN>(u8);`: test data, the one source the check reads.
fn source() -> String {
    let mut s = String::from(HEAD);
    for i in 0..CHAIN {
        s.push_str(&format!("\npub struct W{i} {{\n    next: W{},\n    s: String,\n}}\n", i + 1));
    }
    s.push_str(&format!("\npub struct W{CHAIN}(u8);\n"));
    s
}

fn shown(item: &str, v: &BorrowVerdict<'_>) -> String {
    let found: Vec<String> = v.findings.iter().map(|d| format!("{} at {:?}", d.code, item.get(crate::must_ok(usize::try_from(d.start), "source offset")..crate::must_ok(usize::try_from(d.end), "source offset")).unwrap_or("<out of range>"))).collect();
    format!("{found:?} refused {:?}", v.refused)
}

#[test]
fn a_struct_whose_drop_observes_no_lifetime_keeps_no_borrow_to_its_drop() {
    let heap = blaze_own::testing::heap();
    let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let main = source();
    let files = [("/dlt/src/main.rs".to_string(), main.clone())];
    let edition = crate::must_ok(edition::PackageEdition::of_manifest(EDITION), "a known edition");
    let user = UserCrate { name: "dlt", dir: "/dlt/", root: "/dlt/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));

    let sources = [SourceFile { path: "src/main.rs", text: &main }];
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

    for clean in ["plain", "wide"] {
        let b = find(clean);
        let (types, v) = world.check_borrows(b, heap.alloc());
        let line = shown(text_of(b), &v);
        println!("borrows {clean}: {line}");
        assert!(types.is_clean(), "{clean}'s types: {types:?}");
        assert!(v.refused.is_none(), "{clean} not checked: {line}");
        assert!(v.findings.is_empty(), "{clean}: {line}");
    }
    for moved in ["dropping", "boxed", "wide_boxed"] {
        let b = find(moved);
        let (types, v) = world.check_borrows(b, heap.alloc());
        let line = shown(text_of(b), &v);
        println!("borrows {moved}: {line}");
        assert!(types.is_clean(), "{moved}'s types: {types:?}");
        assert!(v.refused.is_none(), "{moved} not checked: {line}");
        assert!(v.findings.iter().any(|d| d.code == "E0505"), "{moved}: no E0505: {line}");
    }
}
