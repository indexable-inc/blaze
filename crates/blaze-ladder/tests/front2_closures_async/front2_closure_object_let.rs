//! A closure with no parameter types whose signature a trait object expected through a
//! `let`'s written type, through a type alias or not, behind `&`, `&mut` or `Box::new`
//! (blaze-remote cmd.rs `let connect: Connect<'_, '_, 'a> = &mut |settings| ..`, tests.rs `let
//! task: exec::Task<'_, '_> = &|inputs, alloc| ..`).
//!
//! The rule: rustc_hir_typeck closure.rs `deduce_closure_signature` on `ty::Dynamic` takes the
//! closure's signature from the object's `Fn*` arguments and `FnOnce::Output` projection: in
//! `dyn FnMut(&T<'a>)` only the reference's elided lifetime is bound by the object's `for<..>`
//! (the Reference, "Lifetime elision": in `Fn` sugar each elided input lifetime is a fresh bound
//! one), as is one written in `dyn for<'x> FnMut(&'x T<'a>)`; `'a`, a lifetime of the enclosing
//! fn, is one region for every call. A type alias is its value (the Reference, "Type aliases").
//! So storing `t.x: X<'a>` into a captured `Option<X<'a>>` is fine, and returning it through
//! `-> X<'a>` too; with `dyn FnMut(&T<'_>)` (both lifetimes bound per call), or storing the
//! per-call `&T<'a>` itself, it is E0521, "borrowed data escapes outside of closure".
//!
//! What blaze does: blaze-typeck zir/mod.rs `record_let_fn_ptr_regions` walks the `let`'s written
//! type beside its initializer (a `&` the written type does not spell, under an alias, and
//! `Box::new(..)` as layers, `LetPeel`) and front2 body.rs `written_regions` records the
//! expected object's input and output regions under `(closure, u32::MAX)` (the fn pointer's
//! record, one recorder); blaze-borrow closure.rs `sig_slots` reads them
//! (`let_sig_recorded`, `lay_let_sig_part`): `'a` the owner's region, the per-call ones late.
//!
//! - CLEAN (checked, no finding, not refused): `named` (alias `&'m mut dyn FnMut`),
//!   `named_direct` (`&mut dyn FnMut` written out), `shared` (`&dyn Fn`, a `Cell` capture),
//!   `boxed` (`Box<dyn Fn + '_>` from `Box::new`), `for_bound` (`dyn for<'x> FnMut(&'x T<'a>)`),
//!   `output` (`&dyn Fn(&T<'a>) -> X<'a>` returning `t.x`).
//! - `passed` (the closure is the argument of a fn whose parameter is the alias): never a
//!   finding; read by `object_expectation`'s call-argument search, CLEAN, or refused by the
//!   unread object's name if the alias hides the object there.
//! - CONTROLS, an E0521 finding: `elided` (alias `&'m mut dyn FnMut(&T<'_>)`, the argument's
//!   data stored), `per_call` (`&mut dyn FnMut(&T<'a>)`, the per-call `&T<'a>` itself stored).
//!
//! Which removal flips which assertion:
//! - blaze-typeck zir/mod.rs `record_let_fn_ptr_regions`, the `Expr::Ref` arm's `_ =>
//!   peel.then(LetLayer::Ref)` (the `&mut` above an alias): `named` refused
//!   `Stricter(ClosureObjectSigUnread)`, its "checked" assertion fails.
//! - the `Expr::Call { .. } if self.is_box_new(callee)?` arm: `boxed` refused likewise.
//! - front2 body.rs `written_regions`, the `PNode::Dynamic(preds)` root arm (made `_ => return
//!   false`): every CLEAN case but `passed` refused likewise; `elided`, `per_call` refused, not
//!   a finding.
//! - its `ExProj { name, .. } if name == Name::of("Output")` arm: `output` (and every case,
//!   since the projection is then refused) not recorded, refused.
//! - blaze-borrow closure.rs `lay_let_sig_part`'s `WrittenRegion::Late(var) =>
//!   SigSlot::Late(..)` arm read as the owner's: `elided` and `per_call` check clean, their
//!   assertions fail (the per-call region is what makes the escape).
//! - its `WrittenRegion::Named` arm read as `SigSlot::Late(None)`: `named`, `named_direct`,
//!   `shared`, `boxed`, `for_bound`, `output` get a false E0521 (the bug before), or, with
//!   `object_sig_unread` noting it, a refusal; either fails.
//!
//! Needs the installed toolchain under `$HOME/.blaze/toolchain`. NOT RUN by the writer (a
//! write-only lane).


use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowVerdict;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const MAIN: &str = "use std::cell::Cell;

fn main() {}

#[derive(Clone, Copy)]
pub struct X<'a>(pub &'a u8);

pub struct T<'a> {
    pub x: X<'a>,
}

pub type Named<'m, 'a> = &'m mut dyn FnMut(&T<'a>);

pub type Elided<'m> = &'m mut dyn FnMut(&T<'_>);

pub fn named<'a>(t: &T<'a>) {
    let mut kept: Option<X<'a>> = None;
    let f: Named<'_, 'a> = &mut |t| {
        kept = Some(t.x);
    };
    f(t);
}

pub fn named_direct<'a>(t: &T<'a>) {
    let mut kept: Option<X<'a>> = None;
    let f: &mut dyn FnMut(&T<'a>) = &mut |t| {
        kept = Some(t.x);
    };
    f(t);
}

pub fn shared<'a>(t: &T<'a>) -> Option<X<'a>> {
    let kept: Cell<Option<X<'a>>> = Cell::new(None);
    let f: &dyn Fn(&T<'a>) = &|t| kept.set(Some(t.x));
    f(t);
    kept.get()
}

pub fn boxed<'a>(t: &T<'a>) -> Option<X<'a>> {
    let kept: Cell<Option<X<'a>>> = Cell::new(None);
    let f: Box<dyn Fn(&T<'a>) + '_> = Box::new(|t| kept.set(Some(t.x)));
    f(t);
    drop(f);
    kept.get()
}

pub fn for_bound<'a>(t: &T<'a>) {
    let mut kept: Option<X<'a>> = None;
    let f: &mut dyn for<'x> FnMut(&'x T<'a>) = &mut |t| {
        kept = Some(t.x);
    };
    f(t);
}

pub fn output<'a>(t: &T<'a>) -> X<'a> {
    let f: &dyn Fn(&T<'a>) -> X<'a> = &|t| t.x;
    f(t)
}

fn take<'a>(f: Named<'_, 'a>, t: &T<'a>) {
    f(t);
}

pub fn passed<'a>(t: &T<'a>) {
    let mut kept: Option<X<'a>> = None;
    take(
        &mut |t| {
            kept = Some(t.x);
        },
        t,
    );
}

pub fn elided<'a>(t: &T<'a>) {
    let mut kept: Option<X<'a>> = None;
    let f: Elided<'_> = &mut |t| {
        kept = Some(t.x);
    };
    f(t);
}

pub fn per_call<'a>(t: &T<'a>) {
    let mut kept: Option<&T<'a>> = None;
    let f: &mut dyn FnMut(&T<'a>) = &mut |t| {
        kept = Some(t);
    };
    f(t);
}
";

fn shown(item: &str, v: &BorrowVerdict<'_>) -> String {
    let found: Vec<String> = v.findings.iter().map(|d| format!("{} at {:?}: {}", d.code, item.get(crate::must_ok(usize::try_from(d.start), "source offset")..crate::must_ok(usize::try_from(d.end), "source offset")).unwrap_or("<out of range>"), d.text)).collect();
    format!("{found:?} refused {:?}", v.refused)
}

/// One body's verdict: its name, types clean, borrow-checked (not refused), its findings, an
/// E0521 among them, and the printed line.
struct Row {
    name: &'static str,
    types: bool,
    checked: bool,
    found: usize,
    e0521: bool,
    line: String,
}

#[test]
fn a_let_expected_object_closure_keeps_the_owners_lifetimes() {
    let heap = blaze_own::testing::heap();
    let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let files = [("/olet/src/main.rs".to_string(), MAIN.to_string())];
    let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
    let user = UserCrate { name: "olet", dir: "/olet/", root: "/olet/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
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
    const CLEAN: [&str; 6] = ["named", "named_direct", "shared", "boxed", "for_bound", "output"];
    const ESCAPES: [&str; 2] = ["elided", "per_call"];
    let mut rows: Vec<Row> = Vec::new();
    for name in CLEAN.iter().chain(["passed"].iter()).chain(ESCAPES.iter()).copied() {
        let b = find(name);
        let (types, v) = world.check_borrows(b, heap.alloc());
        let line = shown(text_of(b), &v);
        println!("borrows {name}: types clean {} {line}", types.is_clean());
        rows.push(Row { name, types: types.is_clean(), checked: v.refused.is_none(), found: v.findings.len(), e0521: v.findings.iter().any(|d| d.code == "E0521"), line });
    }
    let of = |n: &str| crate::must_some(rows.iter().find(|r| r.name == n), "checked above");

    for n in CLEAN {
        let r = of(n);
        assert!(r.types, "`{n}`: its types are not clean: {}", r.line);
        assert_eq!(r.found, 0, "ORACLE `{n}`: rustc accepts it; a finding is false: {}", r.line);
        assert!(r.checked, "`{n}`: refused, not borrow-checked (the `let`'s object not read?): {}", r.line);
    }

    let r = of("passed");
    assert!(r.types, "`passed`: its types are not clean: {}", r.line);
    assert_eq!(r.found, 0, "ORACLE `passed`: rustc accepts it; a finding is false: {}", r.line);
    let named_refusal = r.line.contains("Stricter") && r.line.contains("ClosureObjectSigUnread");
    // UNSURE (not run): refused by the unread object's name here would mean the parameter's
    // alias hides the object from `object_expectation`'s call-argument search.
    assert!(r.checked || named_refusal, "`passed` not borrow-checked (refused): {}", r.line);

    for n in ESCAPES {
        let r = of(n);
        assert!(r.types, "CONTROL `{n}`: its types are not clean: {}", r.line);
        assert!(r.checked, "CONTROL `{n}`: refused, not borrow-checked: {}", r.line);
        assert!(r.e0521, "CONTROL `{n}`: rustc refuses it (E0521: borrowed data escapes outside of closure), blaze found no E0521: {}", r.line);
    }
}
