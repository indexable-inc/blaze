//! A closure with no parameter types whose signature a trait object expected through a
//! `let`'s written type, through a type alias or not (blaze-remote cmd.rs `let connect:
//! Connect<'_, '_, 'a> = &mut |settings| ..`, tests.rs `let task: exec::Task<'_, '_> = &|inputs,
//! alloc| ..`).
//!
//! The rule: rustc_hir_typeck closure.rs `deduce_closure_signature` on `ty::Dynamic` takes the
//! closure's signature from the object's `FnOnce::Output` projection: in `dyn FnMut(&T<'a>)`
//! only the reference's elided lifetime is bound by the object's `for<..>` (the Reference,
//! "Lifetime elision", in `Fn` sugar each elided input lifetime is a fresh bound one); `'a`,
//! a lifetime of the enclosing fn, is one region for every call. A type alias is its value
//! (the Reference, "Type aliases"). So storing `t.x: X<'a>` into a captured `Option<X<'a>>`
//! is fine (`named`, `named_direct`, `passed`), and with `dyn FnMut(&T<'_>)` (both lifetimes
//! bound per call) it is E0521, "borrowed data escapes outside of closure" (`elided`).
//!
//! What blaze does today: blaze-flow-lower closure.rs `object_expectation` finds the expecting
//! object in a struct field, a call's or method call's argument, or the owner's signature,
//! never in a `let`'s written type, and `sig_slots` then lays every input per call (`'a`
//! included). Before, that made a FALSE E0521 in `named` and `named_direct` (the seven errors'
//! class B). Now the stricter reading is named (`Form::ClosureObjectSigUnread`, as
//! `Lowered::coarse`), so a finding it may have made refuses the body by that name instead.
//!
//! - `named`, `named_direct`: never a finding; refused `Stricter(ClosureObjectSigUnread)`
//!   until the `let`'s object is read, CLEAN after.
//! - `passed` (the closure is the argument of a fn whose parameter is the alias): never a
//!   finding; expected CLEAN (`object_expectation` reads the parameter's column), and if it
//!   is refused by the unread object's name, the alias hides the object there too.
//! - CONTROL `elided`: never clean: E0521, or refused by the same name until the `let`'s
//!   object is read.
//!
//! CONTROL (fails without the fix): with closure.rs `run_closure`'s
//! `self.coarse_step(Form::ClosureObjectSigUnread, closure)` taken out, `named` and
//! `named_direct` print an E0521 finding again and their assertions fail.
//! END STATE (not built here; it needs blaze-lower `record_let_fn_ptr_regions` and front2
//! body.rs `closure_param_regions` to record a `let`'s `dyn Fn*` input and output regions, alias
//! expanded): `named`, `named_direct` CLEAN and `elided` an E0521 finding; then tighten the
//! assertions below to that.
//!
//! Needs the installed toolchain under `$HOME/.blaze/v2/toolchain`. NOT RUN by the writer (a
//! write-only lane).

#![feature(allocator_api)]

use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowVerdict;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const MAIN: &str = "fn main() {}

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
";

fn shown(item: &str, v: &BorrowVerdict<'_>) -> String {
    let found: Vec<String> = v.findings.iter().map(|d| format!("{} at {:?}: {}", d.code, item.get(d.start as usize..d.end as usize).unwrap_or("<out of range>"), d.text)).collect();
    format!("{found:?} refused {:?}", v.refused)
}

#[test]
fn a_let_expected_object_closure_keeps_the_owners_lifetimes() {
    let heap = blaze_own::testing::heap();
    let home = std::env::var("HOME").expect("HOME is set");
    let shelf = format!("{home}/.blaze/v2/toolchain");
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let files = [("/olet/src/main.rs".to_string(), MAIN.to_string())];
    let edition = edition::PackageEdition::of_manifest("2024").expect("Rust 2024");
    let user = UserCrate { name: "olet", dir: "/olet/", root: "/olet/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));

    let sources = [SourceFile { path: "src/main.rs", text: MAIN }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the command's frame");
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
        names.item_text(k).expect("the body's item text").text
    };

    // Print every verdict first, so one run shows them all, whichever assertion fails.
    let mut verdicts = Vec::new();
    for n in ["named", "named_direct", "passed", "elided"] {
        let b = find(n);
        let (types, v) = world.check_borrows(b, heap.alloc());
        let line = shown(text_of(b), &v);
        println!("borrows {n}: types clean {} {line}", types.is_clean());
        verdicts.push((n, types.is_clean(), v.refused.is_none(), v.findings.len(), line));
    }
    let of = |n: &str| verdicts.iter().find(|row| row.0 == n).expect("checked above");
    let named_refusal = |line: &str| line.contains("Stricter") && line.contains("ClosureObjectSigUnread");

    for n in ["named", "named_direct"] {
        let (_, types, checked, found, line) = of(n);
        assert!(*types, "`{n}`: its types are not clean: {line}");
        assert_eq!(*found, 0, "ORACLE `{n}`: rustc accepts it; a finding is false: {line}");
        assert!(*checked || named_refusal(line), "`{n}`: refused, not by the unread object's name: {line}");
    }
    let (_, types, checked, found, line) = of("passed");
    assert!(*types, "`passed`: its types are not clean: {line}");
    assert_eq!(*found, 0, "ORACLE `passed`: rustc accepts it; a finding is false: {line}");
    // UNSURE (not run): refused by the unread object's name here would mean the parameter's
    // alias hides the object from `object_expectation`'s call-argument search too.
    assert!(*checked || named_refusal(line), "`passed` not borrow-checked (refused): {line}");

    let (_, types, checked, found, line) = of("elided");
    assert!(*types, "CONTROL `elided`: its types are not clean: {line}");
    assert!(!(*checked && *found == 0), "CONTROL `elided`: rustc refuses it (E0521), yet it checked clean: {line}");
    assert!(*found > 0 || named_refusal(line), "CONTROL `elided`: refused, not by the unread object's name: {line}");
}
