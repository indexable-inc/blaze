//! Native Blaze binaries keep their root `fn main` with capabilities. For plain entries with
//! `Implicit::entry`, `IMPLICIT_MAIN` still invokes `std::main`. Here `std` is a
//! small `#![no_core]` crate whose `main` is an attribute `macro_rules!` that writes one marker
//! fn, so what the root declares says whether the call was made: the marker and no `main` when
//! it was, `main` and no marker when it was not.

use blaze_own::Alloc;
use blaze_surface::{Namespace, PathKind};
use blaze_unit_graph::{Implicit, StdIs};

use super::entry::{Texts, input, resolved};
use super::macro_edition::caller;
use crate::main_call::MainCall;
use crate::names::{Why, Written};
use crate::resolve::CrateInput;

/// The edition's `std` as far as the call needs it: `main` an attribute macro (bstd's shape,
/// `attr()` arm) that replaces the item with `granted_entry`.
const STD: &str = "#![no_core]
pub mod prelude { pub mod blaze_2026_11 {} }
#[macro_export]
macro_rules! main {
    attr() ($(#[$meta:meta])* $vis:vis fn main($($params:tt)*) $body:block) => {
        pub fn granted_entry() {}
    };
}
";

/// The owner's hello world's shape (no attribute written).
const GRANTED: &str = "#![no_core]
fn main(cx: &Cx, out: Out) {}
";

/// The same, with the file writing its own start (as D59's interim module does).
const OWN_START: &str = "#![no_core]
fn main(cx: &Cx, io: Io) {}
mod __blaze_entry {
    #[unsafe(no_mangle)]
    pub extern \"C\" fn bstd_hosted_start() {}
}
";

static TEXTS: Texts = Texts(&[&[("/user/main.rs", GRANTED)], &[("/std/lib.rs", STD)], &[("/own/main.rs", OWN_START)]]);

const DEPS: &[(&str, usize)] = &[("std", 1)];

fn crate_of(name: &'static str, root: &'static str, entry: bool) -> CrateInput<'static> {
    let mut it = input(name, root, DEPS);
    it.implicit = Implicit { entry, ..it.implicit };
    it
}

/// Whether the root of crate `krate` declares the value `name`.
fn declares(crates: &[CrateInput<'static>], krate: usize, name: &'static str) -> Result<(), Why> {
    let names = resolved(crates, &TEXTS);
    let root = names.root(krate);
    let segments: &'static [&'static str] = match name {
        "main" => &["main"],
        _ => &["granted_entry"],
    };
    names.item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments }, Alloc::global()).map(|_| ()).map_err(|e| e.why)
}

/// The owner's form, entry set: `std::main` took the item (the marker is declared, the written
/// `main` is not). Without the call (a planted `entry: false`) the second assertion fails.
#[test]
fn a_legacy_entry_still_supplies_std_main_input() {
    let crates = [crate_of("user", "/user/main.rs", true), input("std", "/std/lib.rs", &[]), input("own", "/own/main.rs", DEPS)];
    assert_eq!(declares(&crates, 0, "granted_entry"), Ok(()), "the implicit `std::main` call wrote the marker");
    assert_eq!(declares(&crates, 0, "main"), Err(Why::NotFound), "the written `main` was the call's input");
    let rust = [crate_of("user", "/user/main.rs", false), input("std", "/std/lib.rs", &[]), input("own", "/own/main.rs", DEPS)];
    assert_eq!(declares(&rust, 0, "main"), Ok(()), "with no entry (a library, a Rust edition) `main` is as written");
    assert_eq!(declares(&rust, 0, "granted_entry"), Err(Why::NotFound));
}

#[test]
fn plain_blaze_main_expands_through_the_pinned_library() {
    use crate::graph::{CrateId, Sysroot};
    use crate::resolve::resolve_crates;
    use crate::task::Serial;

    static FILES: Texts = Texts(&[
        &[("/main.rs", "fn main() {}")],
        &[("/bstd.rs", STD)],
        &[("/core.rs", "#![no_core]")],
    ]);
    let mut binary = caller("/main.rs", StdIs::Bstd(edition::BlazeEdition::Blaze2026_11));
    binary.implicit.entry = true;
    let crates = [binary, input("bstd", "/bstd.rs", &[]), input("core", "/core.rs", &[])];
    let sys = Sysroot { core: Some(CrateId(2)), bstd: Some(CrateId(1)), ..Sysroot::default() };
    let names = resolve_crates(&crates, sys, &FILES, &Serial, super::SyncFrame::leaked())
        .unwrap_or_else(|error| panic!("resolve entry: {error}"));
    assert!(names.notes(0).is_empty(), "{:?}", names.notes(0));
    let path = Written { kind: PathKind::Plain, segments: &["granted_entry"] };
    assert!(names.item_at(names.root(0), Namespace::Values, path, Alloc::global()).is_ok());
}

#[test]
fn only_native_using_entries_keep_the_written_root_main() {
    static USING: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() using (alloc, out, cx) {}")]]);
    static AFTER_WHERE: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() where u8: Copy using (out: Out) {}")]]);
    static AFTER_LIFETIME: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() where u8: 'static using (out: Out) {}")]]);
    static LIFETIME_CONTRACT: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() where u8: 'static requires using() {}")]]);
    static EMPTY: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() using {}")]]);
    static BODY: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() using { module::run(); }")]]);
    static CONTRACT: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() requires using() {}")]]);
    static BARE: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main()\u{200e}using/* gap */ alloc: Alloc<'_> {}")]]);
    static BRACED: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() using // gap\n { out: Out, cx: Cx } {}")]]);
    static PLAIN: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() {}")]]);
    static COMMENT: Texts = Texts(&[&[("/main.rs", "#![no_core]\nfn main() /* using (fake) */ { let using = 1; }")]]);
    static EXPLICIT: Texts = Texts(&[&[("/main.rs", "#![no_core]\n#[bstd::main] fn main() {}")]]);
    for &edition in edition::BlazeEdition::ALL.iter() {
        let binary = || {
            let mut krate = caller("/main.rs", StdIs::Bstd(edition));
            krate.implicit.entry = true;
            krate
        };
        for files in [&USING, &AFTER_WHERE, &AFTER_LIFETIME, &EMPTY, &BODY, &BARE, &BRACED] {
            let names = resolved(&[binary()], files);
            let path = Written { kind: PathKind::Plain, segments: &["main"] };
            assert!(names.item_at(names.root(0), Namespace::Values, path, Alloc::global()).is_ok());
            assert!(names.krate(0).tables.calls.is_empty());
        }
        for files in [&PLAIN, &COMMENT, &CONTRACT, &LIFETIME_CONTRACT] {
            let names = resolved(&[binary()], files);
            let Some(call) = MainCall::of(&names, 0) else { panic!("missing implicit entry call") };
            assert_eq!((call.path, call.implicit), ("::std::main", true));
        }
        let explicit = resolved(&[binary()], &EXPLICIT);
        let Some(call) = MainCall::of(&explicit, 0) else { panic!("missing written entry call") };
        assert_eq!((call.path, call.implicit), ("bstd::main", false));
    }
}

#[test]
fn bare_using_distinguishes_callback_and_entry_return_arrows() {
    use crate::task::SplitTop;

    assert!(SplitTop::using_parameters("() using callback: fn() -> (), out: Out")
        .is_some_and(|names| names.eq(["callback", "out"])));
    assert!(SplitTop::using_parameters("() using callback: fn() -> output!{}, out: Out")
        .is_some_and(|names| names.eq(["callback", "out"])));
    assert!(SplitTop::using_parameters("() using out: Out -> ()")
        .is_some_and(|names| names.eq(["out"])));
}

#[test]
fn capability_clause_starts_after_a_complete_return_type_and_before_contracts() {
    use crate::task::SplitTop;

    for signature in [
        "() -> using",
        "() -> module:: /* gap */ using",
        "() -> & /* gap */ 'a using",
        "() -> () requires using()",
        "() -> Result<(), E> effects {Panic} using (out: Out)",
        "() where T: using()",
        "() where u8: Copy requires using()",
        "() where u8: Copy ensures using()",
        "() where u8: 'static ensures using()",
    ] {
        assert!(SplitTop::using_parameters(signature).is_none(), "{signature}");
    }
    for signature in [
        "() -> () where u8: Copy using (out: Out)",
        "() where u8: Copy, requires<T>: Clone using (out: Out)",
        "() where u8: Copy, ensures /* gap */ : Clone using (out: Out)",
        "() using (out: Out) -> ()",
        "() -> output!() using (out: Out)",
        "() / {panic} using (out: Out)",
        "() / E using (out: Out)",
        "() -> Result<(), E> / {panic} using (out: Out)",
        "() where T: Copy / E using (out: Out)",
        "() ! E using (out: Out)",
        "() -> Result<(), E> ! E using (out: Out)",
        "() where T: Copy ! E using (out: Out)",
        "() ! {Panic} using (out: Out)",
        "() ! {} using (out: Out)",
        "() -> () ! {IO | Panic} using (out: Out)",
    ] {
        assert!(SplitTop::using_parameters(signature).is_some_and(|names| names.eq(["out"])), "{signature}");
    }
    assert!(SplitTop::using_parameters("() using where T: Copy").is_some_and(|mut names| names.next().is_none()));
    assert!(SplitTop::using_parameters("<T: Fn()>(f: T) -> Result<(), E> using (out) ensures using()")
        .is_some_and(|names| names.eq(["out"])));
}

/// A root that exports `bstd_hosted_start` itself writes its own start: no implicit call, even
/// with entry set.
#[test]
fn a_root_that_exports_its_entry_has_no_implicit_call() {
    let crates = [input("user", "/user/main.rs", DEPS), input("std", "/std/lib.rs", &[]), crate_of("own", "/own/main.rs", true)];
    assert_eq!(declares(&crates, 2, "main"), Ok(()), "`main` is as written");
    assert_eq!(declares(&crates, 2, "granted_entry"), Err(Why::NotFound), "no call was made");
}
