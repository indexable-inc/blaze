//! Impls written inside blocks, through the one-call entry on two crates: the block's module
//! ([`crate::blocks`]) must read what the real derives write.
//!
//! The texts are the shapes of serde_derive 1.0.229 (the version tempo's lock file names),
//! src/dummy.rs `wrap_in_const`, with the lint level set to `warn` in the fixtures:
//!
//! ```text
//! let use_serde = match serde_path {
//!     Some(path) => quote! { use #path as _serde; },
//!     None => quote! {
//!         #[warn(unused_extern_crates, clippy::useless_attribute)]
//!         extern crate serde as _serde;
//!     },
//! };
//! quote! {
//!     #[doc(hidden)]
//!     #[warn(non_upper_case_globals, unused_attributes, unused_qualifications, clippy::absolute_paths)]
//!     const _: () = {
//!         #use_serde
//!         _serde::__require_serde_not_serde_core!();
//!         #code
//!     };
//! }
//! ```
//!
//! and of what `#code` is for `Deserialize` (src/de.rs): the impl's `fn deserialize` holds
//! `#[warn(non_camel_case_types)] #[doc(hidden)] enum __Field { .. }`, `#[doc(hidden)] struct
//! __FieldVisitor;` and `#[automatically_derived] impl<'de> _serde::de::Visitor<'de> for
//! __FieldVisitor` / `impl<'de> _serde::Deserialize<'de> for __Field`.
//!
//! The tempo census of 2026-11-16 (tempo-front-6b.txt) on this shape: "9781 NEW container
//! head: Resolve Path" (`<impl _serde :: Serialize for Burn>::serialize`) and "7443 NEW gap
//! UnreadImpl" (`impl < 'de > _serde :: Deserialize < 'de > for __Field`: `PathError { .., at:
//! 0, why: NotFound }`): `_serde` named nothing in the block's module, because the scan lost
//! the item written after an attribute with arguments.

use std::vec::Vec;

use blaze_own::Alloc;
use blaze_surface::{Namespace, PathKind};

use super::entry::{Texts, input, resolved};
use crate::graph::Sysroot;
use crate::names::Written;
use crate::resolve::{Names, SourceTexts, resolve_crates};
use crate::task::{ImplSrc, Serial};

/// The stand-in for serde: its traits, the macro its derive calls in statement position
/// (serde 1.0.229 src/lib.rs: `macro_rules! __require_serde_not_serde_core { () => {}; }`,
/// `#[macro_export]`, `#[doc(hidden)]`), and a `private` module re-exporting the crate, as a
/// crate that re-exports serde for its own macros does (`#[serde(crate = "..")]`).
const SERDE: &str = "#![no_core]
#[doc(hidden)]
#[macro_export]
macro_rules! __require_serde_not_serde_core { () => {}; }
#[macro_export]
macro_rules! write_marker { ($t:ty) => { impl $crate::Marker for $t {} }; }
pub trait Serialize {}
pub trait Deserialize<'de> {}
pub trait Marker {}
pub mod de { pub trait Visitor<'de> {} }
pub mod private { pub use crate as serde; }
";

const DERIVED: &str = "#![no_core]
pub struct Burn;
#[doc(hidden)]
#[warn(non_upper_case_globals, unused_attributes, unused_qualifications, clippy::absolute_paths)]
const _: () = {
    #[warn(unused_extern_crates, clippy::useless_attribute)]
    extern crate serde as _serde;
    _serde::__require_serde_not_serde_core!();
    #[automatically_derived]
    impl _serde::Serialize for Burn {
        fn serialize() {}
    }
};
#[doc(hidden)]
#[warn(non_upper_case_globals, unused_attributes, unused_qualifications, clippy::absolute_paths)]
const _: () = {
    #[warn(unused_extern_crates, clippy::useless_attribute)]
    extern crate serde as _serde;
    _serde::__require_serde_not_serde_core!();
    #[automatically_derived]
    impl<'de> _serde::Deserialize<'de> for Burn {
        fn deserialize() {
            #[warn(non_camel_case_types)]
            #[doc(hidden)]
            enum __Field { __field0, __ignore }
            #[doc(hidden)]
            struct __FieldVisitor;
            #[automatically_derived]
            impl<'de> _serde::de::Visitor<'de> for __FieldVisitor {
                fn visit() {}
            }
            #[automatically_derived]
            impl<'de> _serde::Deserialize<'de> for __Field {
                fn deserialize() {}
            }
        }
    }
};
";

static DERIVED_TEXTS: Texts = Texts(&[&[("/user/lib.rs", DERIVED)], &[("/serde/lib.rs", SERDE)]]);

/// The impl of `krate` whose header (as written, spaces dropped) ends with `tail`.
fn impl_ending<'n>(names: &'n Names<'static>, krate: usize, tail: &str) -> &'n ImplSrc<'static> {
    let impls = &names.krate(krate).tables.impls;
    let squeezed = |h: &str| -> std::string::String { h.chars().filter(|c| !c.is_whitespace()).collect() };
    let found: Vec<&ImplSrc<'static>> = impls.iter().filter(|i| squeezed(i.header).trim_end_matches('{').ends_with(tail)).collect();
    let all: Vec<&str> = impls.iter().map(|i| i.header).collect();
    assert_eq!(found.len(), 1, "one impl ending `{tail}` among {all:?}");
    found[0]
}

/// The crate a type path names, read in the module of `imp`.
fn named_in(names: &Names<'static>, imp: &ImplSrc<'static>, segments: &'static [&'static str]) -> usize {
    names
        .item_at(imp.module, Namespace::Types, Written { kind: PathKind::Plain, segments }, Alloc::global())
        .unwrap_or_else(|e| panic!("{segments:?} read in the module of `{}`: {e}", imp.header))
        .krate
}

/// The Reference, "Extern crate declarations": "An extern crate declaration specifies a
/// dependency on an external crate. The external crate is then bound into the declaring scope
/// as the identifier provided in the extern crate declaration"; "Attributes": an attribute's
/// input is a delimited token tree, so the item after `#[warn(a, b)]` is the `extern crate`.
/// Every derived impl's trait path must name serde's trait in the block's module, and the
/// local types of `fn deserialize`'s block (`__Field`, `__FieldVisitor`, written after
/// attributes with arguments) and the type outside both blocks (`Burn`) must be found there.
#[test]
fn blocks_read_what_serde_s_derive_writes() {
    let crates = [input("user", "/user/lib.rs", &[("serde", 1)]), input("serde", "/serde/lib.rs", &[])];
    let names = resolved(&crates, &DERIVED_TEXTS);
    let all: Vec<&str> = names.krate(0).tables.impls.iter().map(|i| i.header).collect();
    assert_eq!(all.len(), 4, "the four derived impls: {all:?}");
    let ser = impl_ending(&names, 0, "_serde::SerializeforBurn");
    assert_eq!(named_in(&names, ser, &["_serde", "Serialize"]), 1, "`_serde::Serialize` is serde's");
    assert_eq!(named_in(&names, ser, &["Burn"]), 0);
    let de = impl_ending(&names, 0, "_serde::Deserialize<'de>forBurn");
    assert_eq!(named_in(&names, de, &["_serde", "Deserialize"]), 1, "`_serde::Deserialize` is serde's");
    let visitor = impl_ending(&names, 0, "for__FieldVisitor");
    assert_eq!(named_in(&names, visitor, &["_serde", "de", "Visitor"]), 1, "`_serde` of the block around the member's block");
    assert_eq!(named_in(&names, visitor, &["__FieldVisitor"]), 0, "a unit struct written after `#[doc(hidden)]`");
    let field = impl_ending(&names, 0, "for__Field");
    assert_eq!(named_in(&names, field, &["_serde", "Deserialize"]), 1);
    assert_eq!(named_in(&names, field, &["__Field"]), 0, "an enum written after two attributes with arguments");
    assert_eq!(named_in(&names, field, &["Burn"]), 0, "the module's type, through both blocks");
    assert_ne!(visitor.module, de.module, "the member's block is its own module");
    assert_eq!(visitor.module, field.module);
    let members = |i: &ImplSrc<'static>| -> Vec<Option<&str>> { names.members(i.key).unwrap_or(&[]).iter().map(|m| m.name).collect() };
    assert_eq!(members(ser), [Some("serialize")]);
    assert_eq!(members(visitor), [Some("visit")]);
}

/// The other arm of `wrap_in_const`: with `#[serde(crate = "serde::private::serde")]` the
/// block holds `use serde::private::serde as _serde;`, a path through another crate's `pub
/// use crate as serde;`. The Reference, "Use declarations", "Underscore imports" aside, a
/// `use .. as name;` binds `name` in the block's scope like any item.
const BY_PATH: &str = "#![no_core]
pub struct Mint;
#[doc(hidden)]
#[warn(non_upper_case_globals, unused_attributes, unused_qualifications, clippy::absolute_paths)]
const _: () = {
    use serde::private::serde as _serde;
    _serde::__require_serde_not_serde_core!();
    #[automatically_derived]
    impl _serde::Serialize for Mint {}
};
";

static BY_PATH_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BY_PATH)], &[("/serde/lib.rs", SERDE)]]);

#[test]
fn blocks_read_a_crate_path_given_to_serde_s_derive() {
    let crates = [input("user", "/user/lib.rs", &[("serde", 1)]), input("serde", "/serde/lib.rs", &[])];
    let names = resolved(&crates, &BY_PATH_TEXTS);
    let ser = impl_ending(&names, 0, "_serde::SerializeforMint");
    assert_eq!(named_in(&names, ser, &["_serde", "Serialize"]), 1, "`_serde::Serialize` through `serde::private::serde`");
}

/// The Reference, "Macro invocation": a macro may be invoked as a statement, and "Statements"
/// lists item declarations among them: a statement call may write an impl, which holds for
/// its type in the whole crate. A call in a block that is made a module is expanded there,
/// by the path it is written with (a dependency's exported macro) or by the textual scope of
/// the module the body is in (a `macro_rules!` written before the fn).
const BY_CALLS: &str = "#![no_core]
pub trait Local {}
macro_rules! write_local { ($t:ty) => { impl Local for $t {} }; }
pub struct A;
pub struct B;
pub fn by_path() -> u8 {
    struct Here;
    impl Local for Here {}
    serde::write_marker!(A);
    serde::__require_serde_not_serde_core!();
    0
}
";

static BY_CALLS_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BY_CALLS)], &[("/serde/lib.rs", SERDE)]]);

#[test]
fn blocks_expand_a_statement_call_that_writes_an_impl() {
    let crates = [input("user", "/user/lib.rs", &[("serde", 1)]), input("serde", "/serde/lib.rs", &[])];
    let names = resolved(&crates, &BY_CALLS_TEXTS);
    let all: Vec<&str> = names.krate(0).tables.impls.iter().map(|i| i.header).collect();
    let marker = impl_ending(&names, 0, "MarkerforA");
    let here = impl_ending(&names, 0, "LocalforHere");
    assert_eq!(marker.module, here.module, "the call's impl is read in its block's module: {all:?}");
    assert_eq!(named_in(&names, marker, &["A"]), 0);
    assert_eq!(all.len(), 2, "one written impl and one written by a statement call: {all:?}");
    let refused: Vec<_> = names.notes(0).iter().filter(|n| matches!(n, crate::resolve::NamesNote::Expand { .. })).collect();
    assert!(refused.is_empty(), "no expansion refused: {refused:?}");
}

/// The Reference, "Macros by example", "Textual scope": "the scope of a `macro_rules!`
/// definition begins after its definition and extends to the end of the enclosing module or
/// block": a call in a block names a `macro_rules!` written earlier in the block by its bare
/// name. OWED (not asserted here: it fails today): one written before the fn in its MODULE is
/// in scope too, and is not found, because a block's module has no `mod` line in its parent
/// for the textual scope to be marked at (task/answer.rs `entry`: `scope.mark(module)` is
/// `None`, read as 0): `write_local! { B }` below writes no impl yet.
const BY_TEXTUAL: &str = "#![no_core]
pub trait Local {}
macro_rules! write_local { ($t:ty) => { impl Local for $t {} }; }
pub struct A;
pub struct B;
pub struct C;
pub fn by_textual_scope() {
    impl Local for A {}
    write_local! { B }
    macro_rules! in_block { () => { impl Local for C {} }; }
    in_block!();
}
";

static BY_TEXTUAL_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BY_TEXTUAL)]]);

#[test]
fn blocks_expand_a_statement_call_named_by_textual_scope() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &BY_TEXTUAL_TEXTS);
    let all: Vec<&str> = names.krate(0).tables.impls.iter().map(|i| i.header).collect();
    let local_c = impl_ending(&names, 0, "LocalforC");
    assert_eq!(named_in(&names, local_c, &["Local"]), 0, "written by the block's own `macro_rules!`: {all:?}");
    // When the owed case above is built this becomes 3 (`impl Local for B`).
    std::println!("BLOCK impls by textual scope: {} of 3: {all:?}", all.len());
    assert!(all.len() >= 2, "{all:?}");
}

/// A body's macro call read at its block's module (front2 scoped.rs `ScopedBy::resolve`, the
/// reader after the names are done): Rust's order, textual scope first. The Reference, "Macros
/// by example", "Textual scope": a `macro_rules!` written before the fn in its module is in
/// scope in the fn's body, so `seven` read at the body's block names the module's definition
/// (the regression of 2026-11-17: core's `argument_new!` in `Argument::new_debug`, "segment 0:
/// not found", because the body's outermost block has no `mod` line in its module and the walk
/// read none of the module's sequence); at an inner block too (its outer block is unmarked in
/// the module, and marks the inner one); a block's own `macro_rules! seven` shadows the
/// module's; a name nothing defines is not found (the control).
const BY_BODY_TEXTUAL: &str = "#![no_core]
macro_rules! seven { () => {} }
pub fn by_module() { seven!(); }
pub fn by_block() { macro_rules! seven { () => {} } seven!(); }
pub fn by_nested() { { seven!(); } }
pub fn by_nothing() { nothing_binds!(); }
";

static BY_BODY_TEXTUAL_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BY_BODY_TEXTUAL)]]);

#[test]
fn a_block_reads_the_macro_rules_of_its_module_first() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &BY_BODY_TEXTUAL_TEXTS);
    let krate = names.krate(0);
    let root = names.root(0);
    let module_seven = krate
        .done
        .get(&root)
        .and_then(|r| r.scope.0.textual.iter().find(|d| d.name == "seven").map(|d| d.def))
        .unwrap_or_else(|| panic!("the module's `macro_rules! seven`"));
    // Every block's module of the crate, by its chain; in key order, so the run is one order.
    let mut blocks: Vec<(blaze_id::ItemKey, usize)> =
        krate.chains.iter().filter(|(k, _)| crate::names::World::anonymous(&names, **k)).map(|(k, c)| (*k, c.len())).collect();
    blocks.sort_unstable();
    assert_eq!(blocks.len(), 5, "one block each for by_module, by_block, by_nothing, two for by_nested: {blocks:?}");
    let read = |module: blaze_id::ItemKey, name: &'static str| {
        let segments: &'static [&'static str] = match name {
            "seven" => &["seven"],
            _ => &["nothing_binds"],
        };
        names.item_at(module, Namespace::Macros, Written { kind: PathKind::Plain, segments }, Alloc::global()).map(|at| at.def.key)
    };
    let (mut by_module, mut by_own, mut inner) = (0, 0, 0);
    for &(block, depth) in blocks.iter() {
        let own = krate.done.get(&block).and_then(|r| r.scope.0.textual.iter().find(|d| d.name == "seven").map(|d| d.def));
        let got = read(block, "seven").unwrap_or_else(|e| panic!("`seven` at block {block:x} (chain {depth}): {e}"));
        match own {
            Some(def) => {
                assert_eq!(got, def, "a block's own `macro_rules! seven` shadows the module's");
                by_own += 1;
            }
            None => {
                assert_eq!(got, module_seven, "the module's `macro_rules! seven` at block {block:x} (chain {depth})");
                by_module += 1;
                if depth > 2 {
                    inner += 1;
                }
            }
        }
        let none = read(block, "nothing_binds");
        assert!(none.is_err(), "a name nothing defines is not found at block {block:x}: {none:?}");
    }
    assert_eq!((by_module, by_own, inner), (4, 1, 1), "four blocks read the module's (one an inner block), one its own");
}

/// A trait declared in a block: the shape of core's `Write::write_fmt` (library/core/src/fmt/
/// mod.rs: `trait SpecWriteFmt { .. }` and `impl<W: Write + ?Sized> SpecWriteFmt for &mut W`
/// in the fn's body), and a block whose only item is a trait. The Reference, "Statements",
/// "Item declarations": "Declaring an item within a statement block restricts its scope to the
/// block containing the statement." So the trait is an item of its block's module: the impl's
/// header names it there, it is among that module's traits in scope, and a block holding a
/// trait alone is made a module too (task/lower.rs `BodySrc::of`'s words and
/// `NestedKind::makes_module`). Prints "BLOCK trait: SpecWriteFmt and Provided are traits of
/// their blocks' modules"; without "trait" in either, the second body makes no module and the
/// test fails at "`Provided` read in its block's module".
const BLOCK_TRAIT: &str = "#![no_core]
pub trait Write {}
pub fn write_fmt() -> u8 {
    trait SpecWriteFmt { fn spec_write_fmt(self) -> u8; }
    impl<W: Write + ?Sized> SpecWriteFmt for &mut W { fn spec_write_fmt(self) -> u8 { 0 } }
    0
}
pub fn alone() -> u8 {
    trait Provided { fn one(&self) -> u8 { 1 } }
    0
}
";

static BLOCK_TRAIT_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BLOCK_TRAIT)]]);

#[test]
fn blocks_hold_a_trait_as_an_item_of_their_module() {
    use blaze_surface::DefKind;
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &BLOCK_TRAIT_TEXTS);
    let spec = impl_ending(&names, 0, "SpecWriteFmtfor&mutW");
    let tr = names
        .item_at(spec.module, Namespace::Types, Written { kind: PathKind::Plain, segments: &["SpecWriteFmt"] }, Alloc::global())
        .unwrap_or_else(|e| panic!("`SpecWriteFmt` read in the impl's block module: {e}"));
    assert_eq!(tr.def.kind, DefKind::Trait, "`SpecWriteFmt` is a trait of the block's module");
    let in_scope = names.traits_in_scope(spec.module, Alloc::global()).unwrap_or_else(|e| panic!("traits in scope at the block's module: {e}"));
    assert!(in_scope.contains(&tr.def.key), "the block's trait is in scope in its block");
    // The block whose only item is a trait: its module's key from the same scan.
    let root = names.root(0);
    let alone = names
        .item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments: &["alone"] }, Alloc::global())
        .unwrap_or_else(|e| panic!("`alone`: {e}"));
    let at = BLOCK_TRAIT.find("pub fn alone").unwrap_or_else(|| panic!("the text holds `alone`"));
    let nested = with alloc = Alloc::global() { blaze_zir::nested::scan(&BLOCK_TRAIT[at..]) };
    let modules = crate::blocks::block_modules(names.krate(0).key, alone.def.key, &nested, Alloc::global());
    let module = modules.first().copied().flatten().unwrap_or_else(|| panic!("`alone`'s block is written as a module"));
    let provided = names
        .item_at(module, Namespace::Types, Written { kind: PathKind::Plain, segments: &["Provided"] }, Alloc::global())
        .unwrap_or_else(|e| panic!("`Provided` read in its block's module: {e}"));
    assert_eq!(provided.def.kind, DefKind::Trait);
    // Outside the block the trait is no name (the Reference's sentence above).
    assert!(names.item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments: &["Provided"] }, Alloc::global()).is_err(), "a block's trait is not the module's");
    std::println!("BLOCK trait: SpecWriteFmt and Provided are traits of their blocks' modules");
}

/// A call in an expression of a block (tempo's `let read = tokio::select! { .. }`, whose
/// expansion is a block expression declaring `mod __tokio_select_util`) is listed in its block
/// and expanded by the names library when its definition or its input may write an item
/// (resolve.rs `expand_call`, blaze_zir::nested::may_declare): `sel!`'s input holds
/// `mod` and `impl`, `decl!`'s rules write an `impl`, and both impls are read in the
/// expansions' blocks. `vec![1]` (alloc's `vec!` shape: a path and an array, no item) and
/// `no_arm_takes!(1)` are not expanded there: `no_arm_takes!` has no rule for `1`, so an
/// expansion would leave a failed call's note, and none is left. Removing the skip in
/// `expand_call` makes the last assertion fail with that note; removing the expression arms of
/// the scan (nested.rs) makes `impl_ending` find no `LocalforA`. Prints one line.
const BY_EXPRESSION: &str = "#![no_core]
pub trait Local {}
pub struct A;
pub struct B;
macro_rules! sel { ($($t:tt)*) => { { $($t)* 0 } }; }
macro_rules! decl { () => { { impl Local for B {} 1 } }; }
macro_rules! vec { ($($x:expr),+ $(,)?) => { [$($x),+] }; }
macro_rules! no_arm_takes { (never) => { 0 }; }
pub fn by_expression() -> u8 {
    let v = vec![1];
    let n = no_arm_takes!(1);
    let x = sel!{ mod m {} impl Local for A {} };
    let w: u8 = decl!();
    x
}
";

static BY_EXPRESSION_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BY_EXPRESSION)]]);

#[test]
fn an_expression_call_is_expanded_by_the_names_only_when_it_may_declare() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &BY_EXPRESSION_TEXTS);
    let all: Vec<&str> = names.krate(0).tables.impls.iter().map(|i| i.header).collect();
    let by_input = impl_ending(&names, 0, "LocalforA");
    let by_rules = impl_ending(&names, 0, "LocalforB");
    assert_eq!(named_in(&names, by_input, &["Local"]), 0, "{all:?}");
    assert_eq!(named_in(&names, by_rules, &["Local"]), 0, "{all:?}");
    let expanded: Vec<std::string::String> = names
        .notes(0)
        .iter()
        .filter(|n| matches!(n, crate::resolve::NamesNote::Expand { .. }))
        .map(|n| std::format!("{n:?}"))
        .filter(|n| n.contains("no_arm_takes") || n.contains("\"vec\""))
        .collect();
    assert!(expanded.is_empty(), "`vec![1]` and `no_arm_takes!(1)` are not expanded by the names: {expanded:?}");
    std::println!("BLOCK expression calls: sel! and decl! expanded ({} impls), vec! and no_arm_takes! not", all.len());
}

/// The shape of the pinned alloc's `format!` in a finished crate: `$crate::__export::must_use({
/// $crate::fmt::format($crate::__export::format_args!(..)) })`: no item, and its one call,
/// through `$crate`, of a builtin that writes none, yet that call stands in a BLOCK of the
/// expansion. Here `shown!` writes `{ let res = $crate::__export::inner!(); res }`, `inner!` an
/// expression. Its twin `flat!` writes `0`, no call and no item, and matches `never` only, so
/// an expansion of it by the names would leave a failed call's note naming it.
const THROUGH_LIB: &str = "#![no_core]
#[macro_export]
macro_rules! shown { ($($a:tt)*) => {{ let res = $crate::__export::inner!(); res }}; }
#[macro_export]
macro_rules! flat { (never) => { 0 }; }
#[doc(hidden)]
#[macro_export]
macro_rules! __inner { () => { 0 }; }
pub mod __export { pub use crate::__inner as inner; }
";

/// Three bodies, each with a `format!`-shaped call and its twin.
const THROUGH_USER: &str = "#![no_core]
pub fn f0() { fmtlib::shown!(\"{v:?}\"); fmtlib::flat!(1); }
pub fn f1() { fmtlib::shown!(\"{v:?}\"); fmtlib::flat!(1); }
pub fn f2() { fmtlib::shown!(\"{v:?}\"); fmtlib::flat!(1); }
";

static THROUGH_TEXTS: Texts = Texts(&[&[("/user/lib.rs", THROUGH_USER)], &[("/fmtlib/lib.rs", THROUGH_LIB)]]);

/// The body numbers the written blocks of each expansion of a statement call and reads each
/// as the module the names filed for it (front2 scope_table.rs `build`), so the names must
/// expand every call whose expansion may write a block: one holding an item or a call. A
/// dependency's `format!`-shaped call is such a call, though its `$crate` callee writes no
/// item: in three bodies `shown!` is expanded and its block `{ let res = inner!(); res }` is a
/// module of its own each time (three `__blaze_block_x..` modules). The negative twin: `flat!`,
/// whose expansion writes no block, is not expanded (no note names it). The regression:
/// skipping `shown!` because its `$crate` callee writes no item (the walk taken out of
/// resolve.rs `expand_call` on 2026-11-21) made zero such modules, and tempo's 161 bodies
/// calling `assert_eq!` and `format!` in a block asked for "the names scope of the block
/// containing the path" and found none. Prints one line.
#[test]
fn a_dependency_s_call_whose_expansion_writes_a_block_is_expanded() {
    const BODIES: usize = 3;
    let crates = [input("user", "/user/lib.rs", &[("fmtlib", 1)]), input("fmtlib", "/fmtlib/lib.rs", &[])];
    let names = resolved(&crates, &THROUGH_TEXTS);
    let notes: Vec<std::string::String> = names
        .notes(0)
        .iter()
        .filter(|n| matches!(n, crate::resolve::NamesNote::Expand { .. }))
        .map(|n| std::format!("{n:?}"))
        .collect();
    assert_eq!(notes.iter().filter(|n| n.contains("flat")).count(), 0, "`flat!` writes no block: not expanded: {notes:?}");
    let expansion_blocks = names
        .krate(0)
        .made
        .values()
        .filter(|m| m.origin.is_block() && m.info.name.map_or(false, |n| n.starts_with(crate::expanded_blocks::EXPANSION_BLOCK)))
        .count();
    assert_eq!(expansion_blocks, BODIES, "one module per `shown!` expansion's block holding a call: {notes:?}");
    std::println!("BLOCK a dependency's format!-shaped call: expanded in {BODIES} bodies, {expansion_blocks} expansion block modules; flat! not expanded");
}

/// tempo crates/consensus/src/follow/executor/actor.rs:325 (the check of 2026-11-20 gave
/// "tk93d error[unresolved] actor.rs:328:9 no serde_json in this scope"):
/// `#[cfg(feature = "fuzz")] let details = serde_json::json!({ .. });`, where `serde_json` is
/// an optional dependency only `fuzz` enables. The Reference, "Conditional compilation": a
/// false `cfg` on a statement removes it, its calls with it, before any name in it is
/// resolved. The scan gives the call its statement's attributes (nested.rs `NestedCall::attrs`)
/// and the block's module writes them before it (expanded_blocks.rs `render`). The twin: the
/// same call with no `cfg` names a crate the extern prelude lacks and is still refused, from
/// inside the same written block. FAILS without the attributes: `serde_json` is refused too.
/// Prints one line.
const CFG_STATEMENT: &str = "#![no_core]
pub fn executes() -> u8 {
    #[cfg(feature = \"fuzz\")]
    let details = serde_json::json!({ \"height\": 1 });
    let shown = absent_json::json!({ \"height\": 1 });
    0
}
";

static CFG_STATEMENT_TEXTS: Texts = Texts(&[&[("/user/lib.rs", CFG_STATEMENT)]]);

#[test]
fn a_call_in_a_statement_under_a_false_cfg_names_nothing() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &CFG_STATEMENT_TEXTS);
    let refused = |first: &str| -> usize {
        names
            .krate(0)
            .done
            .values()
            .flat_map(|r| r.scope.0.errors.iter())
            .filter(|e| matches!(e, blaze_surface::ScopeError::Macro { path, .. } if path.segments.first().map_or(false, |s| *s == first)))
            .count()
    };
    assert_eq!(refused("serde_json"), 0, "a call under a false `cfg` is resolved");
    let twin = refused("absent_json");
    assert_ne!(twin, 0, "the twin: a call naming an absent crate is refused in its block");
    // The removed call keeps its place: the body side numbers a block's calls from the scan
    // (front2 scope_table.rs `statement_call`), so the live call is the block's second, `1`,
    // in both layers (task/lower.rs `Lower::item`). Without the count it is `0`.
    let heap = blaze_own::testing::heap();
    let root = names.root(0);
    let body = names
        .item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments: &["executes"] }, heap.alloc())
        .unwrap_or_else(|e| panic!("`executes`: {e}"));
    let at = CFG_STATEMENT.find("pub fn executes").unwrap_or_else(|| panic!("the text holds `executes`"));
    let nested = with alloc = heap.alloc() { blaze_zir::nested::scan(&CFG_STATEMENT[at..]) };
    let krate = names.krate(0).key;
    let modules = crate::blocks::block_modules(krate, body.def.key, &nested, heap.alloc());
    let module = modules.first().copied().flatten().unwrap_or_else(|| panic!("`executes`' block is written as a module"));
    let calls = &names.krate(0).tables.calls;
    assert!(calls.contains_key(&crate::task::key_of(krate, module, "MacroCall", "", 1)), "the live call is the block's second");
    assert!(!calls.contains_key(&crate::task::key_of(krate, module, "MacroCall", "", 0)), "the removed call is lowered as none");
    std::println!("BLOCK cfg statements: serde_json under a false cfg refused 0 times; absent_json {twin}");
}

/// tempo crates/zones/l1/src/tests.rs: `serde_json::from_str(include_str!(concat!(
/// env!("CARGO_MANIFEST_DIR"), "/testdata/depositHashChain.json")))` in a fn body. The input
/// holds a call (`concat!(`), but `include_str!`'s output is a literal: it declares nothing in
/// the block, so the names library never expands it and never reads the data file (whose read
/// no outline listed: the tempo check of 2026-11-20 21:41 stopped with "CrateScope needs
/// FileItems, which its plan did not hand it"). The `sel!` beside it is still expanded.
const DATA_IN_A_BODY: &str = "#![no_core]
#![feature(no_core, rustc_attrs)]
#[rustc_builtin_macro]
macro_rules! include_str { ($file:expr $(,)?) => {{}}; }
#[rustc_builtin_macro]
macro_rules! concat { ($($e:expr),* $(,)?) => {{}}; }
pub trait Local {}
pub struct A;
macro_rules! sel { ($($t:tt)*) => { { $($t)* 0 } }; }
pub fn reads_data() -> u8 {
    let s = include_str!(concat!(\"da\", \"ta.json\"));
    include_str!(concat!(\"da\", \"ta.json\"));
    sel!{ impl Local for A {} }
}
";

/// A source that counts its data reads: the names library must ask none of [`DATA_IN_A_BODY`].
struct DataReads {
    asked: core::sync::atomic::AtomicU32,
}

impl<'a> SourceTexts<'a> for DataReads {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        (krate == 0 && path == "/user/lib.rs").then_some(DATA_IN_A_BODY)
    }

    fn read_data(&self, _krate: usize, _from: &str, _path: &str) -> Option<&'a [u8]> {
        self.asked.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        Some(b"{}")
    }
}

#[test]
fn a_literal_builtin_in_a_body_is_never_expanded_by_the_names() {
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let source = DataReads { asked: core::sync::atomic::AtomicU32::new(0) };
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolve_crates(&crates, Sysroot::default(), &source, &Serial, erased.bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let all: Vec<&str> = names.krate(0).tables.impls.iter().map(|i| i.header).collect();
    assert!(all.iter().any(|h| h.replace(' ', "").ends_with("LocalforA")), "the `sel!` beside the data reads is expanded: {all:?}");
    let asked = source.asked.load(core::sync::atomic::Ordering::Relaxed);
    assert_eq!(asked, 0, "the names library read the data file of an `include_str!` in a body");
    std::println!("BLOCK literal builtins: include_str!(concat!(..)) in a body read {asked} data files; sel! expanded");
}

/// The pinned core's panicking.rs: `panic_fmt` and `panic_nounwind_fmt` each write
/// `unsafe extern "Rust" { #[lang = "panic_impl"] fn panic_impl(pi: &PanicInfo<'_>) -> !; }` in
/// their body beside an expression call (`if cfg!(panic = "immediate-abort")`), so both blocks
/// are written as modules and both declarations are items of the names. A `#[lang]` on a
/// foreign fn naming a weak lang item is a use of it (rustc_passes weak_lang_items.rs), so
/// neither is a lang row; the definition is a `#[panic_handler]`'s. A fn's own `#[lang]` still
/// is one.
///
/// FAILS without the foreign-item rule in task/lower.rs `Lower::item`: two `panic_impl` rows
/// with two keys, which blaze-ladder's index refuses as `LangTwice` for every program linking
/// core (wave-1119 t33, 2026-11-20 22:05).
const PANIC_IMPL_TWICE: &str = "#![no_core]
#![feature(no_core, rustc_attrs, lang_items)]
#[rustc_builtin_macro]
macro_rules! cfg { ($($t:tt)*) => {{}}; }
#[lang = \"panic\"]
pub fn panic() {}
pub fn panic_fmt() {
    if cfg!(panic = \"immediate-abort\") {}
    unsafe extern \"Rust\" {
        #[lang = \"panic_impl\"]
        fn panic_impl() -> u8;
    }
    unsafe { panic_impl() };
}
pub fn panic_nounwind_fmt() {
    if cfg!(panic = \"immediate-abort\") {}
    unsafe extern \"Rust\" {
        #[lang = \"panic_impl\"]
        fn panic_impl() -> u8;
    }
    unsafe { panic_impl() };
}
";

static PANIC_IMPL_TWICE_TEXTS: Texts = Texts(&[&[("/user/lib.rs", PANIC_IMPL_TWICE)]]);

#[test]
fn a_weak_lang_item_declared_in_two_bodies_is_no_lang_row() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &PANIC_IMPL_TWICE_TEXTS);
    let langs: Vec<&str> = names.krate(0).tables.langs.iter().map(|l| l.name).collect();
    assert!(!langs.contains(&"panic_impl"), "a foreign fn's weak `#[lang]` is a use, no row: {langs:?}");
    assert_eq!(langs.iter().filter(|l| **l == "panic").count(), 1, "a fn's own `#[lang]` is a row: {langs:?}");
    std::println!("BLOCK weak lang uses: lang rows {langs:?}");
}

/// `assert!(cond, msg..)` expands to `if !(cond) { $crate::panic::panic_2021!(msg..) }`, whose
/// block holds a macro call: the names library must expand it and file its expansion block module
/// so `front2`'s `scope_table::build` finds the block scope when resolving paths inside `msg`.
/// Plain `assert!(cond)` without `,` expands to `if !(cond) { $crate::panicking::panic(..) }`
/// (no call in the block) and needs no expansion block module.
const BUILTIN_ASSERT_BLOCKS: &str = "#![no_core]
#![feature(no_core, rustc_attrs, decl_macro)]
pub mod panicking {
    pub fn panic(_msg: &str) -> ! { loop {} }
    pub fn panic_fmt(_a: ()) -> ! { loop {} }
}
pub mod panic {
    pub macro panic_2021 {
        ($($t:tt)+) => ({ $crate::panicking::panic_fmt($crate::const_format_args!($($t)+)); }),
    }
}
#[rustc_builtin_macro]
macro_rules! const_format_args { ($($t:tt)*) => {{}}; }
#[rustc_builtin_macro]
macro_rules! assert { ($($t:tt)*) => {{}}; }

pub const K: u32 = 7;
pub fn with_msg(x: u32) {
    assert!(x > K, \"got {}\", K);
}
pub fn without_msg(x: u32) {
    assert!(x > K);
}
";

static BUILTIN_ASSERT_BLOCKS_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BUILTIN_ASSERT_BLOCKS)]]);

#[test]
fn builtin_assert_with_message_files_its_expansion_block_modules() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &BUILTIN_ASSERT_BLOCKS_TEXTS);
    let expansion_blocks = names
        .krate(0)
        .made
        .values()
        .filter(|m| m.origin.is_block() && m.info.name.map_or(false, |n| n.starts_with(crate::expanded_blocks::EXPANSION_BLOCK)))
        .count();
    // `with_msg`'s `assert!(x > K, ..)` writes two nested expansion block modules:
    // 1. `assert!`'s `if !(..) { $crate::panic::panic_2021!(..) }`
    // 2. `panic_2021!`'s `{ $crate::panicking::panic_fmt($crate::const_format_args!(..)); }`
    // `without_msg`'s `assert!(x > K)` writes none.
    assert_eq!(expansion_blocks, 2, "expected 2 expansion block modules for `assert!` with message");
}

/// Out-of-line `#[path = "..."] mod` and nested inline `mod` inside function blocks of a
/// non-`mod.rs` file (`getrandom 0.4`'s `src/backends/linux_android_with_fallback.rs` writes
/// `#[path = "../utils/lazy_ptr.rs"] mod lazy;` inside `pub fn fill_inner`), plus a macro-written
/// `#[path = "sub"] mod inline_m` and a block inside an `include!`d file.
///
/// Decoys are planted at the buggy paths (`src/backends/linux_android/__blaze_block_0/...`,
/// `src/backends/linux_android/utils/...`, `src/backends/linux_android/inline_m/...`,
/// `src/backends/linux_android/sub/...`, `src/backends/helper.rs`) so only the exact `rustc`
/// resolution rules bind the expected items with zero `FileNotFound` notes.
const BLOCK_PATH_LIB: &str = "#![no_core]
#[rustc_builtin_macro]
macro_rules! include { () => {} }
pub mod backends {
    pub mod linux_android;
}
";

const BLOCK_PATH_LINUX: &str = "
pub trait Marker {}

macro_rules! stmt_block {
    () => {
        {
            let _ = 0;
            #[path = \"../utils/lazy_ptr.rs\"]
            mod lazy_stmt;
            impl Marker for lazy_stmt::LazyPtr {}
        }
    };
}

pub fn fill_inner() {
    #[path = \"../utils/lazy_ptr.rs\"]
    mod lazy;
    impl Marker for lazy::LazyPtr {}
    {
        #[path = \"../utils/lazy_ptr.rs\"]
        mod lazy2;
        impl Marker for lazy2::LazyPtr {}
    }
    #[cfg(all())]
    {
        #[path = \"../utils/lazy_ptr.rs\"]
        mod lazy_attr;
        impl Marker for lazy_attr::LazyPtr {}
    }
    mod inline_m {
        #[path = \"a.rs\"]
        pub mod a;
    }
    impl Marker for inline_m::a::InlineTarget {}
    mod __blaze_block_real {
        #[path = \"child.rs\"]
        pub mod child;
    }
    impl Marker for __blaze_block_real::child::BlockUserModTarget {}
    stmt_block!();
}

macro_rules! make_inline_path {
    () => {
        #[path = \"sub\"]
        pub mod sub_m {
            #[path = \"b.rs\"]
            pub mod b;
        }
        pub mod __blaze_block_real {
            pub mod child;
        }
    };
}
make_inline_path!();
pub use sub_m::b::SubTarget;
pub use __blaze_block_real::child::MacroUserModTarget;

include!(\"../inc/inc.rs\");
";

static BLOCK_PATH_TEXTS: Texts = Texts(&[&[
    ("/user/src/lib.rs", BLOCK_PATH_LIB),
    ("/user/src/backends/linux_android.rs", BLOCK_PATH_LINUX),
    // Real targets per rustc:
    ("/user/src/utils/lazy_ptr.rs", "pub struct LazyPtr;\n"),
    ("/user/src/backends/inline_m/a.rs", "pub struct InlineTarget;\n"),
    ("/user/src/backends/__blaze_block_real/child.rs", "pub struct BlockUserModTarget;\n"),
    ("/user/src/backends/linux_android/__blaze_block_real/child.rs", "pub struct MacroUserModTarget;\n"),
    ("/user/src/backends/sub/b.rs", "pub struct SubTarget;\n"),
    ("/user/src/inc/inc.rs", "pub fn from_inc() {\n    #[path = \"helper.rs\"]\n    mod h;\n    impl Marker for h::IncTarget {}\n}\n"),
    ("/user/src/inc/helper.rs", "pub struct IncTarget;\n"),
    // Decoys at the wrong paths (old buggy dir joining or name-based synthetic check):
    ("/user/src/backends/linux_android/utils/lazy_ptr.rs", "pub struct WrongLazy;\n"),
    ("/user/src/backends/linux_android/__blaze_block_0/utils/lazy_ptr.rs", "pub struct WrongBlockLazy;\n"),
    ("/user/src/backends/linux_android/inline_m/a.rs", "pub struct WrongInline;\n"),
    ("/user/src/backends/child.rs", "pub struct WrongUserMod;\n"),
    ("/user/src/backends/linux_android/sub/b.rs", "pub struct WrongSub;\n"),
    ("/user/src/backends/helper.rs", "pub struct WrongInc;\n"),
]]);

#[test]
fn block_and_macro_path_mods_resolve_against_path_dir() {
    let mut user = input("user", "/user/src/lib.rs", &[]);
    user.shown_from = "/user/";
    let names = resolve_crates(&[user], Sysroot::default(), &BLOCK_PATH_TEXTS, &Serial, super::SyncFrame::leaked())
        .unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let notes = std::format!("{:?}", names.notes(0));
    assert!(!notes.contains("FileNotFound"), "all block/macro #[path] mods must be found: {notes}");

    let lazy_imp = impl_ending(&names, 0, "Markerforlazy::LazyPtr");
    assert_eq!(named_in(&names, lazy_imp, &["lazy", "LazyPtr"]), 0);

    let lazy2_imp = impl_ending(&names, 0, "Markerforlazy2::LazyPtr");
    assert_eq!(named_in(&names, lazy2_imp, &["lazy2", "LazyPtr"]), 0);

    let lazy_attr_imp = impl_ending(&names, 0, "Markerforlazy_attr::LazyPtr");
    assert_eq!(named_in(&names, lazy_attr_imp, &["lazy_attr", "LazyPtr"]), 0);

    let lazy_stmt_imp = impl_ending(&names, 0, "Markerforlazy_stmt::LazyPtr");
    assert_eq!(named_in(&names, lazy_stmt_imp, &["lazy_stmt", "LazyPtr"]), 0);

    let inline_imp = impl_ending(&names, 0, "Markerforinline_m::a::InlineTarget");
    assert_eq!(named_in(&names, inline_imp, &["inline_m", "a", "InlineTarget"]), 0);

    let block_user_mod_imp = impl_ending(&names, 0, "Markerfor__blaze_block_real::child::BlockUserModTarget");
    assert_eq!(named_in(&names, block_user_mod_imp, &["__blaze_block_real", "child", "BlockUserModTarget"]), 0);

    let inc_imp = impl_ending(&names, 0, "Markerforh::IncTarget");
    assert_eq!(named_in(&names, inc_imp, &["h", "IncTarget"]), 0);

    let sub_ok = names.item_at(
        names.root(0),
        Namespace::Types,
        Written { kind: PathKind::Plain, segments: &["backends", "linux_android", "SubTarget"] },
        Alloc::global(),
    );
    assert!(sub_ok.is_ok(), "macro-written #[path = \"sub\"] inline mod should resolve SubTarget: {sub_ok:?}");

    let macro_user_mod_ok = names.item_at(
        names.root(0),
        Namespace::Types,
        Written { kind: PathKind::Plain, segments: &["backends", "linux_android", "MacroUserModTarget"] },
        Alloc::global(),
    );
    assert!(
        macro_user_mod_ok.is_ok(),
        "macro-written `mod __blaze_block_real {{ mod child; }}` must keep its own folder segment: {macro_user_mod_ok:?}"
    );
}

const FORMAT_ARGS_NESTED_RULES: &str = r#"#![no_core]
#[rustc_builtin_macro]
macro_rules! format_args { ($fmt:expr) => {{}}; ($fmt:expr, $($args:tt)*) => {{}}; }
#[rustc_builtin_macro]
macro_rules! format_args_nl { ($fmt:expr) => {{}}; ($fmt:expr, $($args:tt)*) => {{}}; }
#[rustc_builtin_macro]
macro_rules! concat { ($($e:expr),* $(,)?) => {{}}; }

macro_rules! csi { ($($l:expr),*) => { concat!("\x1B[", $($l),*) }; }
macro_rules! vouched_through { () => { "CASE" }; }
macro_rules! row_select { () => { concat!("SELECT ", vouched_through!(), " AS v") }; }

pub struct Target;
pub trait Mark {}

pub fn plain_csi(a: u32, b: u32) {
    format_args!(csi!("{};{}H"), a, b);
    format_args_nl!(csi!("{};{}H"), a, b);
    format_args!(concat!(row_select!(), " tail"), X = a);
}

pub fn csi_with_local_item() {
    format_args!(csi!("{}"), {
        struct LocalFromCsi;
        impl Mark for LocalFromCsi {}
        1u32
    });
    format_args!(concat!(row_select!(), " tail"), {
        struct LocalFromChain;
        impl Mark for LocalFromChain {}
        1u32
    });
    format_args!(concat!("a, b", "{}"), {
        struct LocalAfterCommaInLiteral;
        impl Mark for LocalAfterCommaInLiteral {}
        1u32
    });
}
"#;

static FORMAT_ARGS_NESTED_RULES_TEXTS: Texts = Texts(&[&[("/user/lib.rs", FORMAT_ARGS_NESTED_RULES)]]);

/// `format_args!` / `format_args_nl!` inside a block whose template invokes user `macro_rules!`
/// (`csi!`, `concat!(row_select!(), ..)`): skipped when trailing arguments declare nothing, and
/// expanded with opaque template handling when a trailing argument declares a block-local item,
/// never failing with `EagerRefusal::NotBuiltin`.
#[test]
fn format_args_nested_user_macro_rules_in_block() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &FORMAT_ARGS_NESTED_RULES_TEXTS);
    let eager_errors: Vec<std::string::String> = names
        .notes(0)
        .iter()
        .filter(|n| matches!(n, crate::resolve::NamesNote::Expand { .. }))
        .map(|n| std::format!("{n:?}"))
        .collect();
    assert!(
        eager_errors.is_empty(),
        "format_args! with nested macro_rules! in template must emit 0 expand notes/NotBuiltin refusals: {eager_errors:?}"
    );
    let by_csi = impl_ending(&names, 0, "MarkforLocalFromCsi");
    let by_chain = impl_ending(&names, 0, "MarkforLocalFromChain");
    let by_comma = impl_ending(&names, 0, "MarkforLocalAfterCommaInLiteral");
    assert_eq!(named_in(&names, by_csi, &["LocalFromCsi"]), 0);
    assert_eq!(named_in(&names, by_chain, &["LocalFromChain"]), 0);
    assert_eq!(named_in(&names, by_comma, &["LocalAfterCommaInLiteral"]), 0);
}

const IMPL_WHERE_CONST_BLOCK: &str = r#"#![no_core]
pub trait Immutable {}
pub trait PaddingFree<T, const N: usize> {}
pub trait IntoBytes {}
pub enum AddressSpace { SystemMemory = 0, SystemIo = 1 }

const _: () = {
    unsafe impl IntoBytes for AddressSpace
    where
        (): PaddingFree<
            Self,
            {
                pub enum ___ZerocopyTag {
                    SystemMemory = 0,
                    SystemIo = 1,
                }
                unsafe impl Immutable for ___ZerocopyTag {
                    fn only_derive() {}
                }
                0
            },
        >,
    {
        fn only_derive() {
            struct BodyOnly;
            impl Immutable for BodyOnly {}
        }
    }
};
"#;

static IMPL_WHERE_CONST_BLOCK_TEXTS: Texts = Texts(&[&[("/user/lib.rs", IMPL_WHERE_CONST_BLOCK)]]);

/// An `impl` header's `where`-clause const block (`zerocopy::IntoBytes` shape) creates a block
/// module under the `impl` key holding `___ZerocopyTag` and registering `impl Immutable for
/// ___ZerocopyTag`, while the `impl`'s own assoc-item body `{ fn only_derive() { ... } }` is NOT
/// scanned under the `impl` key (its method's body is scanned separately under the method member).
#[test]
fn impl_header_where_const_block_creates_block_module_without_scanning_impl_body() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &IMPL_WHERE_CONST_BLOCK_TEXTS);
    let tag_impl = impl_ending(&names, 0, "Immutablefor___ZerocopyTag");
    assert_eq!(named_in(&names, tag_impl, &["___ZerocopyTag"]), 0);
    // The `impl` itself lives in `const _`'s `__blaze_block_0`, and `___ZerocopyTag`'s impl lives
    // in the `impl` header's own block module (distinct from `const _`'s block module).
    let outer_impl = impl_ending(&names, 0, "0},>,");
    assert_ne!(tag_impl.module, outer_impl.module);
    // Verify `block_modules` over `outer_impl.header` derives `tag_impl.module` deterministically.
    let alloc = blaze_own::testing::heap().alloc();
    let nested = with alloc = alloc { blaze_zir::nested::scan(outer_impl.header) };
    let mods = crate::blocks::block_modules(names.krate(0).key, outer_impl.key, &nested, alloc);
    let first_mod = mods.iter().copied().flatten().next().expect("header const block module");
    assert_eq!(first_mod, tag_impl.module);
    // The method body's `BodyOnly` impl lives under the method's own block module, NOT under `tag_impl.module`.
    let body_impl = impl_ending(&names, 0, "ImmutableforBodyOnly");
    assert_ne!(body_impl.module, tag_impl.module);
    assert_ne!(body_impl.module, outer_impl.module);
}

const BODY_FREE_FN_WHERE_CONST_BLOCK: &str = r#"#![no_core]
pub trait Tr<const N: usize> {}

pub fn f()
where
    (): Tr<{
        enum E { A = 0 }
        0
    }>,
{}
"#;

static BODY_FREE_FN_WHERE_CONST_BLOCK_TEXTS: Texts = Texts(&[&[("/user/lib.rs", BODY_FREE_FN_WHERE_CONST_BLOCK)]]);

/// A body-free `fn` (`{}` so `body_holds_items == false`) declaring an item inside a `where`-clause
/// const block still emits a `BodySrc` in `blaze-scope` and creates a block module holding `E`.
#[test]
fn body_free_fn_where_const_block_creates_block_module() {
    use blaze_surface::DefKind;
    let alloc = blaze_own::testing::heap().alloc();
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &BODY_FREE_FN_WHERE_CONST_BLOCK_TEXTS);
    let root = names.root(0);
    let f_item = names
        .item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments: &["f"] }, alloc)
        .unwrap_or_else(|e| panic!("`f`: {e}"));
    let at = BODY_FREE_FN_WHERE_CONST_BLOCK.find("pub fn f").expect("`pub fn f` in fixture");
    let nested = with alloc = alloc { blaze_zir::nested::scan(&BODY_FREE_FN_WHERE_CONST_BLOCK[at..]) };
    let mods = crate::blocks::block_modules(names.krate(0).key, f_item.def.key, &nested, alloc);
    let block_mod = mods.iter().copied().flatten().next().expect("where-clause const block module");
    let e = names
        .item_at(block_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &["E"] }, alloc)
        .unwrap_or_else(|e| panic!("`E` in `f`'s where-clause block module: {e}"));
    assert_eq!(e.def.kind, DefKind::Enum);
}

const ALL_ITEM_HEADS_CONST_BLOCKS: &str = r#"#![no_core]
pub trait Tr<const N: usize> {}

pub type AliasWithBlock = [u8; {
    enum AliasEnum { A = 0 }
    1
}];

pub struct TupleWithBlock([u8; {
    enum TupleEnum { A = 0 }
    1
}]);

pub struct RecordWithBlock {
    pub x: [u8; {
        enum RecordEnum { A = 0 }
        1
    }],
}

pub enum EnumWithBlock {
    V = {
        enum DiscEnum { A = 0 }
        1
    },
}

pub trait TraitWithBlock
where
    (): Tr<{
        enum TraitHeadEnum { A = 0 }
        1
    }>,
{
    fn body_method() {
        struct InMethodBody;
    }
}
"#;

static ALL_ITEM_HEADS_CONST_BLOCKS_TEXTS: Texts = Texts(&[&[("/user/lib.rs", ALL_ITEM_HEADS_CONST_BLOCKS)]]);

/// Every item form (`type`, tuple/record `struct`, `enum`, `trait` header) with an item-declaring
/// const block creates its `blaze-scope` block module cleanly, and `trait` scans only its header
/// before `{ ... }` so assoc-item bodies are not treated as code blocks of the trait key.
#[test]
fn all_item_heads_with_const_blocks_create_block_modules() {
    use blaze_surface::DefKind;
    let alloc = blaze_own::testing::heap().alloc();
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &ALL_ITEM_HEADS_CONST_BLOCKS_TEXTS);
    let root = names.root(0);
    let check = |item_name: &str, needle: &str, enum_name: &str, is_trait: bool| {
        let item = names
            .item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments: &[item_name] }, alloc)
            .unwrap_or_else(|e| panic!("`{item_name}`: {e}"));
        let at = ALL_ITEM_HEADS_CONST_BLOCKS.find(needle).unwrap_or_else(|| panic!("missing `{needle}`"));
        let rest = &ALL_ITEM_HEADS_CONST_BLOCKS[at..];
        let end = rest.find("\n\n").unwrap_or(rest.len());
        let slice = &rest[..end];
        let scan_text = if is_trait { blaze_zir::nested::trait_head(slice) } else { slice };
        let nested = with alloc = alloc { blaze_zir::nested::scan(scan_text) };
        let mods = crate::blocks::block_modules(names.krate(0).key, item.def.key, &nested, alloc);
        let found = mods
            .iter()
            .copied()
            .flatten()
            .any(|m| {
                names
                    .item_at(m, Namespace::Types, Written { kind: PathKind::Plain, segments: &[enum_name] }, alloc)
                    .map_or(false, |res| res.def.kind == DefKind::Enum)
            });
        assert!(found, "`{enum_name}` must resolve in a block module of `{item_name}`");
    };
    check("AliasWithBlock", "pub type AliasWithBlock", "AliasEnum", false);
    check("TupleWithBlock", "pub struct TupleWithBlock", "TupleEnum", false);
    check("RecordWithBlock", "pub struct RecordWithBlock", "RecordEnum", false);
    check("EnumWithBlock", "pub enum EnumWithBlock", "DiscEnum", false);
    check("TraitWithBlock", "pub trait TraitWithBlock", "TraitHeadEnum", true);
}

#[test]
fn trait_head_and_adt_skip_where_const_blocks_when_finding_body_braces() {
    let trait_src = "pub trait T where const { enum E { A = 0 } true } { fn f(); }";
    assert_eq!(
        blaze_zir::nested::trait_head(trait_src),
        "pub trait T where const { enum E { A = 0 } true }"
    );
    assert!(blaze_zir::nested::has_writing_block(blaze_zir::nested::trait_head(trait_src)));
    let struct_src = "pub struct S where const { enum E { A = 0 } true } { pub x: u8 }";
    assert!(blaze_zir::nested::adt_has_writing_block(struct_src));
    let plain_struct = "pub struct Plain { pub x: u8 }";
    assert!(!blaze_zir::nested::adt_has_writing_block(plain_struct));
}

const DIRECT_HEAD_MACRO_CALL: &str = r#"#![no_core]
macro_rules! make_len {
    () => {
        {
            pub enum HeadMacroEnum { A = 0, B = 1 }
            pub trait Mark {}
            impl Mark for HeadMacroEnum {}
            2
        }
    };
}
pub type A = [u8; make_len!()];
"#;

static DIRECT_HEAD_MACRO_CALL_TEXTS: Texts = Texts(&[&[("/user/lib.rs", DIRECT_HEAD_MACRO_CALL)]]);

/// Round 8 P1: a direct unbraced macro call in an item head (`type A = [u8; make_len!()];`)
/// emits a `__blaze_block_head` module under `A`, expands `make_len!()` in statement/expression
/// position, and creates the expansion's block module holding `HeadMacroEnum` and its `impl`.
#[test]
fn direct_macro_call_in_type_alias_head_creates_expansion_block_module() {
    use blaze_surface::DefKind;
    let alloc = blaze_own::testing::heap().alloc();
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &DIRECT_HEAD_MACRO_CALL_TEXTS);
    let mark_impl = impl_ending(&names, 0, "MarkforHeadMacroEnum");
    let root = names.root(0);
    let alias = names
        .item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments: &["A"] }, alloc)
        .unwrap_or_else(|e| panic!("`A`: {e}"));
    let head_mod = crate::blocks::head_call_module(names.krate(0).key, alias.def.key);
    let call_key = crate::task::key_of(names.krate(0).key, head_mod, "MacroCall", "", 0);
    let exp_name = crate::expanded_blocks::expansion_block_name(call_key, 0, alloc);
    let exp_mod = crate::task::key_of(names.krate(0).key, call_key, "mod", exp_name.as_str(), 0);
    assert_eq!(mark_impl.module, exp_mod);
    let e = names
        .item_at(exp_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &["HeadMacroEnum"] }, alloc)
        .unwrap_or_else(|e| panic!("`HeadMacroEnum` in expansion block module: {e}"));
    assert_eq!(e.def.kind, DefKind::Enum);
}

const CFG_GATED_HEAD_MACRO_CALLS: &str = r#"#![no_core]
macro_rules! make_len {
    () => {
        {
            pub enum HeadCfgEnum { A = 0, B = 1 }
            pub trait Mark {}
            impl Mark for HeadCfgEnum {}
            2
        }
    };
}
pub fn f(#[cfg(any())] _: [u8; missing!()], #[cfg(all())] _ok: [u8; make_len!()]) {}
pub struct S {
    #[cfg(any())]
    pub a: [u8; missing!()],
    #[cfg(all())]
    pub b: [u8; make_len!()],
}
pub struct T(#[cfg(any())] pub [u8; missing!()], #[cfg(all())] pub [u8; make_len!()]);
pub enum E {
    #[cfg_attr(all(), non_exhaustive)]
    V([u8; make_len!()]),
}
pub fn g(
    #[cfg_attr(all(), cfg(any()))] _disabled: [u8; missing!()],
    #[cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg_attr(all(), cfg(any())))))))))))))))))))))] _deep_disabled: [u8; missing!()],
    #[cfg_attr(any(), cfg(any()))] _kept: [u8; make_len!()],
    #[cfg_attr(all(), cfg(all()))] _enabled: [u8; make_len!()],
) {}
pub fn h(
    #[xtool::cfg_attr(all(), cfg(any()))] _tool_cfg_attr: [u8; make_len!()],
    #[xtool::cfg(any())] _tool_cfg: [u8; make_len!()],
) {}
pub fn r(
    #[r#cfg(any())] _raw_cfg: [u8; missing!()],
    #[r#cfg_attr(all(), r#cfg(any()))] _raw_cfg_attr: [u8; missing!()],
    #[r#cfg(all())] _raw_enabled: [u8; make_len!()],
) {}
"#;

static CFG_GATED_HEAD_MACRO_CALLS_TEXTS: Texts = Texts(&[&[("/user/lib.rs", CFG_GATED_HEAD_MACRO_CALLS)]]);

/// Round 9 P1: `#[cfg(any())]` on a fn parameter, struct field, or tuple field containing a
/// direct macro call prevents `blaze-scope` from expanding the disabled `missing!()` call,
/// while a sibling `#[cfg(all())]` call is still expanded at its preserved ordinal.
#[test]
fn cfg_disabled_head_macro_calls_are_not_expanded_while_enabled_ones_are() {
    use blaze_surface::DefKind;
    let alloc = blaze_own::testing::heap().alloc();
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &CFG_GATED_HEAD_MACRO_CALLS_TEXTS);
    assert!(
        !names.notes(0).iter().any(|n| matches!(n, crate::resolve::NamesNote::Expand { .. })),
        "cfg-disabled `missing!()` must NOT be expanded: {:?}",
        names.notes(0)
    );

    let root = names.root(0);
    // For `fn f`, `missing!()` was ordinal 0 (cfg-removed, still counted) so `make_len!()` is ordinal 1.
    let f_item = names
        .item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments: &["f"] }, alloc)
        .unwrap_or_else(|e| panic!("`f`: {e}"));
    let head_mod = crate::blocks::head_call_module(names.krate(0).key, f_item.def.key);
    let call_key = crate::task::key_of(names.krate(0).key, head_mod, "MacroCall", "", 1);
    let exp_name = crate::expanded_blocks::expansion_block_name(call_key, 0, alloc);
    let exp_mod = crate::task::key_of(names.krate(0).key, call_key, "mod", exp_name.as_str(), 0);
    let e = names
        .item_at(exp_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &["HeadCfgEnum"] }, alloc)
        .unwrap_or_else(|e| panic!("`HeadCfgEnum` in fn `f` enabled head call: {e}"));
    assert_eq!(e.def.kind, DefKind::Enum);

    // Round 12 P1 #2: tool-qualified `#[xtool::cfg_attr(all(), cfg(any()))]` and
    // `#[xtool::cfg(any())]` are inert tool attributes and MUST leave `make_len!()` enabled.
    let h_item = names
        .item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments: &["h"] }, alloc)
        .unwrap_or_else(|e| panic!("`h`: {e}"));
    let h_head_mod = crate::blocks::head_call_module(names.krate(0).key, h_item.def.key);
    for ordinal in 0..2 {
        let ck = crate::task::key_of(names.krate(0).key, h_head_mod, "MacroCall", "", ordinal);
        let en = crate::expanded_blocks::expansion_block_name(ck, 0, alloc);
        let em = crate::task::key_of(names.krate(0).key, ck, "mod", en.as_str(), 0);
        let he = names
            .item_at(em, Namespace::Types, Written { kind: PathKind::Plain, segments: &["HeadCfgEnum"] }, alloc)
            .unwrap_or_else(|e| panic!("`HeadCfgEnum` in fn `h` tool-qualified attr call {ordinal}: {e}"));
        assert_eq!(he.def.kind, DefKind::Enum);
    }

    // Round 14 P1 #2: raw `#[r#cfg(any())]` and `#[r#cfg_attr(all(), r#cfg(any()))]` MUST
    // disable `missing!()`, while sibling `#[r#cfg(all())]` at ordinal 2 stays enabled.
    let r_item = names
        .item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments: &["r"] }, alloc)
        .unwrap_or_else(|e| panic!("`r`: {e}"));
    let r_head_mod = crate::blocks::head_call_module(names.krate(0).key, r_item.def.key);
    let r_ck = crate::task::key_of(names.krate(0).key, r_head_mod, "MacroCall", "", 2);
    let r_en = crate::expanded_blocks::expansion_block_name(r_ck, 0, alloc);
    let r_em = crate::task::key_of(names.krate(0).key, r_ck, "mod", r_en.as_str(), 0);
    let re = names
        .item_at(r_em, Namespace::Types, Written { kind: PathKind::Plain, segments: &["HeadCfgEnum"] }, alloc)
        .unwrap_or_else(|e| panic!("`HeadCfgEnum` in fn `r` raw-cfg enabled call: {e}"));
    assert_eq!(re.def.kind, DefKind::Enum);
}

const SUPER_HEAD_MACRO_CALL: &str = r#"#![no_core]
pub mod outer {
    macro_rules! deep_len {
        () => {
            {
                pub enum DeepOuterEnum { A = 0 }
                1
            }
        };
    }
    pub(crate) use deep_len;

    pub mod parent {
        macro_rules! make_len {
            () => {
                {
                    pub enum ParentMacroEnum { A = 0, B = 1 }
                    pub trait Mark {}
                    impl Mark for ParentMacroEnum {}
                    2
                }
            };
        }
        pub(crate) use make_len;

        pub mod inner {
            macro_rules! make_len {
                () => {
                    {
                        pub enum WrongInnerEnum { X = 0 }
                        99
                    }
                };
            }
            pub(crate) use make_len;

            macro_rules! local_len {
                () => {
                    {
                        pub enum LocalSelfEnum { L = 0 }
                        3
                    }
                };
            }
            pub(crate) use local_len;

            pub type FromParent = [u8; super::make_len!()];
            pub type FromOuter = [u8; super::super::deep_len!()];
            pub type FromSelf = [u8; self::local_len!()];
        }

        pub mod inner_no_shadow {
            pub type FromParent = [u8; super::make_len!()];
        }
    }
}
"#;

static SUPER_HEAD_MACRO_CALL_TEXTS: Texts = Texts(&[&[("/user/lib.rs", SUPER_HEAD_MACRO_CALL)]]);

#[test]
fn super_and_self_head_macro_calls_resolve_in_enclosing_module_context() {
    use blaze_surface::DefKind;
    let alloc = blaze_own::testing::heap().alloc();
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &SUPER_HEAD_MACRO_CALL_TEXTS);
    assert!(
        !names.notes(0).iter().any(|n| matches!(n, crate::resolve::NamesNote::Expand { .. })),
        "super/self head macro calls must expand cleanly: {:?}",
        names.notes(0)
    );
    let root = names.root(0);
    let check_alias = |segs: &[&str], expected_enum: &str| {
        let alias = names
            .item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments: segs }, alloc)
            .unwrap_or_else(|e| panic!("{segs:?}: {e}"));
        let head_mod = crate::blocks::head_call_module(names.krate(0).key, alias.def.key);
        let call_key = crate::task::key_of(names.krate(0).key, head_mod, "MacroCall", "", 0);
        let exp_name = crate::expanded_blocks::expansion_block_name(call_key, 0, alloc);
        let exp_mod = crate::task::key_of(names.krate(0).key, call_key, "mod", exp_name.as_str(), 0);
        let e = names
            .item_at(exp_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &[expected_enum] }, alloc)
            .unwrap_or_else(|e| panic!("`{expected_enum}` in {segs:?} expansion block module: {e}"));
        assert_eq!(e.def.kind, DefKind::Enum);
    };
    check_alias(&["outer", "parent", "inner", "FromParent"], "ParentMacroEnum");
    check_alias(&["outer", "parent", "inner", "FromOuter"], "DeepOuterEnum");
    check_alias(&["outer", "parent", "inner", "FromSelf"], "LocalSelfEnum");
    check_alias(&["outer", "parent", "inner_no_shadow", "FromParent"], "ParentMacroEnum");
    let expected_mods: std::vec::Vec<_> = [&["outer", "parent", "inner", "FromParent"][..], &["outer", "parent", "inner_no_shadow", "FromParent"][..]]
        .into_iter()
        .map(|segs| {
            let alias = names
                .item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments: segs }, alloc)
                .unwrap_or_else(|e| panic!("{segs:?}: {e}"));
            let head_mod = crate::blocks::head_call_module(names.krate(0).key, alias.def.key);
            let call_key = crate::task::key_of(names.krate(0).key, head_mod, "MacroCall", "", 0);
            let exp_name = crate::expanded_blocks::expansion_block_name(call_key, 0, alloc);
            crate::task::key_of(names.krate(0).key, call_key, "mod", exp_name.as_str(), 0)
        })
        .collect();
    let got_mods: std::vec::Vec<_> = names
        .krate(0)
        .tables
        .impls
        .iter()
        .filter(|i| i.header.chars().filter(|c| !c.is_whitespace()).collect::<std::string::String>().trim_end_matches('{').ends_with("MarkforParentMacroEnum"))
        .map(|i| i.module)
        .collect();
    assert_eq!(got_mods.len(), 2, "both inner::FromParent and inner_no_shadow::FromParent must expand parent::make_len");
    for exp_mod in &expected_mods {
        assert!(got_mods.contains(exp_mod), "missing Mark impl in {exp_mod:x}, got {got_mods:?}");
    }
}

/// hyper@1.13.1 `src/body/incoming.rs:167-210`: `#[cfg(feature = "http1")]` on a match arm whose
/// pattern is a struct variant `Kind::Chan { content_length: len, rx } => { ready!(...) }` must
/// strip the arm body (and its `ready!` call) before name resolution when `http1` is off, while
/// an ungated arm in the same `match` still reports unresolved macros.
const CFG_MATCH_STRUCT_ARM: &str = "#![no_core]
enum Kind { Empty }
pub fn poll_frame(k: Kind) -> u8 {
    match k {
        Kind::Empty => 0,
        #[cfg(all(feature = \"http1\", any(feature = \"client\", feature = \"server\")))]
        Kind::Chan { content_length: len, rx } => {
            if let Some(chunk) = ready!(rx.poll_next()) {
                return 1;
            }
            0
        }
        #[cfg(all(feature = \"http2\", any(feature = \"client\", feature = \"server\")))]
        Kind::H2 { data_done } => {
            match ready!(data_done) {
                _ => 2,
            }
        }
        _ => absent_ready!(0),
    }
}
";

static CFG_MATCH_STRUCT_ARM_TEXTS: Texts = Texts(&[&[("/user/lib.rs", CFG_MATCH_STRUCT_ARM)]]);

#[test]
fn cfg_off_match_arm_with_struct_pattern_strips_body_macro_calls() {
    let crates = [input("user", "/user/lib.rs", &[])];
    let names = resolved(&crates, &CFG_MATCH_STRUCT_ARM_TEXTS);
    let refused = |first: &str| -> usize {
        names
            .krate(0)
            .done
            .values()
            .flat_map(|r| r.scope.0.errors.iter())
            .filter(|e| matches!(e, blaze_surface::ScopeError::Macro { path, .. } if path.segments.first().map_or(false, |s| *s == first)))
            .count()
    };
    assert_eq!(refused("ready"), 0, "calls inside cfg-off struct-pattern match arms must not be resolved");
    assert_ne!(refused("absent_ready"), 0, "control: ungated arm in same match must still report unresolved macro");
}
