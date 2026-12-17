//! A call whose body the LANGUAGE gives (no written impl item to select) on the path `blaze
//! run` takes: a closure's, a fn item's or a fn pointer's `Fn*` method reached through generic
//! layers, as std's `lang_start` -> `catch_unwind` -> `do_call` reaches `main`'s closure. Each row
//! is one `#![no_core]` program, walked over NAMES RECORDS (run/make_one.rs `Maker`, each fn made
//! on its first call) and then built and run whole (`run::run`) for a status computed THROUGH
//! the call.
//!
//! The class (dedup-1127, 3585c56945 = `pre-bstd-wave` + a build fix; hello world on the real
//! std): "`catch_unwind::do_call`: selecting an impl: resolving `FnOnce::call_once`: no impl of
//! trait `FnOnce` holds at these arguments", and the same in the wasm64 links of
//! `print_to_buffer_if_capture_used` and `<impl<T> Option<T>>::map_or`. Every call asks the
//! callee's `#[track_caller]` (blaze-build walk/track_caller.rs `caller_arg`); run.rs
//! `track_caller_item` (28ea1c9b2e) asked impl selection first and refused its `NoImpl` unless
//! `Self` was a trait object, but selection finds WRITTEN impls only, so every closure call,
//! fn item or fn pointer called as `Fn*`, and builtin clone was refused. Before 28ea1c9b2e any
//! refusal but `Missing` fell back to the declaration's attribute (a swallowed error). The fix
//! (fn_item_resolve.rs `language_body`) answers the language's bodies first, as the call loop
//! tables them, and keeps every other refusal an error. `blaze test` never met it: its entry is
//! blaze's own shim calling the test fn directly, with no closure through `Fn*` on the way.
//!
//! The sweep row (front2/check.rs `resolve_instance_full`, e6efa3d123): a program with any
//! `inline for` resolves every concrete trait-method call at its ground arguments, a closure's
//! `FnOnce::call_once` among them; its `NoImpl` was made a hard refusal, so a closure call in
//! such a program was refused too.
//!
//! The helpers are tests/d106_callables.rs's, copied: a test file is its own crate.

use crate::test_assert::Must;
use std::collections::HashMap;

use blaze_emit::{Isa, Os};
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_ids::Hasher;
use blaze_ids::producer::{CodeBuilder, ProducerId, Producers};
use blaze_ladder::body_ids::{BodyId, BodyIds, Read};
use blaze_ladder::code_records::{Builder, MemoryStore, Settings, TierName};
use blaze_ladder::crates::{Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::keys::checker_of;
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::run::OverflowChecks;
use blaze_ladder::run::make_one::{Maker, NamesRecords, walk_records};
use blaze_own::Alloc;
use blaze_scope::resolve::aligned;
use blaze_scope::{items_record, names_record};
use blaze_surface::ItemKind;
use blaze_toolchain::ToolchainId;
use blaze_typeck::ItemKey;

const DIR: &str = "/ladder/";
const ROOT: &str = "/ladder/src/main.rs";
/// Overflow wraps: a `no_core` program declares no `panic_const_*` item.
const OVERFLOW: OverflowChecks = OverflowChecks::Off;
/// The crates that can declare a lang item: the program's own, the only one.
const LANG_CRATES: [usize; 1] = [0];

/// The lang items (core's marker.rs, ops/unsize.rs, ops/function.rs, clone.rs) as the pinned
/// library declares them, and the generic callers the rows share: `run_once` is std's
/// `catch_unwind(f)` reduced (one generic layer calling `f()` at `F: FnOnce() -> R`).
const HEAD: &str = "#![feature(no_core, lang_items, unboxed_closures, fn_traits, rustc_attrs)]
#![no_core]
#![no_main]
#![allow(internal_features)]

#[lang = \"pointee_sized\"]
trait PointeeSized {}

#[lang = \"meta_sized\"]
trait MetaSized: PointeeSized {}

#[lang = \"sized\"]
trait Sized: MetaSized {}

#[lang = \"legacy_receiver\"]
trait LegacyReceiver: PointeeSized {}

impl<T: PointeeSized> LegacyReceiver for &T {}
impl<T: PointeeSized> LegacyReceiver for &mut T {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for u32 {}
impl Copy for u8 {}

#[lang = \"unsize\"]
trait Unsize<T: PointeeSized>: PointeeSized {}

#[lang = \"coerce_unsized\"]
trait CoerceUnsized<T: PointeeSized> {}

impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'b T {}
impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T {}

#[lang = \"dispatch_from_dyn\"]
trait DispatchFromDyn<T> {}

impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> DispatchFromDyn<&'a U> for &'a T {}
impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> DispatchFromDyn<&'a mut U> for &'a mut T {}

#[lang = \"tuple_trait\"]
trait Tuple {}

#[lang = \"fn_once\"]
#[rustc_paren_sugar]
trait FnOnce<Args: Tuple> {
    #[lang = \"fn_once_output\"]
    type Output;
    extern \"rust-call\" fn call_once(self, args: Args) -> Self::Output;
}

#[lang = \"fn_mut\"]
#[rustc_paren_sugar]
trait FnMut<Args: Tuple>: FnOnce<Args> {
    extern \"rust-call\" fn call_mut(&mut self, args: Args) -> Self::Output;
}

#[lang = \"fn\"]
#[rustc_paren_sugar]
trait Fn<Args: Tuple>: FnMut<Args> {
    extern \"rust-call\" fn call(&self, args: Args) -> Self::Output;
}

fn run_once<R, F: FnOnce() -> R>(f: F) -> R {
    f()
}

fn forty_two() -> u8 {
    42
}

struct Count(u8);

fn take(c: Count) -> u8 {
    c.0 + 1
}
";

/// `HEAD`, then `tail` (the row's items and its `main`).
fn program(tail: &str) -> String {
    format!("{HEAD}{tail}")
}

fn isa() -> Isa {
    Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs }
}

fn builder() -> Builder {
    Builder {
        isa: isa(),
        tier: TierName::Reference,
        settings: Settings::baseline(OVERFLOW, blaze_build::Panic::Unwind),
        toolchain: ToolchainId([7; 32]),
        producer: producer(),
        edition: edition::PackageEdition::of_manifest("2024").must("2024 is an edition"),
    }
}

fn producer() -> ProducerId<CodeBuilder> {
    Producers::for_tests(b"d106 language bodies").get::<CodeBuilder>()
}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn leak(s: &str) -> &'static str {
    Box::leak(s.to_string().into_boxed_str())
}

/// The records and texts as kept after the solve (tests/d106_records.rs `Kept`).
#[derive(Clone, Default)]
struct Kept {
    names: Vec<&'static [u8]>,
    items: Vec<&'static [u8]>,
    files: Vec<HashMap<String, &'static str>>,
    expansions: Vec<HashMap<LibKey, &'static str>>,
    origins: Vec<HashMap<LibKey, &'static [u8]>>,
}

impl Load<'static> for Kept {
    fn names(&self, krate: usize) -> Option<&'static [u8]> {
        self.names.get(krate).copied()
    }

    fn items(&self, krate: usize) -> Option<&'static [u8]> {
        self.items.get(krate).copied()
    }

    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'static str> {
        self.files.get(krate)?.get(path.as_str()).copied()
    }

    fn expansion(&self, krate: usize, call: LibKey) -> Option<LoadedExpansion<'static>> {
        let text = self.expansions.get(krate)?.get(&call).copied()?;
        let origins = self.origins.get(krate).and_then(|by_call| by_call.get(&call)).copied().map(|bytes| {
            if bytes.is_empty() {
                (&[][..], &[][..])
            } else {
                blaze_scope::expansion_origins::split(bytes).unwrap_or_else(|e| panic!("the fixture's origins of {call:?}: {e}"))
            }
        });
        Some(LoadedExpansion { text, origins })
    }
}

fn made_origins(call: LibKey, origins: &Result<&[u8], blaze_scope::expansion_origins::OriginsError>) -> &'static [u8] {
    use blaze_scope::expansion_origins::OriginsError;
    match origins {
        Ok(bytes) => Box::leak(bytes.to_vec().into_boxed_slice()),
        Err(OriginsError::Rewritten { .. } | OriginsError::Unplaced { .. }) => &[],
        Err(e) => panic!("the origins of expansion {call:x}: {e:?}"),
    }
}

/// One program's names records: the solve's output, the solve itself gone.
struct Fixture {
    kept: Kept,
    keys: &'static [CrateItemKey],
    crate_names: &'static [&'static str],
}

/// `text` solved once, each crate's two records written from the solve.
fn fixture(text: &str) -> Fixture {
    let files = [(String::from(ROOT), String::from(text))];
    let a = alloc();
    let edition = edition::PackageEdition::of_manifest("2024").must("2024 is an edition");
    let user = UserCrate { name: "ladder", dir: DIR, root: ROOT, files: &files, edition, panic: blaze_build::Panic::Unwind };
    let tc = Toolchain::none(a);
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let crate_names: &'static [&'static str] = Vec::leak(crates.iter().map(|c| leak(c.name)).collect());
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("the fixture's one solve: {e}"));
    let mut kept = Kept::default();
    for c in names.crates().iter() {
        kept.names.push(aligned(&names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("the names record of `{}`: {e:?}", c.name)), blaze_own::testing::bump()));
        kept.items.push(aligned(&items_record::encode_with(c, &names, a).unwrap_or_else(|e| panic!("the items record of `{}`: {e:?}", c.name)), blaze_own::testing::bump()));
        kept.files.push(c.files.iter().map(|f| (f.package.as_str().to_string(), leak(f.text))).collect());
        kept.expansions.push(c.expansions.iter().filter_map(|(call, e)| e.made.map(|m| (*call, leak(m.text)))).collect());
        kept.origins.push(c.expansions.iter().filter_map(|(call, e)| e.made.as_ref().map(|m| (*call, made_origins(*call, &m.origins)))).collect());
    }
    Fixture { kept, keys, crate_names }
}

/// A FRESH reader of `f`'s records, as one `blaze run` process makes it.
fn reader(f: &Fixture) -> NamesRecords<'static> {
    let a = alloc();
    let frame: &'static blaze_mem::Frame = Box::leak(Box::new(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).must("the reader's frame")));
    let log: &'static Log<'static> = Box::leak(Box::new(Log::new(f.crate_names, a)));
    let load: &'static Kept = Box::leak(Box::new(f.kept.clone()));
    let records: &'static Records<'static> = Box::leak(Box::new(Records::new(f.keys, load, log, frame, a)));
    NamesRecords { records, frame, lang_crates: &LANG_CRATES, body_sources: None, impl_shelf: None }
}

fn logged(records: &Records<'_>) -> Vec<String> {
    records.errors().iter().map(|e| e.to_string()).collect()
}

/// The checker key of crate 0's fn named `name`.
fn fn_named(f: &Fixture, name: &str) -> ItemKey {
    let records = reader(f).records;
    let mut found = None;
    assert!(records.each_item(0, &mut |key, _| if found.is_none() && records.kind_of_item(key) == Some(ItemKind::Function) && records.name_of(key) == Some(name) {
        found = Some(checker_of(key));
    }), "the program's items record lists its items");
    found.unwrap_or_else(|| panic!("no fn named `{name}`: {:?}", logged(records)))
}

const READS: [Read; 1] = [Read { fact: [3; 32], digest: [4; 32] }];

/// The command's BodyCheck keys, answered for EVERY item (tests/d106_records.rs `EveryItem`).
struct EveryItem;

impl BodyIds for EveryItem {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        Some(BodyId { key: Hasher::new("d106 language bodies every item").part(&item.0.to_le_bytes()[..]).finish(), reads: &READS })
    }

    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        (*fact == READS[0].fact).then_some(READS[0].digest)
    }

    fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
        Some(Read { fact: [8; 32], digest: [9; 32] })
    }
}

/// The walk of `text` over names records from `main`, every instance made: its counts, or the
/// refusal's text (the lazy path `blaze run` takes: each fn made on its first call).
fn walk_text(text: &str) -> Result<String, String> {
    let f = fixture(text);
    let main = fn_named(&f, "main");
    let mut store = MemoryStore::new_in(alloc());
    let mut maker = Maker::new(reader(&f), Some(main), &builder(), alloc());
    walk_records(main, &EveryItem, &mut store, &builder(), &producer(), &mut maker, alloc()).map(|(_, counts)| counts.to_string()).map_err(|e| e.to_string())
}

/// `text` built by the new front end in `edition` and run whole: its status, or the refusal.
fn run_whole(text: &str, edition: &'static str) -> Result<u8, String> {
    let files = [blaze_ladder::refusal::SourceFile { path: "src/main.rs", text }];
    let new = blaze_ladder::run::NewFront { package: "ladder", edition, shelf: None, overflow: blaze_build::OverflowChecks::Off };
    blaze_ladder::run::run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared()).map_err(|e| e.to_string())
}

/// The row `name`: `HEAD` + `tail` walked over names records, then run whole to `want`.
/// Prints "d106 language bodies <name>: walk <counts>; status <n>".
fn row(name: &str, tail: &str, want: u8) {
    let text = program(tail);
    let counts = walk_text(&text).unwrap_or_else(|e| panic!("{name}: the walk over names records refused: {e}"));
    let status = run_whole(&text, "2024").unwrap_or_else(|e| panic!("{name}: the whole run refused: {e}"));
    println!("d106 language bodies {name}: walk {counts}; status {status}");
    assert_eq!(status, want, "{name}: the status computed through the call");
}

// (1) `run_once(f)` (`F: FnOnce() -> R`, the body calls `f()`) at each callable the language
// gives `FnOnce` for: the call is `FnOnce::call_once` at `[F, ()]`, with no impl item.

/// (a) A CAPTURING closure, by reference (`k` read in place) and by move (a non-`Copy`
/// `Count` consumed, so the closure is `FnOnce` only): `(40 + 2) + (20 + 1)` = 63.
#[test]
fn a_capturing_closure_through_fn_once() {
    row(
        "capturing closure through FnOnce",
        "
#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let k = 40u8;
    let by_ref = run_once(|| k + 2);
    let c = Count(20);
    let by_move = run_once(move || take(c));
    (by_ref + by_move) as i32
}
",
        63,
    );
}

/// (b) A NON-CAPTURING closure (zero-sized): 42.
#[test]
fn a_non_capturing_closure_through_fn_once() {
    row(
        "non-capturing closure through FnOnce",
        "
#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    run_once(|| 42u8) as i32
}
",
        42,
    );
}

/// (c) A FN ITEM passed as a value: `forty_two()` = 42.
#[test]
fn a_fn_item_through_fn_once() {
    row(
        "fn item through FnOnce",
        "
#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    run_once(forty_two) as i32
}
",
        42,
    );
}

/// (d) A FN POINTER: `forty_two()` through the pointer = 42.
#[test]
fn a_fn_pointer_through_fn_once() {
    row(
        "fn pointer through FnOnce",
        "
#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let p: fn() -> u8 = forty_two;
    run_once(p) as i32
}
",
        42,
    );
}

// (2) The library shapes of the stop, reduced.

/// `Option::map_or` with a closure (core's option.rs: `match self { Some(t) => f(t), None =>
/// default }`, `F: FnOnce(T) -> U`): `(20 + 22) + 5` = 47.
#[test]
fn option_map_or_with_a_closure() {
    row(
        "Option::map_or with a closure",
        "
enum Option<T> {
    None,
    Some(T),
}

impl<T> Option<T> {
    fn map_or<U, F: FnOnce(T) -> U>(self, default: U, f: F) -> U {
        match self {
            Option::Some(t) => f(t),
            Option::None => default,
        }
    }
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let k = 22u8;
    let some = Option::Some(20u8).map_or(0, |x| x + k);
    let none = Option::<u8>::None.map_or(5, |x| x + k);
    (some + none) as i32
}
",
        47,
    );
}

/// A closure taking a REFERENCE (`print_to_buffer_if_capture_used`'s
/// `OUTPUT_CAPTURE.try_with(|s| ..)`, `F: FnOnce(&T) -> R`): `40 + 2` = 42.
#[test]
fn a_closure_of_a_reference_through_fn_once() {
    row(
        "closure of a reference through FnOnce",
        "
fn with_ref<R, F: FnOnce(&u8) -> R>(f: F) -> R {
    let v = 40u8;
    f(&v)
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let two = 2u8;
    with_ref(|v: &u8| *v + two) as i32
}
",
        42,
    );
}

/// std's `catch_unwind(|| main())` shape: the closure passed through TWO generic layers
/// (`catch_unwind` -> `try_`) into `do_call`, which calls `FnOnce::call_once(f, ())` by path:
/// `40 + 2` = 42.
#[test]
fn catch_unwind_shape_through_two_generic_layers() {
    row(
        "catch_unwind shape",
        "
fn do_call<R, F: FnOnce() -> R>(f: F) -> R {
    FnOnce::call_once(f, ())
}

fn try_<R, F: FnOnce() -> R>(f: F) -> R {
    do_call(f)
}

fn catch_unwind<R, F: FnOnce() -> R>(f: F) -> R {
    try_(f)
}

fn user_main() -> u8 {
    40
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let two = 2u8;
    catch_unwind(|| user_main() + two) as i32
}
",
        42,
    );
}

/// The same with `do_call` REIFIED, as std's `try` hands `do_call::<F, R>` to the
/// `catch_unwind` intrinsic as a fn pointer: the pointer called with the closure and an out
/// slot, its body calling `f()`: `40 + 2` = 42.
#[test]
fn catch_unwind_shape_with_do_call_reified() {
    row(
        "catch_unwind shape, do_call reified",
        "
fn do_call<F: FnOnce() -> u8>(f: F, out: *mut u8) {
    unsafe {
        *out = f();
    }
}

fn try_<F: FnOnce() -> u8>(f: F) -> u8 {
    let mut r = 0u8;
    let p: fn(F, *mut u8) = do_call::<F>;
    p(f, &mut r as *mut u8);
    r
}

fn catch_unwind<F: FnOnce() -> u8>(f: F) -> u8 {
    try_(f)
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let two = 2u8;
    catch_unwind(move || 40 + two) as i32
}
",
        42,
    );
}

// (3) The sweep (rule 54): the other bodies the language gives on the same question.

/// A closure CLONED (the language's `Clone`, clone_shim.rs: a builtin body) and then called
/// through `FnOnce` (its body): `Clone::clone` at `[closure]` and `FnOnce::call_once` at
/// `[closure, ()]` both ask `#[track_caller]` with no impl item: `(40 + 1) + (40 + 1)` = 82.
#[test]
fn a_closure_cloned_then_called() {
    row(
        "closure cloned then called",
        "
#[lang = \"clone\"]
trait Clone: Sized {
    fn clone(&self) -> Self;
}

impl Clone for u8 {
    fn clone(&self) -> u8 {
        *self
    }
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let k = 40u8;
    let c = move || k + 1;
    let d = Clone::clone(&c);
    (run_once(c) + run_once(d)) as i32
}
",
        82,
    );
}

/// front2/check.rs `resolve_instance_full` (e6efa3d123): a program with an `inline for` (the
/// blaze edition's) resolves each concrete trait-method call at ground arguments, the
/// closure's `FnOnce::call_once` among them, whose `NoImpl` the solver's builtin rule holds.
/// Run whole only (the walk's fixture is the 2024 edition): `(1 + 2) + (40 + 2)` = 45.
#[test]
fn a_closure_call_in_a_program_with_inline_for() {
    let text = program(
        "
#[lang = \"panic_bounds_check\"]
fn panic_bounds_check(_index: usize, _len: usize) -> ! {
    loop {}
}

fn sum_pair() -> u8 {
    let mut acc: u8 = 0;
    inline for x in (1u8, 2u8) {
        acc = acc + x;
    }
    acc
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let two = 2u8;
    (sum_pair() + run_once(|| 40 + two)) as i32
}
",
    );
    let status = run_whole(&text, "blaze-2026.11").unwrap_or_else(|e| panic!("closure call with inline for: the whole run refused: {e}"));
    println!("d106 language bodies closure call with inline for: status {status}");
    assert_eq!(status, 45, "closure call with inline for: the status computed through the call");
}
