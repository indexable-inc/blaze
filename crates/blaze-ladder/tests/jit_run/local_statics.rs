//! A `static` declared in a BODY is an ordinary static: its head is its declared type and its
//! mutability, from its body's lowering (front2 locals.rs), its initializer a constant context,
//! its value a static of the run. Each position std writes one in, as a `no_core` program
//! walked over NAMES RECORDS (no refusal, the records' log empty) and run whole to a status
//! computed through the static.
//!
//! The stop that started it (g204119, std hello world): std's `thread_local_inner!` declares
//! `#[thread_local] static __RUST_STD_INTERNAL_VAL: $crate::..::EagerStorage<$t> =
//! $crate::..::EagerStorage::new(__RUST_STD_INTERNAL_INIT);` in a closure of a `const { }` block
//! of `OUTPUT_CAPTURE`'s initializer. The body's lowering copies that item out of the
//! expansion's words, which SPELL `$crate`; lexed again, `$` stopped the type, the `=` fell in an
//! error node, and the static had "no body" (heads.rs `LOCAL_NO_BODY`). blaze-zir now lowers a
//! text that spells `$crate` from its words (lib.rs `spelled_words`):
//! [`a_static_a_body_macro_writes_with_dollar_crate`] and
//! [`the_thread_local_shape_with_dollar_crate`] are that case.
//!
//! The Reference: "Static items" ([items.static.init]: a static outside an extern block has an
//! initializer); "Statements", "Item declarations": an item in a block is in scope in the block,
//! "it is otherwise identical in meaning to declaring the item outside the statement block";
//! "Mutable statics"; "Closure types"; "Constant evaluation", "Const blocks". `#[thread_local]`
//! is the unstable attribute std's `thread_local!` writes (feature `thread_local`).
//!
//! The fixture, reader and walk are tests/foreign_abi_everywhere.rs's, which are
//! tests/d106_records.rs's (one test file cannot use another's helpers).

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
/// The crates that can declare a lang item: the program's own, the only one.
const LANG_CRATES: [usize; 1] = [0];

fn builder() -> Builder {
    Builder {
        isa: Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs },
        tier: TierName::Reference,
        settings: Settings::baseline(OverflowChecks::Off, blaze_build::Panic::Unwind),
        toolchain: ToolchainId([7; 32]),
        producer: producer(),
        edition: edition::PackageEdition::of_manifest("2024").expect("2024 is an edition"),
    }
}

fn producer() -> ProducerId<CodeBuilder> {
    Producers::for_tests(b"local statics").get::<CodeBuilder>()
}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn leak(s: &str) -> &'static str {
    Box::leak(s.to_string().into_boxed_str())
}

/// The records and texts as kept after the solve (as tests/d106_records.rs `Kept`).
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
        // The fixture keeps the origins in the joined form: its two parts, cut where the column
        // starts (empty: the text keeps none). None kept for the call: none served.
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

/// The origin column an expansion's text keeps, as a loader serves it: empty for a text that
/// keeps none by design.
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
    let a = alloc();
    let files = [(String::from(ROOT), String::from(text))];
    let edition = edition::PackageEdition::of_manifest("2024").expect("2024 is an edition");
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
    let frame: &'static blaze_mem::Frame = Box::leak(Box::new(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the reader's frame")));
    let log: &'static Log<'static> = Box::leak(Box::new(Log::new(f.crate_names, a)));
    let load: &'static Kept = Box::leak(Box::new(f.kept.clone()));
    let records: &'static Records<'static> = Box::leak(Box::new(Records::new(f.keys, load, log, frame, a)));
    NamesRecords { records, frame, lang_crates: &LANG_CRATES, body_sources: None, impl_shelf: None }
}

/// What the records' log holds, as text.
fn logged(records: &Records<'_>) -> Vec<String> {
    records.errors().iter().map(|e| e.to_string()).collect()
}

const READS: [Read; 1] = [Read { fact: [3; 32], digest: [4; 32] }];

/// A stand-in for the command's BodyCheck keys that answers for every item (as
/// tests/d106_records.rs `EveryItem`).
struct EveryItem;

impl BodyIds for EveryItem {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        Some(BodyId { key: Hasher::new("local statics every item").part(&item.0.to_le_bytes()[..]).finish(), reads: &READS })
    }

    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        (*fact == READS[0].fact).then_some(READS[0].digest)
    }

    fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
        Some(Read { fact: [8; 32], digest: [9; 32] })
    }
}

/// The checker key of crate 0's free fn named `name`.
fn fn_named(f: &Fixture, name: &str) -> ItemKey {
    let records = reader(f).records;
    let mut found = Vec::new();
    assert!(records.each_item(0, &mut |key, _| if records.kind_of_item(key) == Some(ItemKind::Function) && records.name_of(key) == Some(name) {
        found.push(key);
    }), "the program's items record lists its items");
    let [key] = found.as_slice() else { panic!("{} fns named `{name}` (one wanted)", found.len()) };
    checker_of(*key)
}

/// One walk of `f`'s program from `main` over a fresh reader and a fresh `Maker`: its counts, or
/// the walk's refusal with the records' log beside it.
fn try_walk(f: &Fixture) -> Result<String, String> {
    let main = fn_named(f, "main");
    let names = reader(f);
    let b = builder();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker = Maker::new(names, Some(main), &b, alloc());
    match walk_records(main, &EveryItem, &mut store, &b, &producer(), &mut maker, alloc()) {
        Ok((_, counts)) if logged(names.records).is_empty() => Ok(counts.to_string()),
        Ok((_, counts)) => Err(format!("the walk ({counts}) left the records' log {:?}", logged(names.records))),
        Err(e) => Err(format!("the record walk: {e}; the records filed {:?}", logged(names.records))),
    }
}

/// The program `text` run whole: its status.
fn run_whole(text: &str) -> u8 {
    let files = [blaze_ladder::refusal::SourceFile { path: "src/main.rs", text }];
    let new = blaze_ladder::run::NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
    blaze_ladder::run::run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
        .unwrap_or_else(|e| panic!("the whole program's run: {e}"))
}

/// A `#![no_core]` program: the lang items it needs (the closure traits as the pinned
/// library's core declares them, as tests/front2_closure_fn_ptr.rs does), `never()`, `items`,
/// and a `main` returning `ret` (an `i32` expression).
fn program(items: &str, ret: &str) -> String {
    format!(
        "#![feature(no_core, lang_items, unboxed_closures, rustc_attrs, thread_local, type_alias_impl_trait)]
#![no_core]
#![no_main]

#[lang = \"pointee_sized\"]
trait PointeeSized {{}}

#[lang = \"meta_sized\"]
trait MetaSized: PointeeSized {{}}

#[lang = \"sized\"]
trait Sized: MetaSized {{}}

#[lang = \"copy\"]
trait Copy {{}}

#[lang = \"tuple_trait\"]
trait Tuple {{}}

#[lang = \"fn_once\"]
#[rustc_paren_sugar]
trait FnOnce<Args: Tuple> {{
    #[lang = \"fn_once_output\"]
    type Output;
    extern \"rust-call\" fn call_once(self, args: Args) -> Self::Output;
}}

#[lang = \"fn_mut\"]
#[rustc_paren_sugar]
trait FnMut<Args: Tuple>: FnOnce<Args> {{
    extern \"rust-call\" fn call_mut(&mut self, args: Args) -> Self::Output;
}}

#[lang = \"fn\"]
#[rustc_paren_sugar]
trait Fn<Args: Tuple>: FnMut<Args> {{
    extern \"rust-call\" fn call(&self, args: Args) -> Self::Output;
}}

fn never() -> bool {{
    false
}}

{items}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {{
    {ret}
}}
"
    )
}

/// `items` and `ret` as [`program`] writes them: walked over the records with no refusal and
/// nothing filed, then run whole to status 3.
fn runs_to_three(label: &str, items: &str, ret: &str) {
    let text = program(items, ret);
    let f = fixture(&text);
    let counts = try_walk(&f).unwrap_or_else(|e| {
        // Printed too: a failed run shows its test's own output first.
        println!("local static {label}: {e}");
        panic!("local static {label}: {e}")
    });
    let status = run_whole(&text);
    assert_eq!(status, 3, "{label}: the run's status, read through the static");
    println!("local static {label}: {counts}; run status {status}");
}

/// [`runs_to_three`] without the whole-program run: walked over the records with no refusal
/// and nothing filed. For a program whose fact the whole-program walk cannot reach by design:
/// that walk (`run::run` over `Front2Program::new`, run.rs `build_from`) checks only what it
/// foresees from `main`'s bodies, and no binary runs it (`blaze run` and `blaze test` make
/// each fn on demand, run/make_one.rs); D159 and D197 (8) delete it (audit F12), and D197
/// refuses a fix that adds a planner's scan to it. The record walk builds the same fns, so a
/// layout that needs a fact it does not have is refused there by name.
fn walks_clean(label: &str, items: &str, ret: &str) {
    let text = program(items, ret);
    let f = fixture(&text);
    let counts = try_walk(&f).unwrap_or_else(|e| {
        println!("local static {label}: {e}");
        panic!("local static {label}: {e}")
    });
    println!("local static {label}: {counts}");
}

/// A static with an initializer in a fn body, read and returned.
/// Prints "local static fn body: {counts}; run status 3".
#[test]
fn a_static_in_a_fn_body_is_read() {
    runs_to_three(
        "fn body",
        "fn read_local() -> i32 {
    static S: i32 = 3;
    S
}",
        "read_local()",
    );
}

/// A `static mut` in a fn body, written then read through a raw pointer to it (the Reference,
/// "Mutable statics"; `&raw mut` makes no reference to it).
#[test]
fn a_static_mut_in_a_fn_body_is_written_then_read() {
    runs_to_three(
        "static mut",
        "fn write_then_read() -> i32 {
    static mut N: i32 = 1;
    unsafe {
        let p = &raw mut N;
        *p = 3;
        *p
    }
}",
        "write_then_read()",
    );
}

/// dedup-1127 (blaze-own's four drop-count tests, `thin_arc::tests::zst_drop_count` and the
/// rest, each "left: 0"): a `static` declared in a fn body is ONE static to every body in its
/// block's scope (the Reference, "Item declarations": "otherwise identical in meaning to
/// declaring the item outside the statement block"). Each failing test declares the counter
/// static in the test fn, bumps it from a `Drop` impl declared beside it, and reads it in the
/// test fn; the module-level counter of `tests.rs` (`UNIT_DROPS`) and a counter handed in
/// through an `Arc` (`thin_vec::tests::drop_counts_and_panic_safety`) both pass. Here a nested
/// fn item writes the static and the outer fn reads it: a key of the static made relative to
/// the body that names it gives the nested fn a static of its own and the run status 0.
#[test]
fn a_static_in_a_fn_body_written_by_a_nested_fn_is_the_one_read() {
    runs_to_three(
        "written by a nested fn",
        "fn outer() -> i32 {
    static mut N: i32 = 0;
    fn set() {
        unsafe {
            let p = &raw mut N;
            *p = 3;
        }
    }
    set();
    unsafe {
        let p = &raw mut N;
        *p
    }
}",
        "outer()",
    );
}

/// The same written by a method of an impl declared in the same body (the drop-count tests'
/// shape: `struct ZstDrop; impl Drop for ZstDrop { fn drop(&mut self) { ZST_DROPS... } }`),
/// called on a unit struct of that body.
#[test]
fn a_static_in_a_fn_body_written_by_a_nested_impls_method_is_the_one_read() {
    runs_to_three(
        "written by a nested impl's method",
        "fn outer() -> i32 {
    static mut N: i32 = 0;
    struct Setter;
    impl Setter {
        fn set(self) {
            unsafe {
                let p = &raw mut N;
                *p = 3;
            }
        }
    }
    Setter.set();
    unsafe {
        let p = &raw mut N;
        *p
    }
}",
        "outer()",
    );
}

/// A static declared in a closure's body, the closure called.
#[test]
fn a_static_in_a_closure_body_is_read() {
    runs_to_three(
        "closure body",
        "fn via_closure() -> i32 {
    let f = || {
        static C: i32 = 3;
        C
    };
    f()
}",
        "via_closure()",
    );
}

/// std's `thread_local!` shape without `#[thread_local]`: a static in a closure inside a
/// `const { }` block whose value is the closure as a fn pointer, called by `main`.
#[test]
fn a_static_in_a_closure_of_a_const_block_is_read() {
    runs_to_three(
        "closure of a const block",
        "fn key() -> fn() -> i32 {
    const {
        let f: fn() -> i32 = || {
            static V: i32 = 3;
            V
        };
        f
    }
}",
        "(key())()",
    );
}

/// The same with `#[thread_local]` on the static (each thread its own `V`; this program has
/// one thread): read through the thread-local getter, as a module-level `#[thread_local]`
/// static is (run/special.rs).
#[test]
fn a_thread_local_static_in_a_closure_of_a_const_block_is_read() {
    runs_to_three(
        "thread-local in a closure of a const block",
        "fn key() -> fn() -> i32 {
    const {
        let f: fn() -> i32 = || {
            #[thread_local]
            static V: i32 = 3;
            V
        };
        f
    }
}",
        "(key())()",
    );
}

/// THE CAUSE: a static a macro call in a body writes, whose type and initializer spell
/// `$crate` (the expansion's words do; the body's lowering copies the item's text out of them).
/// Before blaze-zir's `spelled_words`, its `=` was lost and it was "declared in a body with
/// no body". Prints "local static dollar crate in a body: {counts}; run status 3".
#[test]
fn a_static_a_body_macro_writes_with_dollar_crate() {
    runs_to_three(
        "dollar crate in a body",
        "pub type Num = i32;

pub const THREE: Num = 3;

macro_rules! local_static {
    () => {{
        static V: $crate::Num = $crate::THREE;
        V
    }};
}

fn via_macro() -> i32 {
    local_static!()
}",
        "via_macro()",
    );
}

/// std's `thread_local_inner!` const arm, whole: a macro call in a constant's initializer
/// writes a const block whose closure declares a `#[thread_local]` static spelling `$crate` in
/// its type and initializer; the constant is the closure as a fn pointer.
#[test]
fn the_thread_local_shape_with_dollar_crate() {
    runs_to_three(
        "thread_local shape with dollar crate",
        "pub struct Storage(pub i32);

impl Storage {
    pub const fn new(v: i32) -> Storage {
        Storage(v)
    }

    pub fn get(&self) -> i32 {
        self.0
    }
}

macro_rules! tl_inner {
    ($t:ty, $init:expr) => {{
        const INIT: $t = $init;
        const {
            let f: fn() -> i32 = || {
                #[thread_local]
                static VAL: $crate::Storage = $crate::Storage::new(INIT);
                VAL.get()
            };
            f
        }
    }};
}

const KEY: fn() -> i32 = tl_inner!(i32, 3);",
        "KEY()",
    );
}

/// A fn declared in a body with no body (not Rust: "Functions", [items.fn.body]) is refused BY
/// NAME (rule 19): its kind, its name as written and the body it is in, never a bare key.
/// Prints "local static refusal: {the refusal}".
#[test]
fn a_bodiless_fn_in_a_body_is_refused_by_name() {
    let items = "fn holder() -> i32 {
    fn nobody() -> i32;
    if never() {
        return nobody();
    }
    3
}";
    let text = program(items, "holder()");
    let f = fixture(&text);
    let e = try_walk(&f).expect_err("a fn with no body outside an `extern` block is refused");
    assert!(e.contains("a fn in a block `nobody`"), "the refusal names the item: {e}");
    // Its body by path (`holder`, under whatever the crate root's path is shown as).
    assert!(e.contains("declared in the body of") && e.contains("holder"), "the refusal names its body: {e}");
    println!("local static refusal: {e}");
}

// A TYPE ALIAS'S `impl Trait` HELD BY A TYPE whose defining fn nothing calls, on this file's
// walk over names records (the lazy program, which checks a fn only when it is needed). These
// live here for the walk and the run this file already has, not for statics.
//
// The stop (t1800, 12 of tempo's tests): eyre 0.6.14's `DefaultHandler::default_with`
// (src/lib.rs:737) holds an `Option<std::backtrace::Backtrace>`; `Backtrace` holds
// `LazyLock<Capture, LazyResolve>` with `type LazyResolve = impl (FnOnce() -> Capture) + ..`,
// defined by `#[define_opaque(LazyResolve)] fn lazy_resolve` (std backtrace.rs:433), which
// `default_with` never calls. Its layout needs the hidden type, read from `lazy_resolve`'s
// check record; the lazy program had no row for it: "an `impl Trait` type whose defining fn
// is not in the program (not reached, or it did not check)". Now the build names the owner
// (`BuildError::OpaqueOwnerUnchecked`) and the make (run/make_one.rs) checks it and builds
// again. The Reference, "Type aliases" and RFC 2515: the alias's hidden type is the one its
// defining uses give, whether or not the program calls them.

/// A type holding the alias whose defining fn `make` nothing calls, laid out by `absent`'s
/// build: walked with no refusal. Not run whole: the whole-program walk checks only the fns
/// `main`'s bodies call, so `make` is not in its program ("needs its defining fn .. checked,
/// which is not in the program"); that walk is deleted by D159 and D197 (8) and no binary runs
/// it ([`walks_clean`]). The record walk makes `make` when the layout names it (run/make_one.rs,
/// `BuildError::OpaqueOwnerUnchecked`). Prints "local static opaque unreached: {counts}".
#[test]
fn an_alias_opaque_whose_defining_fn_is_not_called_is_laid_out() {
    walks_clean(
        "opaque unreached",
        "type Hidden = impl Sized;

#[define_opaque(Hidden)]
fn make() -> Hidden {
    7u8
}

enum Maybe {
    Some(Hidden),
    None,
}

#[inline(never)]
fn absent() -> Maybe {
    Maybe::None
}",
        "match absent() {
        Maybe::None => 3,
        Maybe::Some(_) => 4,
    }",
    );
}

/// The twin of std's own shape (backtrace.rs:431 `mod helper`): the alias in a module, its
/// defining fn in ANOTHER module naming it by a path (`#[define_opaque(super::a::Hidden)]`),
/// never called. The hidden type is the defining fn's, found by its attribute over the crate
/// (front2 tait.rs `defining_fn`): before, the alias itself was checked as the fn ("NotAHead
/// .. a type alias", tempo t1935d, eyre's `default_with`). Walked over the records only, for
/// the reason [`walks_clean`] and the test above give: `make` is never called.
/// Prints "local static opaque by path: {counts}".
#[test]
fn an_alias_opaque_defined_in_another_module_by_path_is_laid_out() {
    walks_clean(
        "opaque by path",
        "mod a {
    // `super::`: a `no_core` crate has no prelude, and `Sized` is declared at its root.
    pub type Hidden = impl super::Sized;
}

mod b {
    #[define_opaque(super::a::Hidden)]
    pub fn make() -> super::a::Hidden {
        7u8
    }
}

enum Maybe {
    Some(a::Hidden),
    None,
}

#[inline(never)]
fn absent() -> Maybe {
    Maybe::None
}",
        "match absent() {
        Maybe::None => 3,
        Maybe::Some(_) => 4,
    }",
    );
}

/// The `eyre::DefaultHandler` -> `Box::new` -> `SizedTypeProperties::LAYOUT` shape: a generic
/// associated constant (`Props::SIZE`, mirroring `SizedTypeProperties::LAYOUT`) calls `size_of`
/// on a struct holding a TAIT (`type LazyResolve = impl FnOnce() -> u64`) whose defining fn
/// returns a closure capturing a struct and is never called. Constant evaluation's layout
/// (`ConstsWorld::opaque_hidden`) must check the defining fn on demand (capturing its closure
/// facts too) and lay out the struct cleanly instead of refusing "field 0 ... has no ground form".
#[test]
fn const_layout_of_struct_holding_uncalled_tait_closure_succeeds() {
    walks_clean(
        "const layout of uncalled tait closure",
        "#[rustc_intrinsic]
const fn size_of<T>() -> usize;

struct Capture {
    a: u64,
    b: u64,
}

mod helper {
    pub(super) type LazyResolve = impl super::FnOnce() -> u64;

    #[define_opaque(LazyResolve)]
    pub(super) fn lazy_resolve(c: super::Capture) -> LazyResolve {
        move || c.a + c.b
    }
}

enum Inner {
    None,
    Captured(helper::LazyResolve),
}

struct Holder {
    f: Inner,
}

trait Props: Sized {
    const SIZE: usize = size_of::<Self>();
}

impl<T> Props for T {}

#[inline(never)]
fn layout_size<T>() -> usize {
    T::SIZE
}",
        "layout_size::<Holder>() as i32",
    );
}

/// An enum with >64 explicit discriminant constants (mirroring `nix::errno::consts::Errno`, which
/// has 107 `= libc::E*` variants on macOS and 133 on Linux): `lazy/fill.rs` (`adt_row` / `make_want`)
/// and the other `NeedConst` driver loops must evaluate every explicit discriminant instead of
/// stopping at 64 (`MOST_ADT_LENS`).
#[test]
fn enum_with_more_than_64_const_discriminants_builds_row() {
    use core::fmt::Write as _;
    let a = alloc();
    let mut items = blaze_ladder::Covariant::new(blaze_own::cap::String::new(), a);
    for i in 1..=80 {
        writeln!(items, "const C{i}: i32 = {i};").expect("write enum source");
    }
    with alloc = a { items.push_str("#[repr(i32)]\nenum BigErrno {\n    Zero = 0,\n") };
    for i in 1..=80 {
        writeln!(items, "    E{i} = C{i},").expect("write enum source");
    }
    with alloc = a { items.push_str("}\n#[inline(never)]\nfn pick(e: BigErrno) -> i32 {\n    match e {\n        BigErrno::E80 => 3,\n        _ => 4,\n    }\n}\n") };
    walks_clean("big errno discriminants", &items, "pick(BigErrno::E80)");
}

/// The twin: the same alias where its defining fn IS called (`some` calls `make`), so the walk
/// checks `make` by the call: 3 (`Maybe::Some`).
/// Prints "local static opaque called: {counts}; run status 3".
#[test]
fn an_alias_opaque_whose_defining_fn_is_called_is_laid_out() {
    runs_to_three(
        "opaque called",
        "type Hidden = impl Sized;

#[define_opaque(Hidden)]
fn make() -> Hidden {
    7u8
}

enum Maybe {
    Some(Hidden),
    None,
}

#[inline(never)]
fn some() -> Maybe {
    Maybe::Some(make())
}",
        "match some() {
        Maybe::Some(_) => 3,
        Maybe::None => 4,
    }",
    );
}

/// The control: the same holder with a plain `u8` field and no opaque: 3 by the same walk.
/// Prints "local static opaque control: {counts}; run status 3".
#[test]
fn a_holder_with_no_opaque_is_laid_out() {
    runs_to_three(
        "opaque control",
        "enum Maybe {
    Some(u8),
    None,
}

#[inline(never)]
fn absent() -> Maybe {
    Maybe::None
}",
        "match absent() {
        Maybe::None => 3,
        Maybe::Some(_) => 4,
    }",
    );
}

/// The builtins tracing's callsite static uses, as core declares them, and its
/// `$crate::__macro_support` re-export. The programs below write `"handle_tip"` where tracing
/// writes `file!()`: a program of given files has no package, so no body sources (front2
/// program.rs `make`), and `file!()` in a body is refused by name (body_host.rs
/// `BodyHost::place`, D96 (4): no package to show), as the item host refuses it
/// ([`a_callsite_static_with_file_in_a_program_of_given_files_is_refused_by_name`]). `file!()`
/// with a package is blaze-cli's `engine_check_checks_a_callsite_static_with_line_in_eager_input`.
const CALLSITE_SUPPORT: &str = "#[rustc_builtin_macro]
#[macro_export]
macro_rules! concat {
    ($($t:tt)*) => {{ /* compiler built-in */ }};
}

#[rustc_builtin_macro]
#[macro_export]
macro_rules! file {
    () => {{ /* compiler built-in */ }};
}

#[rustc_builtin_macro]
#[macro_export]
macro_rules! line {
    () => {{ /* compiler built-in */ }};
}

pub mod __macro_support {
    pub use crate::concat;
}
";

/// tempo rt-loop a2000 on the RUN path: tracing's `event!` writes its callsite static in the
/// user's fn, its initializer `concat!(file!(), ":", line!())` through `$crate::__macro_support`
/// (here `"handle_tip"` for `file!()`: [`CALLSITE_SUPPORT`]).
/// The static, a copy of the expansion's words, is placed at the `event!` call in `handle_tip`
/// (front2 body.rs `body_at`, `fixed`); before, at its local key, which the names do not place:
/// `line!()` refused, the static not lowered. 3 (the tuple's second field).
/// Prints "local static callsite by a macro: {counts}; run status 3".
#[test]
fn a_callsite_static_a_macro_writes_with_line_in_eager_input_runs() {
    let items = format!(
        "{CALLSITE_SUPPORT}
macro_rules! event {{
    () => {{{{
        static META: (&str, i32) = ($crate::__macro_support::concat!(\"handle_tip\", \":\", line!()), 3);
        META.1
    }}}};
}}

fn handle_tip() -> i32 {{
    event!()
}}"
    );
    runs_to_three("callsite by a macro", &items, "handle_tip()");
}

/// The twin: the same static written by hand in the fn (a written local, placed at its own
/// call's byte): 3. Prints "local static callsite by hand: {counts}; run status 3".
#[test]
fn a_callsite_static_written_by_hand_with_line_in_eager_input_runs() {
    let items = format!(
        "{CALLSITE_SUPPORT}
fn handle_tip() -> i32 {{
    static META: (&str, i32) = (crate::__macro_support::concat!(\"handle_tip\", \":\", line!()), 3);
    META.1
}}"
    );
    runs_to_three("callsite by hand", &items, "handle_tip()");
}

/// The control: the by-hand static with `file!()` as tracing writes it, in a program of given
/// files (no package: [`CALLSITE_SUPPORT`]): the walk is refused, by name, at the host's place
/// question, never answered with a made-up path (rule 3). Remove `file!()` and the refusal goes
/// ([`a_callsite_static_written_by_hand_with_line_in_eager_input_runs`]).
#[test]
fn a_callsite_static_with_file_in_a_program_of_given_files_is_refused_by_name() {
    let items = format!(
        "{CALLSITE_SUPPORT}
fn handle_tip() -> i32 {{
    static META: (&str, i32) = (crate::__macro_support::concat!(file!(), \":\", line!()), 3);
    META.1
}}"
    );
    let refusal = try_walk(&fixture(&program(&items, "handle_tip()"))).expect_err("`file!()` in a body of a program with no package");
    assert!(refusal.contains("HostError { ask: Place, why: Refused }"), "refused at the place question: {refusal}");
}

/// Regression for `tempo-ext` (`Iterator::chain` with `std::env::SplitPaths`): a TAIT alias
/// (`type SplitPaths = Map<impl FnMut(u8) -> bool>`) wrapped in a struct and passed to a generic
/// trait method whose post-analysis `Reveal::All` ground resolution asks for the alias opaque's
/// hidden type must define the alias via `#[define_opaque(..)]` and reveal it instead of failing
/// with `Gap { Hidden(AliasOpaque { .. }) }`.
#[test]
fn tait_alias_opaque_revealed_in_generic_trait_method_runs() {
    runs_to_three(
        "tait alias opaque in generic trait method",
        "mod unix {
    use super::{FnMut, Sized};

    pub struct Map<F> {
        pub val: u8,
        pub f: F,
    }

    pub type SplitPaths = Map<impl FnMut(u8) -> bool>;

    #[define_opaque(SplitPaths)]
    pub fn split_paths(val: u8) -> SplitPaths {
        fn is_three(b: u8) -> bool {
            b == 3
        }
        Map { val, f: is_three }
    }
}

pub struct SplitPaths {
    inner: unix::SplitPaths,
}

trait MyIter {
    type Item;
    fn first(&mut self) -> Self::Item;
    fn chain<U: MyIntoIter<Item = Self::Item>>(self, other: U) -> Chain<Self, U::IntoIter>
    where
        Self: Sized,
    {
        Chain { a: self, b: other.into_iter() }
    }
}

trait MyIntoIter {
    type Item;
    type IntoIter: MyIter<Item = Self::Item>;
    fn into_iter(self) -> Self::IntoIter;
}

impl<I: MyIter> MyIntoIter for I {
    type Item = I::Item;
    type IntoIter = I;
    fn into_iter(self) -> I {
        self
    }
}

struct Once(i32);
impl MyIter for Once {
    type Item = i32;
    fn first(&mut self) -> i32 {
        self.0
    }
}

impl MyIter for SplitPaths {
    type Item = i32;
    fn first(&mut self) -> i32 {
        if (self.inner.f)(self.inner.val) { 3 } else { 0 }
    }
}

struct Chain<A, B> {
    a: A,
    b: B,
}

impl<A: MyIter<Item = i32>, B: MyIter<Item = i32>> Chain<A, B> {
    fn sum(&mut self) -> i32 {
        self.a.first() + self.b.first()
    }
}

#[inline(never)]
fn run_chain() -> i32 {
    let sp = SplitPaths { inner: unix::split_paths(3) };
    let mut c = Once(0).chain(sp);
    c.sum()
}",
        "run_chain()",
    );
}

/// Regression for `tempo-chainspec` (`test_tempo_hardforks_in_inner_hardforks`): calling a
/// required trait fn returning `impl Trait` (RPITIT) in lazy mode — both when the selected impl
/// fn returns its own `impl Trait` and when it returns a concrete type — and passing the RPITIT
/// value into another method must table/check the trait fn and selected impl fn on demand rather
/// than failing with "whose trait fn or selected impl fn is not in the program".
#[test]
fn rpitit_trait_and_impl_fn_built_lazily_runs() {
    runs_to_three(
        "rpitit lazy trait and impl fn",
        "trait MyIter {
    fn next_val(&mut self) -> i32;
    fn read_once(mut self) -> i32
    where
        Self: Sized,
    {
        self.next_val()
    }
}

struct One(i32);
impl MyIter for One {
    fn next_val(&mut self) -> i32 {
        self.0
    }
}

trait Hardforks {
    fn forks_iter(&self) -> impl MyIter;
}

struct SpecOpaque(i32);
impl Hardforks for SpecOpaque {
    fn forks_iter(&self) -> impl MyIter {
        One(self.0)
    }
}

struct SpecConcrete(i32);
impl Hardforks for SpecConcrete {
    fn forks_iter(&self) -> One {
        One(self.0)
    }
}

#[inline(never)]
fn check_both() -> i32 {
    let a = SpecOpaque(1).forks_iter().read_once();
    let b = SpecConcrete(2).forks_iter().read_once();
    a + b
}",
        "check_both()",
    );
}

/// Regression for `tempo-dkg-onchain-artifacts` (`bytes::buf::buf_impl::Buf::try_get_u32`):
/// a local `const SIZE: usize = size_of::<$typ>();` inside a macro expansion block used as the
/// array length in `*const [_; SIZE]` (whose element type `_` has no path node!) inside a closure
/// in a trait default method must resolve `SIZE` from the enclosing block scope instead of
/// failing with `NotFound` at the module.
#[test]
fn macro_local_const_in_infer_array_ptr_cast_runs() {
    runs_to_three(
        "macro local const in infer array ptr cast",
        "#[rustc_intrinsic]
const fn size_of<T>() -> usize;

macro_rules! buf_try_get_impl {
    ($this:ident, $typ:ty) => {{
        const SIZE: usize = size_of::<$typ>();
        let f = |src: *const u8| unsafe {
            let [_, _, _, last] = *(src as *const _ as *const [_; SIZE]);
            last
        };
        f($this.ptr())
    }};
}

trait Buf {
    fn ptr(&self) -> *const u8;
    fn try_get_u32(&mut self) -> u8 {
        buf_try_get_impl!(self, u32)
    }
}

struct SliceBuf {
    data: [u8; 4],
}

impl Buf for SliceBuf {
    fn ptr(&self) -> *const u8 {
        &self.data as *const [u8; 4] as *const u8
    }
}

#[inline(never)]
fn read_buf() -> i32 {
    let mut b = SliceBuf { data: [0, 0, 0, 3] };
    b.try_get_u32() as i32
}",
        "read_buf()",
    );
}

/// Regression for cold cached-`Typed` lazy runs referencing body-local foreign statics (plain
/// `extern "C" { static environ; }` and `#[linkage = "extern_weak"] static pidfd_getpid;`) plus
/// a Rust static whose initializer carries a transitive `DataTarget::Static` relocation to a
/// foreign static: `body_statics` and `statics::static_values` must ensure every foreign static's
/// head in `Store::fns` / `Store::statics` without running `check_body`, and preserve
/// `extern_weak: true`.
#[test]
fn cold_typed_record_foreign_statics_including_extern_weak_and_transitive_ref() {
    use blaze_ladder::run::make_one::{FromRecord, Twin};
    use blaze_ladder::seam::FrontEnd;

    let text = "#![feature(no_core, lang_items, linkage)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

unsafe extern \"C\" {
    static TRANSITIVE_EXT: *const u8;
}

static HOLD_EXT: *const *const u8 = unsafe { &TRANSITIVE_EXT as *const *const u8 };

#[inline(never)]
fn use_foreign_statics() -> usize {
    unsafe extern \"C\" {
        static environ: *const *const u8;
        #[linkage = \"extern_weak\"]
        static pidfd_getpid: *const u8;
    }
    unsafe {
        let a = (&environ as *const *const *const u8) as usize;
        let b = (&pidfd_getpid as *const *const u8) as usize;
        let c = (&HOLD_EXT as *const *const *const u8) as usize;
        a ^ b ^ c
    }
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    (use_foreign_statics() & 1) as i32
}
";

    let f = fixture(text);
    let b = builder();
    let main_key = fn_named(&f, "main");
    let use_key = fn_named(&f, "use_foreign_statics");

    // 1. Typing oracle walk (`SecondCheck` vs cold `FromRecord::rechecked`): byte-equal entries
    // and ZERO `check_body` invocations on the reading side.
    let names = reader(&f);
    let checking = Maker::new(names, Some(main_key), &b, alloc());
    let typing = FromRecord::rechecked(names, Some(main_key), alloc()).expect("rechecked double");
    let reading = Maker::typed(names, Some(main_key), typing, &b, alloc());
    let mut twin = Twin::new(checking, reading, alloc());
    let mut store = MemoryStore::new_in(alloc());
    let (walk, counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut twin, alloc())
        .unwrap_or_else(|e| panic!("cold typed-record foreign statics walk failed: {e}; log={:?}", logged(names.records)));
    assert!(logged(names.records).is_empty(), "records log must be empty: {:?}", logged(names.records));
    assert!(counts.made > 0, "expected makes in walk: {counts}");
    assert_eq!(twin.compared, counts.make_calls(), "every entry must match byte-for-byte");
    let program = twin.reading.program().expect("reading program");
    assert_eq!(program.counts().checked, 0, "cold reading maker must not run check_body");

    // 2. Inspect the emitted code entry of `use_foreign_statics` (byte-identical to the cold
    // reading maker's): verify plain `environ` (`Space::Outside`) and weak `pidfd_getpid`
    // (`Space::WeakOutside`).
    let use_row = (0..walk.len())
        .find(|&r| walk.tabled(r) == use_key)
        .expect("use_foreign_statics reached by walk");
    let use_code_key = walk.key(use_row).expect("use_foreign_statics code key");
    let bytes = blaze_ladder::code_records::entry_of(&store, use_code_key)
        .expect("store read")
        .expect("use_foreign_statics entry bytes");
    let entry = blaze_ladder::code_records::EntryView::read(bytes).expect("valid EntryView");
    use blaze_code::record::Space;
    let mut saw_environ = false;
    let mut saw_pidfd_getpid = false;
    for i in 0..entry.record.targets() {
        let target = entry.record.target(i);
        match target.space {
            Space::Outside => {
                if entry.record.name(target.symbol) == Some("environ") {
                    saw_environ = true;
                }
            }
            Space::WeakOutside => {
                if entry.record.name(target.symbol) == Some("pidfd_getpid") {
                    saw_pidfd_getpid = true;
                }
            }
            Space::Func | Space::Static | Space::Vtable | Space::Tls => {}
        }
    }
    assert!(saw_environ, "expected body-local foreign static `environ` as Space::Outside");
    assert!(saw_pidfd_getpid, "expected body-local extern_weak static `pidfd_getpid` as Space::WeakOutside");

    // 3. Verify the cold reading `LazyProgram` also recorded the transitive foreign static
    // `TRANSITIVE_EXT` reached via `HOLD_EXT`'s initializer (`DataTarget::Static`).
    let mut ext_keys = Vec::new();
    assert!(names.records.each_item(0, &mut |key, _| {
        if names.records.kind_of_item(key) == Some(ItemKind::Static)
            && names.records.name_of(key) == Some("TRANSITIVE_EXT")
        {
            ext_keys.push(checker_of(key));
        }
    }));
    let [ext_key] = ext_keys.as_slice() else {
        panic!("expected one TRANSITIVE_EXT static, found {}", ext_keys.len());
    };
    assert_eq!(program.foreign_static(*ext_key), Some("TRANSITIVE_EXT"));
    assert_eq!(
        program.static_item(*ext_key),
        Some(blaze_build::StaticItem { thread_local: false, mutable: false, extern_weak: false })
    );
}

/// Regression for cached-record verification (`make_one.rs` `ReadKind::Static` / `ReadKind::ForeignStatic`
/// -> `LazyProgram::make_static_value`) on in-body foreign statics:
/// - `std/src/sys/env/unix.rs:57`: `unsafe extern "C" { static mut environ: *const *const u8; }`
/// - `std/src/sys/thread_local/destructors/linux_like.rs:15`: `#[linkage = "extern_weak"] static __dso_handle`
///   beside a local struct in the same block
/// - `std/src/sys/fs/unix.rs:117`: macro-expanded `#[linkage = "extern_weak"] static statx` inside a local fn
/// - top-level `extern "C" { #[linkage = "extern_weak"] static TOP_WEAK; }`
/// - CONTROL: regular in-body Rust `static LOCAL_VAL: i32 = 42;` (must evaluate as a Rust static, not foreign)
///
/// Cold walk builds every entry; a second warm walk with a fresh `Maker` against the same store
/// must verify every entry with 0 re-makes instead of trying to constant-evaluate `environ`'s
/// non-existent body (`its text has no body`).
#[test]
fn warm_cached_walk_verifies_in_body_foreign_statics_and_extern_weak() {
    use blaze_ladder::seam::FrontEnd;

    let text = "#![feature(no_core, lang_items, linkage)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for i32 {}
impl Copy for usize {}
impl<T> Copy for *const T {}
impl<T> Copy for *mut T {}

unsafe extern \"C\" {
    #[linkage = \"extern_weak\"]
    static TOP_WEAK: *const u8;
}

macro_rules! weak_syscall {
    (fn $name:ident() -> i32;) => {
        unsafe fn $name() -> usize {
            unsafe extern \"C\" {
                #[linkage = \"extern_weak\"]
                static $name: *const u8;
            }
            unsafe { (&raw const $name) as usize }
        }
    };
}

#[inline(never)]
pub unsafe fn environ() -> *mut *const *const u8 {
    unsafe extern \"C\" {
        static mut environ: *const *const u8;
    }
    &raw mut environ
}

#[inline(never)]
pub unsafe fn register() -> usize {
    #[repr(transparent)]
    pub struct LocalInt(pub i32);
    let _x = LocalInt(1);
    unsafe extern \"C\" {
        #[linkage = \"extern_weak\"]
        static __dso_handle: *mut u8;
    }
    unsafe { (&raw const __dso_handle) as usize }
}

#[inline(never)]
pub unsafe fn try_statx() -> usize {
    weak_syscall!(fn statx() -> i32;);
    unsafe { statx() }
}

#[inline(never)]
pub fn local_rust_static() -> i32 {
    static LOCAL_VAL: i32 = 42;
    LOCAL_VAL
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    unsafe {
        let a = environ() as usize;
        let b = register();
        let c = try_statx();
        let d = (&raw const TOP_WEAK) as usize;
        ((a ^ b ^ c ^ d) & 1) as i32 + local_rust_static()
    }
}
";

    let f = fixture(text);
    let b = builder();
    let main_key = fn_named(&f, "main");
    let environ_key = fn_named(&f, "environ");
    let register_key = fn_named(&f, "register");

    let mut store = MemoryStore::new_in(alloc());

    // 1. Cold walk: compiles all functions and the control Rust static `LOCAL_VAL`.
    let cold_names = reader(&f);
    let mut cold_maker = Maker::new(cold_names, Some(main_key), &b, alloc());
    let (cold_walk, cold_counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut cold_maker, alloc())
        .unwrap_or_else(|e| panic!("cold walk failed: {e}"));
    assert!(cold_counts.made > 0, "expected cold makes: {cold_counts}");
    let cold_prog = cold_maker.program().expect("cold program");

    // Verify `environ` emitted `Space::Outside("environ")` and `register` emitted `Space::WeakOutside("__dso_handle")`.
    let check_target = |fn_key, want_space, want_name| {
        let row = (0..cold_walk.len()).find(|&r| cold_walk.tabled(r) == fn_key).expect("fn reached");
        let code_key = cold_walk.key(row).expect("fn code key");
        let bytes = blaze_ladder::code_records::entry_of(&store, code_key).expect("store read").expect("entry bytes");
        let entry = blaze_ladder::code_records::EntryView::read(bytes).expect("valid EntryView");
        let found = (0..entry.record.targets()).any(|i| {
            let t = entry.record.target(i);
            t.space == want_space && entry.record.name(t.symbol) == Some(want_name)
        });
        assert!(found, "expected {want_space:?} `{want_name}` in fn {fn_key:?}");
    };
    check_target(environ_key, blaze_code::record::Space::Outside, "environ");
    check_target(register_key, blaze_code::record::Space::WeakOutside, "__dso_handle");

    // Control: `LOCAL_VAL` must be walked as a Rust static datum (not foreign).
    let local_static_row = (0..cold_walk.len())
        .find(|&r| cold_walk.kind(r) == blaze_ladder::body_ids::RowKind::Static)
        .expect("control in-body Rust static LOCAL_VAL must be walked as a Rust static datum");
    let local_static_key = cold_walk.tabled(local_static_row);
    assert_eq!(cold_prog.foreign_static(local_static_key), None, "control Rust static must not be foreign");

    // 2. Warm walk with a fresh `Maker` against the SAME store: verifies every cached record
    // (`ReadKind::Static` and `ReadKind::ForeignStatic` -> `make_static_value`), including
    // in-body `extern "C" { static mut environ; }` and `#[linkage = "extern_weak"]`, with 0 re-makes.
    let warm_names = reader(&f);
    let mut warm_maker = Maker::new(warm_names, Some(main_key), &b, alloc());
    let (warm_walk, warm_counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut warm_maker, alloc())
        .unwrap_or_else(|e| panic!("warm cached walk failed on in-body foreign statics: {e}"));
    assert_eq!(warm_counts.made, 0, "warm walk must reuse all cached records without re-making: {warm_counts}");
    assert_eq!(warm_walk.len(), cold_walk.len(), "warm walk must reach the exact same rows");
}

/// Regression for the exact Linux `std` shapes across `std::fs`, `thread_local!`, and `std::env`:
/// - `std/src/sys/pal/unix/weak/{weak_linkage,syscall}.rs` + `std/src/sys/fs/unix.rs:117`:
///   Rust 2.0 `decl_macro` (`macro weak` inside `macro syscall`) expanding `#[linkage = "extern_weak"]`
///   inside a `let ref $name = { unsafe extern "C" { ... } };` block expression inside `try_statx`.
/// - `std/src/sys/thread_local/destructors/linux_like.rs:15`:
///   in-body `#[linkage = "extern_weak"] static __dso_handle` and `#[cfg_attr(all(), linkage = "extern_weak")]`
///   beside a local `#[repr(transparent)] pub struct`.
/// - `std/src/sys/env/unix.rs:57`:
///   in-body `unsafe extern "C" { static mut environ: *const *const u8; }` reused by a brand-new
///   second caller (`main_second_caller`) against a warm store with a fresh `Maker`.
#[test]
fn linux_std_decl_macro_extern_weak_and_second_caller_cached_environ() {
    use blaze_ladder::seam::FrontEnd;

    let text = "#![feature(no_core, lang_items, linkage, decl_macro)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for i32 {}
impl Copy for usize {}
impl<T> Copy for *const T {}
impl<T> Copy for *mut T {}
impl Copy for unsafe extern \"C\" fn() -> i32 {}

enum Opt<T> {
    None,
    Some(T),
}

impl<T: Copy> Copy for Opt<T> {}

struct ExternWeak<F: Copy> {
    weak_ptr: Opt<F>,
}

impl<F: Copy> ExternWeak<F> {
    #[inline]
    fn new(weak_ptr: Opt<F>) -> Self {
        ExternWeak { weak_ptr }
    }

    #[inline]
    fn is_some(&self) -> i32 {
        match self.weak_ptr {
            Opt::Some(_) => 1,
            Opt::None => 0,
        }
    }
}

pub(crate) macro weak {
    (fn $name:ident() -> $ret:ty;) => (
        let ref $name: ExternWeak<unsafe extern \"C\" fn() -> $ret> = {
            unsafe extern \"C\" {
                #[linkage = \"extern_weak\"]
                static $name: Opt<unsafe extern \"C\" fn() -> $ret>;
            }
            ExternWeak::new(unsafe { $name })
        };
    )
}

pub(crate) macro syscall {
    (fn $name:ident() -> $ret:ty;) => (
        #[inline(never)]
        unsafe fn $name() -> $ret {
            weak!(fn $name() -> $ret;);
            $name.is_some()
        }
    )
}

#[inline(never)]
pub unsafe fn environ() -> *mut *const *const u8 {
    unsafe extern \"C\" {
        static mut environ: *const *const u8;
    }
    &raw mut environ
}

#[inline(never)]
pub unsafe fn register() -> usize {
    #[repr(transparent)]
    pub struct LocalCInt(pub i32);
    let _c = LocalCInt(1);
    unsafe extern \"C\" {
        #[linkage = \"extern_weak\"]
        static __dso_handle: *mut u8;
        #[cfg_attr(all(), linkage = \"extern_weak\")]
        static __cxa_thread_atexit_impl: *const u8;
    }
    unsafe { ((&raw const __dso_handle) as usize) ^ ((&raw const __cxa_thread_atexit_impl) as usize) }
}

#[inline(never)]
pub unsafe fn try_statx() -> i32 {
    syscall!(fn statx() -> i32;);
    unsafe { statx() }
}

#[inline(never)]
pub fn local_rust_static() -> i32 {
    static LOCAL_VAL: i32 = 42;
    LOCAL_VAL
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    unsafe {
        let a = environ() as usize;
        let b = register();
        let c = try_statx();
        (((a ^ b) & 1) as i32) + c + local_rust_static()
    }
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn second_caller() -> i32 {
    unsafe {
        let a = environ() as usize;
        let b = register();
        let c = try_statx();
        (((a ^ b) & 1) as i32) + c + local_rust_static() + 1
    }
}
";

    let f = fixture(text);
    let b = builder();
    let main_key = fn_named(&f, "main");
    let second_key = fn_named(&f, "second_caller");
    let environ_key = fn_named(&f, "environ");
    let register_key = fn_named(&f, "register");

    let mut store = MemoryStore::new_in(alloc());

    // 1. Cold walk from `main`: builds all reachable items including decl_macro-expanded `statx`.
    let cold_names = reader(&f);
    let mut cold_maker = Maker::new(cold_names, Some(main_key), &b, alloc());
    let (cold_walk, cold_counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut cold_maker, alloc())
        .unwrap_or_else(|e| panic!("cold walk failed: {e}"));
    assert!(cold_counts.made > 0, "expected cold makes: {cold_counts}");
    let cold_prog = cold_maker.program().expect("cold program");

    let has_target_in = |fn_key, want_space, want_name| {
        let row = (0..cold_walk.len()).find(|&r| cold_walk.tabled(r) == fn_key).expect("fn reached");
        let code_key = cold_walk.key(row).expect("fn code key");
        let bytes = blaze_ladder::code_records::entry_of(&store, code_key).expect("store read").expect("entry bytes");
        let entry = blaze_ladder::code_records::EntryView::read(bytes).expect("valid EntryView");
        (0..entry.record.targets()).any(|i| {
            let t = entry.record.target(i);
            t.space == want_space && entry.record.name(t.symbol) == Some(want_name)
        })
    };
    assert!(has_target_in(environ_key, blaze_code::record::Space::Outside, "environ"), "environ must emit Space::Outside(\"environ\")");
    assert!(has_target_in(register_key, blaze_code::record::Space::WeakOutside, "__dso_handle"), "register must emit Space::WeakOutside(\"__dso_handle\")");
    assert!(
        has_target_in(register_key, blaze_code::record::Space::WeakOutside, "__cxa_thread_atexit_impl"),
        "register cfg_attr extern_weak must emit Space::WeakOutside(\"__cxa_thread_atexit_impl\")"
    );

    // Verify macro-expanded `try_statx::statx` emitted `Space::WeakOutside("statx")`.
    let found_statx_weak = (0..cold_walk.len()).any(|r| {
        let Some(code_key) = cold_walk.key(r) else { return false };
        let Ok(Some(bytes)) = blaze_ladder::code_records::entry_of(&store, code_key) else { return false };
        let Ok(entry) = blaze_ladder::code_records::EntryView::read(bytes) else { return false };
        (0..entry.record.targets()).any(|i| {
            let t = entry.record.target(i);
            t.space == blaze_code::record::Space::WeakOutside && entry.record.name(t.symbol) == Some("statx")
        })
    });
    assert!(found_statx_weak, "decl_macro weak!/syscall! statx must emit Space::WeakOutside(\"statx\")");

    // Control: `LOCAL_VAL` walks as a Rust static datum (not foreign).
    let local_static_row = (0..cold_walk.len())
        .find(|&r| cold_walk.kind(r) == blaze_ladder::body_ids::RowKind::Static)
        .expect("control Rust static LOCAL_VAL must be walked as RowKind::Static");
    assert!(cold_prog.foreign_static(cold_walk.tabled(local_static_row)).is_none(), "control Rust static must not be foreign");

    // 2. Warm walk of `main` on a fresh `Maker`: 0 re-makes.
    let warm_names = reader(&f);
    let mut warm_maker = Maker::new(warm_names, Some(main_key), &b, alloc());
    let (warm_walk, warm_counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut warm_maker, alloc())
        .unwrap_or_else(|e| panic!("warm walk failed: {e}"));
    assert!(warm_counts.made == 0, "warm walk must reuse all cached records: {warm_counts}");
    assert!(warm_walk.len() == cold_walk.len());

    // 3. Brand-new second caller `second_caller` on a fresh `Maker` against the SAME warm store:
    // compiles ONLY `second_caller` (1 make) while verifying cached `environ`, `register`, `try_statx`,
    // and decl_macro `statx` without failing on `its text has no body`.
    let second_names = reader(&f);
    let mut second_maker = Maker::new(second_names, Some(main_key), &b, alloc());
    let (_second_walk, second_counts) = walk_records(second_key, &EveryItem, &mut store, &b, &producer(), &mut second_maker, alloc())
        .unwrap_or_else(|e| panic!("second-caller warm walk failed on cached in-body foreign statics: {e}"));
    assert!(second_counts.made == 1, "second caller must compile only second_caller and reuse cached std-like callees: {second_counts}");
}

/// Regression for cold cached-`Typed` lazy runs of bodies performing overloaded `Deref`,
/// `DerefMut`, `Index`, and `IndexMut` calls (e.g. `std`'s `<impl CStringArray>::push` doing
/// `self.ptrs.len()` via `Deref` and `self.ptrs[argc] = ...` via `IndexMut`): none of those
/// implicit lang-trait methods appear in `checked.callees`, so `table_body_facts` must file
/// their trait member heads upfront rather than failing with `BuildError::NoAbi`.
#[test]
fn cold_typed_record_overloaded_deref_and_index_have_abi_upfront() {
    use blaze_ladder::run::make_one::{FromRecord, Twin};

    let text = "#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"pointee_sized\"]
trait PointeeSized {}

#[lang = \"meta_sized\"]
trait MetaSized: PointeeSized {}

#[lang = \"sized\"]
trait Sized: MetaSized {}

#[lang = \"copy\"]
trait Copy {}

#[lang = \"deref\"]
trait Deref {
    type Target: ?Sized;
    fn deref(&self) -> &Self::Target;
}

#[lang = \"deref_mut\"]
trait DerefMut: Deref {
    fn deref_mut(&mut self) -> &mut Self::Target;
}

#[lang = \"index\"]
trait Index<Idx: ?Sized> {
    type Output: ?Sized;
    fn index(&self, index: Idx) -> &Self::Output;
}

#[lang = \"index_mut\"]
trait IndexMut<Idx: ?Sized>: Index<Idx> {
    fn index_mut(&mut self, index: Idx) -> &mut Self::Output;
}

struct Inner {
    first_val: i32,
    second_val: i32,
}

impl Inner {
    fn first(&self) -> i32 {
        self.first_val
    }
    fn bump_second(&mut self) {
        self.second_val = self.second_val + 1;
    }
}

struct Arr {
    inner: Inner,
}

impl Deref for Arr {
    type Target = Inner;
    fn deref(&self) -> &Inner {
        &self.inner
    }
}

impl DerefMut for Arr {
    fn deref_mut(&mut self) -> &mut Inner {
        &mut self.inner
    }
}

impl Index<usize> for Arr {
    type Output = i32;
    fn index(&self, index: usize) -> &i32 {
        if index == 0 { &self.inner.first_val } else { &self.inner.second_val }
    }
}

impl IndexMut<usize> for Arr {
    fn index_mut(&mut self, index: usize) -> &mut i32 {
        if index == 0 { &mut self.inner.first_val } else { &mut self.inner.second_val }
    }
}

#[inline(never)]
fn push_like(arr: &mut Arr) -> i32 {
    let a = arr.first();
    arr.bump_second();
    arr[0] = a + 1;
    arr[0] + arr[1]
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let mut arr = Arr { inner: Inner { first_val: 1, second_val: 0 } };
    push_like(&mut arr)
}
";

    let f = fixture(text);
    let b = builder();
    let main_key = fn_named(&f, "main");
    let names = reader(&f);
    let checking = Maker::new(names, Some(main_key), &b, alloc());
    let typing = FromRecord::rechecked(names, Some(main_key), alloc()).expect("rechecked double");
    let reading = Maker::typed(names, Some(main_key), typing, &b, alloc());
    let mut twin = Twin::new(checking, reading, alloc());
    let mut store = MemoryStore::new_in(alloc());
    let (_, counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut twin, alloc())
        .unwrap_or_else(|e| panic!("cold typed-record deref/index walk failed: {e}; log={:?}", logged(names.records)));
    assert!(logged(names.records).is_empty(), "records log must be empty: {:?}", logged(names.records));
    assert!(counts.made > 0, "expected makes in walk: {counts}");
    assert_eq!(twin.compared, counts.make_calls(), "every entry must match byte-for-byte");
    assert_eq!(
        twin.reading.program().expect("reading program").counts().checked,
        0,
        "cold reading maker must not run check_body"
    );
    assert_eq!(run_whole(text), 3);
}

/// Regression for cold cached-`Typed` lazy runs of trait-impl methods (`Adts::track_caller`):
/// when a trait-impl method is loaded from a cached `Typed` record (so `check_body` never ran),
/// `Want::MemberFn` -> `Want::Impl` populates `store.impls[container]` with `imp.trait_ = Some(t)`,
/// so `LazyProgram::row` must also ensure `Want::Members(t)` so `seam_rules::track_caller` can
/// look up the trait's declared method both when the trait method is NOT `#[track_caller]`
/// (Case A, e.g. `<impl SpecFromIterNested for Vec>::from_iter`) and when it IS `#[track_caller]`
/// on the trait declaration only (Case B, inherited without repeating the attribute on the impl).
struct OnlyEntry<'s, 'a> {
    seed: &'s MemoryStore<'a>,
    keep: blaze_ladder::code_records::CodeKey,
    extra: MemoryStore<'a>,
}

impl blaze_ladder::code_records::CodeStore for OnlyEntry<'_, '_> {
    fn get(&self, key: blaze_ladder::code_records::CodeKey) -> Result<Option<&[u8]>, blaze_ladder::code_records::StoreError> {
        if key == self.keep {
            return self.seed.get(key);
        }
        self.extra.get(key)
    }
    fn put(&mut self, class: blaze_ladder::code_records::CodeClass, key: blaze_ladder::code_records::CodeKey, bytes: &[u8]) -> Result<(), blaze_ladder::code_records::StoreError> {
        self.extra.put(class, key, bytes)
    }
    fn pointed(&self, key: blaze_ladder::code_records::CodeKey) -> Result<Option<blaze_ladder::code_records::CodeKey>, blaze_ladder::code_records::StoreError> {
        if let Some(target) = self.seed.pointed(key)?
            && target == self.keep
        {
            return Ok(Some(target));
        }
        self.extra.pointed(key)
    }
    fn point(&mut self, class: blaze_ladder::code_records::CodeClass, key: blaze_ladder::code_records::CodeKey, content: blaze_ladder::code_records::CodeKey) -> Result<(), blaze_ladder::code_records::StoreError> {
        self.extra.point(class, key, content)
    }
}

#[test]
fn cold_typed_record_trait_impl_method_track_caller_and_inheritance() {
    use blaze_ladder::run::make_one::{FromRecord, Twin};

    let text = "#![feature(no_core, lang_items, intrinsics, rustc_attrs)]
#![no_core]
#![no_main]
#![allow(internal_features)]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for u32 {}

#[lang = \"panic_location\"]
struct Location<'a> {
    file: &'a str,
    line: u32,
    col: u32,
}

#[rustc_intrinsic]
const fn caller_location() -> &'static Location<'static>;

#[track_caller]
#[inline(never)]
fn here() -> u32 {
    caller_location().line
}

struct Boxed;

trait PlainTrait {
    fn call_plain(&self) -> u32;
}

impl PlainTrait for Boxed {
    #[inline(never)]
    fn call_plain(&self) -> u32 {
        here() // PLAIN_CALL_LINE
    }
}

trait TrackedTrait {
    #[track_caller]
    fn call_tracked(&self) -> u32;
}

impl TrackedTrait for Boxed {
    #[inline(never)]
    fn call_tracked(&self) -> u32 {
        here() // TRACKED_INNER_LINE
    }
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let b = Boxed;
    let a = <Boxed as PlainTrait>::call_plain(&b);
    let c = <Boxed as TrackedTrait>::call_tracked(&b); // TRACKED_OUTER_LINE
    if a == 39 && c == 59 { 3 } else { 1 }
}
";

    let plain_line = text.lines().position(|l| l.contains("PLAIN_CALL_LINE")).expect("plain line") + 1;
    let tracked_outer_line = text.lines().position(|l| l.contains("TRACKED_OUTER_LINE")).expect("tracked line") + 1;
    assert_eq!(plain_line, 39, "update fixture line numbers if lines shift");
    assert_eq!(tracked_outer_line, 59, "update fixture line numbers if lines shift");

    let f = fixture(text);
    let b = builder();
    let main_key = fn_named(&f, "main");
    let names = reader(&f);
    let checking = Maker::new(names, Some(main_key), &b, alloc());
    let typing = FromRecord::rechecked(names, Some(main_key), alloc()).expect("rechecked double");
    let reading = Maker::typed(names, Some(main_key), typing, &b, alloc());
    let mut twin = Twin::new(checking, reading, alloc());
    let mut store = MemoryStore::new_in(alloc());
    let (walk, counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut twin, alloc())
        .unwrap_or_else(|e| panic!("cold typed-record trait impl track_caller walk failed: {e}; log={:?}", logged(names.records)));
    assert!(logged(names.records).is_empty(), "records log must be empty: {:?}", logged(names.records));
    assert!(counts.made > 0, "expected makes in walk: {counts}");
    assert_eq!(twin.compared, counts.make_calls(), "every entry must match byte-for-byte");
    assert_eq!(
        twin.reading.program().expect("reading program").counts().checked,
        0,
        "cold reading maker must not run check_body"
    );

    // 2. Truly cold trait-impl method entry (matching a warm CodeRecords hit on `main` and a cold
    // miss on the trait-impl methods, like `<impl SpecFromIterNested for Vec>::from_iter`): seed a
    // fresh `MemoryStore` with ONLY `main`'s code entry so the fresh `Maker::typed` never touches
    // `PlainTrait` or `TrackedTrait` while building `main`, and must build `call_plain` and
    // `call_tracked` directly from cached `Typed` records.
    let main_row = (0..walk.len()).find(|&r| walk.tabled(r) == main_key).expect("main row");
    let main_code_key = walk.key(main_row).expect("main code key");
    let mut main_only_store = OnlyEntry { seed: &store, keep: main_code_key, extra: MemoryStore::new_in(alloc()) };
    let names2 = reader(&f);
    let checking2 = Maker::new(names2, Some(main_key), &b, alloc());
    let typing2 = FromRecord::rechecked(names2, Some(main_key), alloc()).expect("rechecked double 2");
    let reading2 = Maker::typed(names2, Some(main_key), typing2, &b, alloc());
    let mut twin2 = Twin::new(checking2, reading2, alloc());
    let (_, counts2) = walk_records(main_key, &EveryItem, &mut main_only_store, &b, &producer(), &mut twin2, alloc())
        .unwrap_or_else(|e| panic!("warm-main cold-impl track_caller walk failed: {e}; log={:?}", logged(names2.records)));
    assert!(logged(names2.records).is_empty(), "records log must be empty: {:?}", logged(names2.records));
    assert!(counts2.found >= 1, "expected cached hit on main: {counts2}");
    assert!(counts2.made >= 2, "expected cold makes for call_plain and call_tracked: {counts2}");
    assert_eq!(twin2.compared, counts2.make_calls(), "every cold impl entry must match byte-for-byte");
    assert_eq!(
        twin2.reading.program().expect("reading2 program").counts().checked,
        0,
        "cold reading maker 2 must not run check_body"
    );
    assert_eq!(run_whole(text), 3);
}

/// Regression for cold cached-`Typed` lazy runs of generic fns reading a trait's associated
/// constant (`T::INFINITY`, e.g. `core::num::imp::traits::Float::INFINITY` in `parse_inf_nan`):
/// on a cold cached-`Typed` run `store.trait_defs` does not hold the trait yet when `const_at`
/// evaluates the associated const, so `consts.rs` must recognize trait containers via `NamesSource`
/// too and select the impl's associated constant (both for required associated constants with no
/// default body and for defaulted associated constants overridden by an impl).
#[test]
fn cold_typed_record_trait_associated_const_required_and_overridden() {
    use blaze_ladder::run::make_one::{FromRecord, Twin};

    let text = "#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

trait MyFloat {
    const INFINITY: i32;
}

trait WithDefault {
    const VAL: i32 = 1;
}

struct MarkerA;
struct MarkerB;

impl MyFloat for MarkerA {
    const INFINITY: i32 = 1;
}

impl WithDefault for MarkerA {
    const VAL: i32 = 2;
}

impl WithDefault for MarkerB {}

#[inline(never)]
fn read_req<T: MyFloat>() -> i32 {
    T::INFINITY
}

#[inline(never)]
fn read_def<T: WithDefault>() -> i32 {
    T::VAL
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    if read_def::<MarkerB>() == 1 {
        read_req::<MarkerA>() + read_def::<MarkerA>()
    } else {
        0
    }
}
";

    let f = fixture(text);
    let b = builder();
    let main_key = fn_named(&f, "main");
    let names = reader(&f);
    let checking = Maker::new(names, Some(main_key), &b, alloc());
    let typing = FromRecord::rechecked(names, Some(main_key), alloc()).expect("rechecked double");
    let reading = Maker::typed(names, Some(main_key), typing, &b, alloc());
    let mut twin = Twin::new(checking, reading, alloc());
    let mut store = MemoryStore::new_in(alloc());
    let (_, counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut twin, alloc())
        .unwrap_or_else(|e| panic!("cold typed-record trait assoc const walk failed: {e}; log={:?}", logged(names.records)));
    assert!(logged(names.records).is_empty(), "records log must be empty: {:?}", logged(names.records));
    assert!(counts.made > 0, "expected makes in walk: {counts}");
    assert_eq!(twin.compared, counts.make_calls(), "every entry must match byte-for-byte");
    assert_eq!(
        twin.reading.program().expect("reading program").counts().checked,
        0,
        "cold reading maker must not run check_body"
    );
    assert_eq!(run_whole(text), 3);
}

/// Regression for cold cached-`Typed` lazy runs where const evaluation reifies a trait method
/// function pointer (`T::fmt` / `Debug::fmt` inside `const { ... }` or a `const fn`, e.g.
/// `core::fmt::rt::Argument::new_debug::<&u32>`): on a cold cached-`Typed` run `callee_row`
/// loads `Want::Members(trait_)` (populating `store.fns` and `keys.origin`) without loading
/// `Want::Head(trait_)` (`store.trait_defs`), so `ConstsWorld::trait_fn` must recognize trait
/// containers via `NamesSource` just like `trait_const` instead of returning the unresolved
/// bodiless trait method.
#[test]
fn cold_typed_record_trait_fn_reified_in_const() {
    use blaze_ladder::run::make_one::{FromRecord, Twin};

    let text = "#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for i32 {}
impl<T> Copy for &T {}

trait Show {
    fn show(&self) -> i32;
}

impl Show for i32 {
    fn show(&self) -> i32 {
        *self
    }
}

impl<T: Show> Show for &T {
    fn show(&self) -> i32 {
        (**self).show()
    }
}

const fn reify_show<T: Show>() -> fn(&T) -> i32 {
    T::show
}

#[inline(never)]
fn call_const_reify<T: Show>(x: &T) -> i32 {
    let f: fn(&T) -> i32 = const { reify_show::<T>() };
    let g: fn(&T) -> i32 = const { T::show as fn(&T) -> i32 };
    f(x) + g(x)
}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    let v: i32 = 21;
    let r: &i32 = &v;
    call_const_reify::<&i32>(&r)
}
";

    let f = fixture(text);
    let b = builder();
    let main_key = fn_named(&f, "main");
    let names = reader(&f);
    let checking = Maker::new(names, Some(main_key), &b, alloc());
    let typing = FromRecord::rechecked(names, Some(main_key), alloc()).expect("rechecked double");
    let reading = Maker::typed(names, Some(main_key), typing, &b, alloc());
    let mut twin = Twin::new(checking, reading, alloc());
    let mut store = MemoryStore::new_in(alloc());
    let (_, counts) = walk_records(main_key, &EveryItem, &mut store, &b, &producer(), &mut twin, alloc())
        .unwrap_or_else(|e| panic!("cold typed-record trait fn reified in const walk failed: {e}; log={:?}", logged(names.records)));
    assert!(logged(names.records).is_empty(), "records log must be empty: {:?}", logged(names.records));
    assert!(counts.made > 0, "expected makes in walk: {counts}");
    assert_eq!(twin.compared, counts.make_calls(), "every entry must match byte-for-byte");
    assert_eq!(
        twin.reading.program().expect("reading program").counts().checked,
        0,
        "cold reading maker must not run check_body"
    );
    assert_eq!(run_whole(text), 42);
}

/// End-to-end native execution regression for `#[linkage = "extern_weak"]` statics (P0 #2 odd-PC
/// `SIGBUS` in Linux `std::sys::thread_local::destructors::linux_like::register` when calling
/// `__cxa_thread_atexit_impl`):
/// - A resolved `extern_weak` `Option<extern "C" fn(...)>` (`strlen`) must evaluate directly to
///   the function's address and call it without dereferencing its machine-code prologue bytes.
/// - An unresolved `extern_weak` `Option<extern "C" fn(...)>` or `*mut u8` must evaluate to
///   `None` / null without dereferencing address `0x0` (`SIGSEGV`).
/// - Reading a resolved `extern_weak` `*const u8` directly and through `*(&raw const ...)` must
///   yield the exact same non-null symbol address.
#[test]
fn extern_weak_static_runs_resolved_and_unresolved_without_dereferencing_symbol() {
    let text = "#![feature(no_core, lang_items, linkage)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for u8 {}
impl Copy for i32 {}
impl Copy for usize {}
impl<T> Copy for *const T {}
impl<T> Copy for *mut T {}
impl Copy for unsafe extern \"C\" fn(*const u8) -> usize {}
impl Copy for unsafe extern \"C\" fn() -> i32 {}

enum Opt<T> {
    None,
    Some(T),
}

impl<T: Copy> Copy for Opt<T> {}

#[unsafe(no_mangle)]
pub extern \"C-unwind\" fn main() -> i32 {
    unsafe extern \"C\" {
        #[linkage = \"extern_weak\"]
        static strlen: Opt<unsafe extern \"C\" fn(*const u8) -> usize>;
        #[linkage = \"extern_weak\"]
        #[link_name = \"strlen\"]
        static strlen_ptr: *const u8;
        #[linkage = \"extern_weak\"]
        static __blaze_nonexistent_weak_fn_22b: Opt<unsafe extern \"C\" fn() -> i32>;
        #[linkage = \"extern_weak\"]
        static __blaze_nonexistent_weak_ptr_22b: *mut u8;
    }

    let hello: [u8; 6] = [b'h', b'e', b'l', b'l', b'o', 0];
    let len_part = match unsafe { strlen } {
        Opt::Some(f) => unsafe { f(&raw const hello[0]) as i32 },
        Opt::None => 99,
    };
    let missing_fn_part = match unsafe { __blaze_nonexistent_weak_fn_22b } {
        Opt::None => 10,
        Opt::Some(_) => 99,
    };
    let missing_ptr_part = if (unsafe { __blaze_nonexistent_weak_ptr_22b } as usize) == 0 {
        20
    } else {
        99
    };
    let a = unsafe { strlen_ptr } as usize;
    let b = unsafe { *(&raw const strlen_ptr) } as usize;
    let addr_part = if a != 0 && a == b { 7 } else { 99 };
    len_part + missing_fn_part + missing_ptr_part + addr_part
}
";
    assert_eq!(run_whole(text), 42);
}
