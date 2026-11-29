//! Wave 3A end-to-end tests: real `#![no_core]` Rust programs compiled through `blaze-ladder`'s
//! front-end, `Walk`, and `Maker` directly into `wasm64` (`memory64`) `.wasm` binaries via
//! `blaze_ladder::run::make_one::wasm64::compile_walk_to_wasm64`, validated with
//! `blaze_export::wasm64::check_wasm64`.

use std::collections::HashMap;

use blaze_emit::{Isa, Os};
use blaze_export::wasm64::{Wasm64Opts, check_wasm64};
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_ids::Hasher;
use blaze_ids::producer::{CodeBuilder, ProducerId, Producers};
use blaze_ladder::body_ids::{BodyId, BodyIds, Grant, Read};
use blaze_ladder::code_records::{Builder, MemoryStore, Settings, TierName};
use blaze_ladder::crates::{Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::keys::checker_of;
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::run::OverflowChecks;
use blaze_ladder::run::make_one::wasm64::{
    Wasm64BuildOpts, compile_items_to_wasm64, compile_walk_to_wasm64, default_wasm64_import,
    fn_symbol_of_item,
};
use blaze_ladder::run::make_one::{Maker, NamesRecords, SecondCheck, walk_records};
use blaze_ladder::run::special::MakerStart;
use blaze_ladder::symbols::static_symbol;
use blaze_own::{AVec, Alloc, Vec as OwnVec};
use blaze_scope::resolve::aligned;
use blaze_scope::{items_record, names_record};
use blaze_surface::ItemKind;
use blaze_toolchain::ToolchainId;
use blaze_typeck::ItemKey;

const DIR: &str = "/wasm64_e2e/";
const ROOT: &str = "/wasm64_e2e/src/main.rs";
const LANG_CRATES: [usize; 1] = [0];
const READS: [Read; 1] = [Read { fact: [3; 32], digest: [4; 32] }];

/// Test-only grant proving every walked item in these synthetic fixtures may be compiled to LIR.
#[derive(Clone, Copy)]
struct TestGrant;

impl Grant for TestGrant {}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn leak(s: &str) -> &'static str {
    Box::leak(s.to_string().into_boxed_str())
}

fn producer() -> ProducerId<CodeBuilder> {
    Producers::for_tests(b"wasm64 rust e2e").get::<CodeBuilder>()
}

fn builder() -> Builder {
    Builder {
        isa: Isa { lse: true, os: Os::MacOs },
        tier: TierName::Reference,
        settings: Settings::baseline(OverflowChecks::Off, blaze_build::Panic::Unwind),
        toolchain: ToolchainId([7; 32]),
        producer: producer(),
        edition: edition::PackageEdition::of_manifest("2024").expect("2024 is an edition"),
    }
}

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

    fn file(
        &self,
        krate: usize,
        path: blaze_scope::package_path::PackagePath<'_>,
    ) -> Option<&'static str> {
        self.files.get(krate)?.get(path.as_str()).copied()
    }

    fn expansion(&self, krate: usize, call: LibKey) -> Option<LoadedExpansion<'static>> {
        let text = self.expansions.get(krate)?.get(&call).copied()?;
        let origins = self.origins.get(krate).and_then(|m| m.get(&call)).copied().map(|bytes| {
            if bytes.is_empty() {
                (&[][..], &[][..])
            } else {
                blaze_scope::expansion_origins::split(bytes).expect("expansion origins")
            }
        });
        Some(LoadedExpansion { text, origins })
    }
}

fn made_origins(
    call: LibKey,
    origins: &Result<&[u8], blaze_scope::expansion_origins::OriginsError>,
) -> &'static [u8] {
    use blaze_scope::expansion_origins::OriginsError;
    match origins {
        Ok(bytes) => Box::leak(bytes.to_vec().into_boxed_slice()),
        Err(OriginsError::Rewritten { .. } | OriginsError::Unplaced { .. }) => &[],
        Err(e) => panic!("origins of expansion {call:x}: {e:?}"),
    }
}

struct Fixture {
    kept: Kept,
    keys: &'static [CrateItemKey],
    crate_names: &'static [&'static str],
}

fn fixture(text: &str) -> Fixture {
    let a = alloc();
    let edition = edition::PackageEdition::of_manifest("2024").expect("2024 is an edition");
    let files = vec![(String::from(ROOT), String::from(text))];
    let user = UserCrate {
        name: "wasm64_e2e",
        dir: DIR,
        root: ROOT,
        files: &files,
        edition,
        panic: blaze_build::Panic::Unwind,
    };
    let tc = Toolchain::none(a);
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
    let crates = inputs.crates();
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let crate_names: &'static [&'static str] =
        Vec::leak(crates.iter().map(|c| leak(c.name)).collect());
    let names = inputs
        .resolve(&crates, blaze_own::testing::bump())
        .unwrap_or_else(|e| panic!("resolve: {e}"));
    let mut kept = Kept::default();
    for c in names.crates().iter() {
        kept.names.push(aligned(
            &names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("names record: {e:?}")),
            blaze_own::testing::bump(),
        ));
        kept.items.push(aligned(
            &items_record::encode_with(c, &names, a)
                .unwrap_or_else(|e| panic!("items record: {e:?}")),
            blaze_own::testing::bump(),
        ));
        kept.files
            .push(c.files.iter().map(|f| (f.package.as_str().to_string(), leak(f.text))).collect());
        kept.expansions.push(
            c.expansions
                .iter()
                .filter_map(|(call, e)| e.made.map(|m| (*call, leak(m.text))))
                .collect(),
        );
        kept.origins.push(
            c.expansions
                .iter()
                .filter_map(|(call, e)| {
                    e.made.as_ref().map(|m| (*call, made_origins(*call, &m.origins)))
                })
                .collect(),
        );
    }
    Fixture { kept, keys, crate_names }
}

fn reader(f: &Fixture) -> NamesRecords<'static> {
    let a = alloc();
    let bump = blaze_own::testing::bump();
    let frame: &'static blaze_mem::Frame =
        bump.alloc_val(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("reader frame"));
    let log: &'static Log<'static> = bump.alloc_val(Log::new(f.crate_names, a));
    let load: &'static Kept = bump.alloc_val(f.kept.clone());
    let records: &'static Records<'static> = bump.alloc_val(Records::new(f.keys, load, log, frame, a));
    NamesRecords { records, frame, lang_crates: &LANG_CRATES, body_sources: None }
}

fn item_named(f: &Fixture, kind: ItemKind, name: &str) -> ItemKey {
    let records = reader(f).records;
    let mut found = None;
    assert!(
        records.each_item(0, &mut |key, _| {
            if found.is_none()
                && records.kind_of_item(key) == Some(kind)
                && records.name_of(key) == Some(name)
            {
                found = Some(checker_of(key));
            }
        }),
        "items record should list items"
    );
    found.unwrap_or_else(|| panic!("no item `{name}` of kind {kind:?}"))
}

struct EveryItem;

impl BodyIds for EveryItem {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        Some(BodyId {
            key: Hasher::new("wasm64 e2e item").part(&item.0.to_le_bytes()[..]).finish(),
            reads: &READS,
        })
    }

    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        (*fact == READS[0].fact).then_some(READS[0].digest)
    }

    fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
        Some(Read { fact: [8; 32], digest: [9; 32] })
    }
}

const RUST_WASM64_PROGRAM: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for bool {}
impl Copy for u8 {}
impl Copy for i32 {}
impl Copy for usize {}
impl<T> Copy for *const T {}
impl<T> Copy for *mut T {}

unsafe extern "C" {
    fn fd_write(fd: i32, iovs: *const u8, iovs_len: usize, nwritten: *mut usize) -> i32;
    fn proc_exit(code: i32);
}

static MSG: [u8; 6] = *b"hello\n";

struct Pair {
    a: i32,
    b: i32,
}

fn pick<T>(cond: bool, x: T, y: T) -> T {
    if cond { x } else { y }
}

fn sum_loop(n: i32) -> i32 {
    let mut i = 0;
    let mut acc = 0;
    while i < n {
        acc = acc + i;
        i = i + 1;
    }
    acc
}

fn add_one(x: i32) -> i32 {
    x + 1
}

fn apply(f: fn(i32) -> i32, x: i32) -> i32 {
    f(x)
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    let p = Pair { a: sum_loop(5), b: apply(add_one, 10) };
    let chosen: i32 = pick(true, p.a, p.b);
    let ptr: *const u8 = &MSG as *const [u8; 6] as *const u8;
    let first_byte: u8 = unsafe { *ptr };
    let byte: u8 = pick(false, first_byte, 42u8);
    let mut nwritten: usize = 0;
    let _rc = unsafe { fd_write(1, ptr, 6, &mut nwritten as *mut usize) };
    let res = chosen + byte as i32;
    unsafe { proc_exit(res) };
    res
}
"#;

#[test]
fn real_rust_program_compiles_to_valid_wasm64() {
    let f = fixture(RUST_WASM64_PROGRAM);
    let entry = item_named(&f, ItemKind::Function, "main");
    let b = builder();
    let mut store = MemoryStore::new_in(alloc());
    let mut walk_maker = Maker::new(reader(&f), Some(entry), &b, alloc());
    let (walk, _counts) = walk_records(entry, &EveryItem, &mut store, &b, &producer(), &mut walk_maker, alloc())
        .unwrap_or_else(|e| panic!("walk_records failed: {e}"));

    let main_sym = walk.symbol(0);
    let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&f),
        Some(entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );

    let opts = Wasm64BuildOpts {
        module_name: "rust_wasm64_e2e",
        start_symbol: Some(main_sym),
        exports: &[(main_sym, "main")],
        export_globals: &[],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };

    let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let built = compile_walk_to_wasm64(
        &walk,
        |_| Some(TestGrant),
        &mut wasm_maker,
        &opts,
        default_wasm64_import,
        &mut wasm,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("compile_walk_to_wasm64 failed: {e}"));

    assert!(built.func_count >= 5, "expected >= 5 funcs, got {}", built.func_count);
    assert!(built.static_count >= 1, "expected >= 1 static, got {}", built.static_count);
    assert_eq!(built.import_count, 2, "expected 2 WASI imports (fd_write, proc_exit)");

    let checked = check_wasm64(wasm.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected emitted wasm: {e}"));
    assert!(checked.memory64, "module must be memory64");
    assert!(!checked.has_blaze_host_v1, "blaze_host_v1 was disabled");
    assert_eq!(checked.import_count, 2, "expected 2 imports in binary");
    assert!(checked.func_count >= 5, "expected >= 5 funcs in binary, got {}", checked.func_count);
    assert!(checked.has_memory_export, "must export memory");
    assert!(checked.has_start_export, "must synthesize and export _start");
    assert!(checked.table_size >= 2, "fn pointer add_one must populate indirect table");
    assert!(checked.elem_count >= 1, "indirect table must have at least 1 element");
    assert!(checked.data_segments >= 1, "MSG static must emit at least 1 data segment");
}

const STATIC_FN_PTR_PROGRAM: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for i32 {}
impl Copy for fn(i32) -> i32 {}

fn double_it(x: i32) -> i32 {
    x + x
}

static DISPATCH: fn(i32) -> i32 = double_it;

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    let f = DISPATCH;
    f(21)
}
"#;

#[test]
fn static_fn_pointer_relocation_and_determinism() {
    let f = fixture(STATIC_FN_PTR_PROGRAM);
    let entry = item_named(&f, ItemKind::Function, "main");
    let dispatch_item = item_named(&f, ItemKind::Static, "DISPATCH");
    let dispatch_sym = static_symbol(dispatch_item);
    let b = builder();
    let mut store = MemoryStore::new_in(alloc());
    let mut walk_maker = Maker::new(reader(&f), Some(entry), &b, alloc());
    let (walk, _counts) = walk_records(entry, &EveryItem, &mut store, &b, &producer(), &mut walk_maker, alloc())
        .unwrap_or_else(|e| panic!("walk_records failed: {e}"));

    let main_sym = walk.symbol(0);
    let opts = Wasm64BuildOpts {
        module_name: "static_fn_ptr_e2e",
        start_symbol: Some(main_sym),
        exports: &[(main_sym, "main")],
        export_globals: &[("dispatch_addr", dispatch_sym)],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };

    let compile_once = || {
        let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
            reader(&f),
            Some(entry),
            MakerStart::ByRule,
            SecondCheck,
            &b,
            None,
            alloc(),
        );
        let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
        let built = compile_walk_to_wasm64(
            &walk,
            |_| Some(TestGrant),
            &mut wasm_maker,
            &opts,
            default_wasm64_import,
            &mut wasm,
            alloc(),
        )
        .unwrap_or_else(|e| panic!("compile_walk_to_wasm64 failed: {e}"));
        (built, wasm)
    };

    let (built_a, wasm_a) = compile_once();
    let (built_b, wasm_b) = compile_once();

    assert_eq!(wasm_a.as_slice(), wasm_b.as_slice(), "wasm64 emission must be byte-for-byte deterministic");
    assert_eq!(built_a.exported, built_b.exported);
    assert_eq!(built_a.import_count, 0);
    assert!(built_a.static_count >= 1, "DISPATCH static must be emitted");
    assert!(built_a.func_count >= 3, "expected main, double_it, and _start");

    let checked = check_wasm64(wasm_a.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected static fn ptr module: {e}"));
    assert!(checked.memory64);
    assert!(!checked.has_blaze_host_v1);
    assert_eq!(checked.import_count, 0);
    assert!(checked.has_start_export);
    assert!(checked.has_memory_export);
    assert!(checked.table_size >= 2, "static fn ptr relocation must intern double_it into table 0");
    assert!(checked.elem_count >= 1);
    assert!(checked.data_segments >= 1);
    // 3 built-in globals ($__stack_pointer, $__heap_base, blaze_ring_abi_version) + dispatch_addr
    assert!(checked.global_count >= 4, "expected exported dispatch_addr global, got {}", checked.global_count);
}

const EXTERN_WEAK_MISSING_PROGRAM: &str = r#"
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for i32 {}
impl Copy for u8 {}
impl Copy for usize {}
impl<T> Copy for *const T {}

unsafe extern "C" {
    #[linkage = "extern_weak"]
    static MISSING_WEAK_SYM: u8;
}

static WEAK_HOLDER: *const u8 = unsafe { &MISSING_WEAK_SYM as *const u8 };

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    let direct = unsafe { &MISSING_WEAK_SYM as *const u8 as usize };
    let via_static = WEAK_HOLDER as usize;
    if direct == 0 && via_static == 0 { 0 } else { 1 }
}
"#;

const EXTERN_STRONG_MISSING_PROGRAM: &str = r#"
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for i32 {}
impl Copy for u8 {}
impl Copy for usize {}
impl<T> Copy for *const T {}

unsafe extern "C" {
    static MISSING_STRONG_SYM: u8;
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    unsafe { &MISSING_STRONG_SYM as *const u8 as usize as i32 }
}
"#;

#[test]
fn extern_weak_missing_static_resolves_to_zero_while_strong_fails() {
    let b = builder();

    // Missing `#[linkage = "extern_weak"]` static (both direct and via static datum) compiles
    // cleanly to a valid Wasm64 module with null address 0.
    let weak_f = fixture(EXTERN_WEAK_MISSING_PROGRAM);
    let weak_entry = item_named(&weak_f, ItemKind::Function, "main");
    let mut weak_store = MemoryStore::new_in(alloc());
    let mut weak_walk_maker = Maker::new(reader(&weak_f), Some(weak_entry), &b, alloc());
    let (weak_walk, _) = walk_records(
        weak_entry,
        &EveryItem,
        &mut weak_store,
        &b,
        &producer(),
        &mut weak_walk_maker,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("walk_records failed for extern_weak: {e}"));
    let weak_main_sym = weak_walk.symbol(0);
    let weak_opts = Wasm64BuildOpts {
        module_name: "extern_weak_missing",
        start_symbol: Some(weak_main_sym),
        exports: &[(weak_main_sym, "main")],
        export_globals: &[],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };
    let mut weak_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&weak_f),
        Some(weak_entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let built = compile_walk_to_wasm64(
        &weak_walk,
        |_| Some(TestGrant),
        &mut weak_maker,
        &weak_opts,
        default_wasm64_import,
        &mut wasm,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("compile_walk_to_wasm64 failed for missing extern_weak: {e}"));
    assert_eq!(built.import_count, 0);
    let checked = check_wasm64(wasm.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected extern_weak module: {e}"));
    assert!(checked.memory64);
    assert_eq!(checked.import_count, 0);
    assert_eq!(checked.elem_count, 0, "absent weak static must resolve to null, not intern a table entry");

    // Control: missing strong `extern "C"` static still fails with UnresolvedImport.
    let strong_f = fixture(EXTERN_STRONG_MISSING_PROGRAM);
    let strong_entry = item_named(&strong_f, ItemKind::Function, "main");
    let mut strong_store = MemoryStore::new_in(alloc());
    let mut strong_walk_maker = Maker::new(reader(&strong_f), Some(strong_entry), &b, alloc());
    let (strong_walk, _) = walk_records(
        strong_entry,
        &EveryItem,
        &mut strong_store,
        &b,
        &producer(),
        &mut strong_walk_maker,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("walk_records failed for extern strong: {e}"));
    let strong_main_sym = strong_walk.symbol(0);
    let strong_opts = Wasm64BuildOpts {
        module_name: "extern_strong_missing",
        start_symbol: Some(strong_main_sym),
        exports: &[(strong_main_sym, "main")],
        export_globals: &[],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };
    let mut strong_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&strong_f),
        Some(strong_entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let mut strong_wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let err = compile_walk_to_wasm64(
        &strong_walk,
        |_| Some(TestGrant),
        &mut strong_maker,
        &strong_opts,
        default_wasm64_import,
        &mut strong_wasm,
        alloc(),
    )
    .expect_err("missing strong extern static must fail in wasm64");
    assert!(
        err.to_string().contains("MISSING_STRONG_SYM"),
        "expected unresolved error naming MISSING_STRONG_SYM, got: {err}",
    );
}

const EXTERN_WEAK_PRESENT_FN_PROGRAM: &str = r#"
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for i32 {}
impl Copy for u8 {}
impl Copy for usize {}
impl<T> Copy for *const T {}

mod defs {
    #[unsafe(no_mangle)]
    pub extern "C" fn present_hook() -> i32 {
        7
    }

    #[unsafe(export_name = "aliased_hook")]
    pub extern "C" fn internal_hook() -> i32 {
        9
    }
}

unsafe extern "C" {
    #[linkage = "extern_weak"]
    static present_hook: u8;

    #[linkage = "extern_weak"]
    static aliased_hook: u8;

    #[linkage = "extern_weak"]
    static absent_hook: u8;
}

static PRESENT_HOLDER: *const u8 = unsafe { &present_hook as *const u8 };
static ALIASED_HOLDER: *const u8 = unsafe { &aliased_hook as *const u8 };
static ABSENT_HOLDER: *const u8 = unsafe { &absent_hook as *const u8 };

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    let direct_present = unsafe { &present_hook as *const u8 as usize };
    let direct_aliased = unsafe { &aliased_hook as *const u8 as usize };
    let direct_absent = unsafe { &absent_hook as *const u8 as usize };
    let static_present = PRESENT_HOLDER as usize;
    let static_aliased = ALIASED_HOLDER as usize;
    let static_absent = ABSENT_HOLDER as usize;
    if direct_present != 0
        && direct_present == static_present
        && direct_aliased != 0
        && direct_aliased == static_aliased
        && direct_present != direct_aliased
        && direct_absent == 0
        && static_absent == 0
    {
        0
    } else {
        1
    }
}
"#;

const EXTERN_WEAK_FOREIGN_FN_PROGRAM: &str = r#"
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for i32 {}

unsafe extern "C" {
    #[linkage = "extern_weak"]
    fn forbidden_weak_fn() -> i32;
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    unsafe { forbidden_weak_fn() }
}
"#;

#[test]
fn extern_weak_static_resolves_present_rust_fn_export_and_refuses_weak_foreign_fn() {
    let b = builder();

    // 1. Present Rust `#[no_mangle]` and `#[export_name]` functions referenced via `extern_weak`
    //    statics (both directly in code and via static datums) resolve to non-null indirect table
    //    slots, while an absent weak static resolves to null (0).
    let f = fixture(EXTERN_WEAK_PRESENT_FN_PROGRAM);
    let entry = item_named(&f, ItemKind::Function, "main");
    let mut store = MemoryStore::new_in(alloc());
    let mut walk_maker = Maker::new(reader(&f), Some(entry), &b, alloc());
    let (walk, _) = walk_records(
        entry,
        &EveryItem,
        &mut store,
        &b,
        &producer(),
        &mut walk_maker,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("walk_records failed for present extern_weak fn: {e}"));
    let main_sym = walk.symbol(0);
    let opts = Wasm64BuildOpts {
        module_name: "extern_weak_present_fn",
        start_symbol: Some(main_sym),
        exports: &[(main_sym, "main")],
        export_globals: &[],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };
    let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&f),
        Some(entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let built = compile_walk_to_wasm64(
        &walk,
        |_| Some(TestGrant),
        &mut wasm_maker,
        &opts,
        default_wasm64_import,
        &mut wasm,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("compile_walk_to_wasm64 failed for present extern_weak fn: {e}"));
    assert_eq!(built.import_count, 0);
    assert!(
        built.func_count >= 4,
        "expected main, _start, present_hook, and internal_hook, got {}",
        built.func_count,
    );
    let checked = check_wasm64(wasm.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected extern_weak present fn module: {e}"));
    assert!(checked.memory64);
    assert_eq!(checked.import_count, 0);
    assert!(
        checked.table_size >= 3 && checked.elem_count >= 1,
        "both present_hook and aliased_hook must intern non-null indirect table slots (got table_size={}, elem_count={})",
        checked.table_size,
        checked.elem_count,
    );

    // 2. `#[linkage = "extern_weak"]` on a foreign function (rather than a foreign static) must
    //    be refused instead of silently degrading to a strong `Callee::C` import.
    let bad_f = fixture(EXTERN_WEAK_FOREIGN_FN_PROGRAM);
    let bad_entry = item_named(&bad_f, ItemKind::Function, "main");
    let mut bad_store = MemoryStore::new_in(alloc());
    let mut bad_maker = Maker::new(reader(&bad_f), Some(bad_entry), &b, alloc());
    let err = walk_records(
        bad_entry,
        &EveryItem,
        &mut bad_store,
        &b,
        &producer(),
        &mut bad_maker,
        alloc(),
    )
    .err()
    .expect("`#[linkage = \"extern_weak\"]` on a foreign fn must be refused");
    assert!(
        err.to_string().contains("extern_weak"),
        "expected refusal mentioning extern_weak, got: {err}",
    );
}

const TRANSPARENT_NICHE_SCALAR_ABI_PROGRAM: &str = r#"#![feature(no_core, lang_items, rustc_attrs)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for () {}
impl Copy for bool {}
impl Copy for u8 {}
impl Copy for i32 {}
impl Copy for u32 {}
impl Copy for u64 {}
impl Copy for usize {}
impl<T> Copy for *const T {}
impl<T> Copy for &T {}

#[repr(transparent)]
#[rustc_layout_scalar_valid_range_start(1)]
struct NonZeroI32(i32);

struct PlainError(NonZeroI32);

enum Res<T, E> {
    Ok(T),
    Err(E),
}

enum Fieldless {
    A,
    B,
    C,
}

struct PlainRef(&'static u8);

enum Opt<T> {
    None,
    Some(T),
}

#[lang = "manually_drop"]
#[repr(transparent)]
struct ManuallyDrop<T> {
    value: T,
}

impl<T> ManuallyDrop<T> {
    #[inline(never)]
    fn new(value: T) -> ManuallyDrop<T> {
        ManuallyDrop { value }
    }

    #[inline(never)]
    fn into_inner(slot: ManuallyDrop<T>) -> T {
        slot.value
    }
}

#[repr(transparent)]
struct NestedWrap<T> {
    _zst: (),
    inner: ManuallyDrop<T>,
}

impl<T> NestedWrap<T> {
    #[inline(never)]
    fn new(value: T) -> NestedWrap<T> {
        NestedWrap { _zst: (), inner: ManuallyDrop::new(value) }
    }

    #[inline(never)]
    fn into_inner(self) -> T {
        ManuallyDrop::into_inner(self.inner)
    }
}

#[repr(transparent)]
enum TransparentEnum<T> {
    Only((), T),
}

impl<T> TransparentEnum<T> {
    #[inline(never)]
    fn new(value: T) -> TransparentEnum<T> {
        TransparentEnum::Only((), value)
    }

    #[inline(never)]
    fn into_inner(self) -> T {
        match self {
            TransparentEnum::Only((), v) => v,
        }
    }
}

#[repr(transparent)]
union MaybeUninit<T> {
    uninit: (),
    value: ManuallyDrop<T>,
}

impl<T> MaybeUninit<T> {
    #[inline(never)]
    fn new(val: T) -> MaybeUninit<T> {
        MaybeUninit { value: ManuallyDrop::new(val) }
    }

    #[inline(never)]
    unsafe fn assume_init(self) -> T {
        unsafe { ManuallyDrop::into_inner(self.value) }
    }
}

static BYTE: u8 = 7;

#[inline(never)]
fn roundtrip_res(v: Res<(), PlainError>) -> i32 {
    let mu = MaybeUninit::new(v);
    let out = unsafe { mu.assume_init() };
    let md = ManuallyDrop::new(out);
    let out2 = ManuallyDrop::into_inner(md);
    let nw = NestedWrap::new(out2);
    let out3 = nw.into_inner();
    let te = TransparentEnum::new(out3);
    match te.into_inner() {
        Res::Ok(()) => 1,
        Res::Err(e) => e.0.0,
    }
}

#[inline(never)]
fn roundtrip_opt_ref(v: Opt<PlainRef>) -> i32 {
    let mu = MaybeUninit::new(v);
    let out = unsafe { mu.assume_init() };
    let md = ManuallyDrop::new(out);
    match ManuallyDrop::into_inner(md) {
        Opt::None => 0,
        Opt::Some(r) => *r.0 as i32,
    }
}

#[inline(never)]
fn roundtrip_opt_fieldless(v: Opt<Fieldless>) -> i32 {
    let mu = MaybeUninit::new(v);
    let out = unsafe { mu.assume_init() };
    let md = ManuallyDrop::new(out);
    match ManuallyDrop::into_inner(md) {
        Opt::None => 0,
        Opt::Some(Fieldless::A) => 1,
        Opt::Some(Fieldless::B) => 2,
        Opt::Some(Fieldless::C) => 3,
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    let a = roundtrip_res(Res::Ok(()));
    let b = roundtrip_res(Res::Err(PlainError(unsafe { NonZeroI32(10) })));
    let c = roundtrip_opt_ref(Opt::Some(PlainRef(&BYTE)));
    let d = roundtrip_opt_fieldless(Opt::Some(Fieldless::B));
    let e = unsafe { MaybeUninit::new(42u32).assume_init() } as i32;
    let f = unsafe { MaybeUninit::new(9u64).assume_init() } as i32;
    a + b + c + d + e + f
}
"#;

#[test]
fn transparent_niche_scalar_abi_links_cleanly_through_poly_canon_and_wasm64() {
    let f = fixture(TRANSPARENT_NICHE_SCALAR_ABI_PROGRAM);
    let entry = item_named(&f, ItemKind::Function, "main");
    let b = builder();
    let mut store = MemoryStore::new_in(alloc());
    let mut walk_maker = Maker::new(reader(&f), Some(entry), &b, alloc());
    let (walk, _counts) = walk_records(
        entry,
        &EveryItem,
        &mut store,
        &b,
        &producer(),
        &mut walk_maker,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("walk_records failed for transparent niche scalar ABI: {e}"));

    assert!(
        walk_maker.poly_stats().canonicalized_calls > 0,
        "poly_canon must canonicalize ManuallyDrop/MaybeUninit calls for niche-scalar enums (got {:?})",
        walk_maker.poly_stats(),
    );

    let main_sym = walk.symbol(0);
    let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&f),
        Some(entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let opts = Wasm64BuildOpts {
        module_name: "transparent_niche_scalar_abi",
        start_symbol: Some(main_sym),
        exports: &[(main_sym, "main")],
        export_globals: &[],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };
    let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let built = compile_walk_to_wasm64(
        &walk,
        |_| Some(TestGrant),
        &mut wasm_maker,
        &opts,
        default_wasm64_import,
        &mut wasm,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("compile_walk_to_wasm64 failed (call sig mismatch regression?): {e}"));

    assert!(built.func_count >= 6, "expected >= 6 functions, got {}", built.func_count);
    let checked = check_wasm64(wasm.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected transparent niche scalar ABI module: {e}"));
    assert!(checked.memory64);
    assert!(checked.has_start_export);
}

fn fixture_with_cfg(text: &str, extra_cfg: &'static [(&'static str, Option<&'static str>)]) -> Fixture {
    let a = alloc();
    let edition = edition::PackageEdition::of_manifest("2024").expect("2024 is an edition");
    let files = vec![(String::from(ROOT), String::from(text))];
    let user = UserCrate {
        name: "wasm64_e2e",
        dir: DIR,
        root: ROOT,
        files: &files,
        edition,
        panic: blaze_build::Panic::Unwind,
    };
    let tc = Toolchain::none(a);
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
    let mut crates = inputs.crates();
    let cfg_storage: Vec<Vec<(&str, Option<&str>)>> = crates
        .iter()
        .map(|c| {
            let mut merged = c.cfg.to_vec();
            merged.extend_from_slice(extra_cfg);
            merged
        })
        .collect();
    for (c, merged) in crates.iter_mut().zip(cfg_storage.iter()) {
        c.cfg = merged.as_slice();
    }
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let crate_names: &'static [&'static str] =
        Vec::leak(crates.iter().map(|c| leak(c.name)).collect());
    let names = inputs
        .resolve(&crates, blaze_own::testing::bump())
        .unwrap_or_else(|e| panic!("resolve: {e}"));
    let mut kept = Kept::default();
    for c in names.crates().iter() {
        kept.names.push(aligned(
            &names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("names record: {e:?}")),
            blaze_own::testing::bump(),
        ));
        kept.items.push(aligned(
            &items_record::encode_with(c, &names, a)
                .unwrap_or_else(|e| panic!("items record: {e:?}")),
            blaze_own::testing::bump(),
        ));
        kept.files
            .push(c.files.iter().map(|f| (f.package.as_str().to_string(), leak(f.text))).collect());
        kept.expansions.push(
            c.expansions
                .iter()
                .filter_map(|(call, e)| e.made.map(|m| (*call, leak(m.text))))
                .collect(),
        );
        kept.origins.push(
            c.expansions
                .iter()
                .filter_map(|(call, e)| {
                    e.made.as_ref().map(|m| (*call, made_origins(*call, &m.origins)))
                })
                .collect(),
        );
    }
    Fixture { kept, keys, crate_names }
}

const WASM64_WEAK_LINKAGE_PROGRAM: &str = r#"#![feature(no_core, lang_items, linkage)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for i32 {}
impl Copy for f64 {}

mod builtins_round {
    #[unsafe(no_mangle)]
    #[cfg_attr(not(any(all(windows, target_env = "gnu"), target_os = "cygwin")), linkage = "weak")]
    pub extern "C" fn round(x: f64) -> f64 {
        x
    }

    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    pub extern "C" fn weak_only_fallback() -> i32 {
        0x2222_3333
    }
}

mod weak_provider {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    pub extern "C" fn overridable() -> i32 {
        0x1111_2222
    }
}

mod strong_provider {
    #[unsafe(no_mangle)]
    pub extern "C" fn overridable() -> i32 {
        0x3333_4444
    }
}

unsafe extern "C" {
    fn round(x: f64) -> f64;
    fn weak_only_fallback() -> i32;
    fn overridable() -> i32;
}

static OVERRIDABLE_FP: extern "C" fn() -> i32 = weak_provider::overridable;

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    unsafe {
        let r = round(3.0);
        let fallback = weak_only_fallback();
        let via_extern = overridable();
        // Direct Rust path call AND fn-pointer call to the weak item must also execute
        // `strong_provider::overridable` (0x3333_4444), never the weak body (0x1111_2222).
        let via_rust_path = weak_provider::overridable();
        let via_fp = OVERRIDABLE_FP();
        fallback + via_extern + via_rust_path + via_fp + (r as i32)
    }
}
"#;

fn encode_i32_const_wasm(mut v: i32) -> Vec<u8> {
    let mut out = vec![0x41]; // Wasm `i32.const` opcode
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if done {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
    out
}

/// Regression for `compiler_builtins`'s `#[linkage = "weak"]` math/soft-float wrappers (e.g.
/// `round`) on `wasm64-blaze-wasip1`: closed-world wasm64 linking resolves a weak fallback when
/// no strong definition exists, and redirects BOTH `extern "C"` calls AND direct Rust path /
/// fn-pointer references targeting a weak `#[no_mangle]` item to the prevailing strong definition.
#[test]
fn weak_definition_resolves_fallback_and_yields_to_strong_on_wasm64() {
    static WASM64_CFG: [(&str, Option<&str>); 4] = [
        ("target_family", Some("wasm")),
        ("target_arch", Some("wasm64")),
        ("target_os", Some("wasi")),
        ("target_env", Some("p1")),
    ];
    let f = fixture_with_cfg(WASM64_WEAK_LINKAGE_PROGRAM, &WASM64_CFG);
    let entry = item_named(&f, ItemKind::Function, "main");
    let b = builder();
    let mut store = MemoryStore::new_in(alloc());
    let mut walk_maker = Maker::new(reader(&f), Some(entry), &b, alloc());
    let (walk, _) = walk_records(
        entry,
        &EveryItem,
        &mut store,
        &b,
        &producer(),
        &mut walk_maker,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("walk_records failed for wasm64 weak linkage: {e}"));
    let main_sym = walk.symbol(0);
    let opts = Wasm64BuildOpts {
        module_name: "wasm64_weak_linkage",
        start_symbol: Some(main_sym),
        exports: &[(main_sym, "main")],
        export_globals: &[],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };
    let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&f),
        Some(entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let built = compile_walk_to_wasm64(
        &walk,
        |_| Some(TestGrant),
        &mut wasm_maker,
        &opts,
        default_wasm64_import,
        &mut wasm,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("compile_walk_to_wasm64 failed for wasm64 weak linkage: {e}"));
    assert_eq!(built.import_count, 0, "weak `round`/`weak_only_fallback` and strong `overridable` must all resolve internally");
    assert!(built.func_count >= 4, "expected main, round, weak_only_fallback, and strong overridable, got {}", built.func_count);
    let checked = check_wasm64(wasm.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected wasm64 weak linkage module: {e}"));
    assert!(checked.memory64);
    assert_eq!(checked.import_count, 0);

    let strong_const = encode_i32_const_wasm(0x3333_4444);
    let weak_overridden_const = encode_i32_const_wasm(0x1111_2222);
    let weak_fallback_const = encode_i32_const_wasm(0x2222_3333);
    assert!(
        wasm.as_slice().windows(strong_const.len()).any(|w| w == strong_const.as_slice()),
        "prevailing strong_provider::overridable body (0x3333_4444) must be emitted",
    );
    assert!(
        wasm.as_slice().windows(weak_fallback_const.len()).any(|w| w == weak_fallback_const.as_slice()),
        "unoverridden weak_only_fallback body (0x2222_3333) must be emitted",
    );
    assert!(
        !wasm.as_slice().windows(weak_overridden_const.len()).any(|w| w == weak_overridden_const.as_slice()),
        "overridden weak_provider::overridable body (0x1111_2222) must be superseded for both C and direct Rust calls",
    );
}

const WASM64_LOCAL_WEAK_AND_EXPORT_GLOBAL_PROGRAM: &str = r#"
#![no_core]
#![feature(no_core, lang_items, linkage)]

#[lang = "pointee_sized"]
pub trait PointeeSized {}

#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}

#[lang = "sized"]
pub trait Sized: MetaSized {}

#[lang = "copy"]
pub trait Copy {}

#[lang = "freeze"]
pub unsafe trait Freeze {}

#[lang = "add"]
pub trait Add<Rhs = Self> {
    type Output;
    fn add(self, rhs: Rhs) -> Self::Output;
}

impl Add for i32 {
    type Output = i32;
    fn add(self, rhs: i32) -> i32 {
        self + rhs
    }
}

impl Copy for i32 {}

mod strong_defs {
    #[unsafe(no_mangle)]
    pub extern "C" fn local_overridable() -> i32 {
        0x3333_4444
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn written_overridable() -> i32 {
        0x4444_5555
    }

    #[unsafe(export_name = "OVERRIDABLE_GLOBAL")]
    pub static STRONG_GLOBAL: i32 = 0x7654_3210;
}

mod weak_defs {
    #[unsafe(export_name = "OVERRIDABLE_GLOBAL")]
    #[linkage = "weak"]
    pub static WEAK_GLOBAL: i32 = 0x1234_5678;
}

fn call_written_block_weak() -> i32 {
    struct Helper;
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn written_overridable() -> i32 {
        0x6666_7777
    }
    let _ = Helper;
    written_overridable()
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn local_overridable() -> i32 {
        0x5555_6666
    }
    local_overridable() + call_written_block_weak() + weak_defs::WEAK_GLOBAL
}
"#;

/// Regression for Codex R2 findings:
/// 1. Block-local `#[no_mangle] #[linkage = "weak"]` functions (in both unwritten and written
///    blocks) called directly by lexical name route to the prevailing strong definition.
/// 2. Exporting a superseded weak static via `Wasm64BuildOpts::export_globals` resolves through
///    `foreign_static_alias` to the prevailing strong static instead of returning `UnresolvedSymbol`.
#[test]
fn block_local_weak_fn_and_exported_weak_static_resolve_to_strong_on_wasm64() {
    static WASM64_CFG: [(&str, Option<&str>); 4] = [
        ("target_family", Some("wasm")),
        ("target_arch", Some("wasm64")),
        ("target_os", Some("wasi")),
        ("target_env", Some("p1")),
    ];
    let f = fixture_with_cfg(WASM64_LOCAL_WEAK_AND_EXPORT_GLOBAL_PROGRAM, &WASM64_CFG);
    let entry = item_named(&f, ItemKind::Function, "main");
    let weak_static = item_named(&f, ItemKind::Static, "WEAK_GLOBAL");
    let b = builder();
    let main_sym = fn_symbol_of_item(entry, alloc()).unwrap_or_else(|e| panic!("fn_symbol_of_item: {e}"));
    let weak_static_sym = static_symbol(weak_static);
    let opts = Wasm64BuildOpts {
        module_name: "wasm64_local_weak_and_export_global",
        start_symbol: Some(main_sym),
        exports: &[(main_sym, "main")],
        export_globals: &[("OVERRIDABLE_GLOBAL", weak_static_sym)],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };
    let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&f),
        Some(entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let built = compile_items_to_wasm64(
        &[entry],
        &[weak_static],
        |_| Some(TestGrant),
        &mut wasm_maker,
        &opts,
        default_wasm64_import,
        &mut wasm,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("compile_items_to_wasm64 failed for block-local weak + export_globals: {e}"));
    assert_eq!(built.import_count, 0);
    let checked = check_wasm64(wasm.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected module: {e}"));
    assert!(checked.memory64);
    assert_eq!(checked.import_count, 0);

    // Both block-local weak fns (unwritten + written block) must route to the strong bodies.
    let strong_local = encode_i32_const_wasm(0x3333_4444);
    let strong_written = encode_i32_const_wasm(0x4444_5555);
    let weak_local = encode_i32_const_wasm(0x5555_6666);
    let weak_written = encode_i32_const_wasm(0x6666_7777);
    assert!(
        wasm.as_slice().windows(strong_local.len()).any(|w| w == strong_local.as_slice()),
        "strong local_overridable (0x3333_4444) must be emitted",
    );
    assert!(
        wasm.as_slice().windows(strong_written.len()).any(|w| w == strong_written.as_slice()),
        "strong written_overridable (0x4444_5555) must be emitted",
    );
    assert!(
        !wasm.as_slice().windows(weak_local.len()).any(|w| w == weak_local.as_slice()),
        "unwritten block-local weak fn (0x5555_6666) must be superseded",
    );
    assert!(
        !wasm.as_slice().windows(weak_written.len()).any(|w| w == weak_written.as_slice()),
        "written block-local weak fn (0x6666_7777) must be superseded",
    );

    // Exported weak static must alias to the prevailing strong static's data.
    let strong_static_bytes = 0x7654_3210i32.to_le_bytes();
    let weak_static_bytes = 0x1234_5678i32.to_le_bytes();
    assert!(
        wasm.as_slice().windows(strong_static_bytes.len()).any(|w| w == strong_static_bytes.as_slice()),
        "prevailing STRONG_GLOBAL bytes (0x7654_3210) must be emitted",
    );
    assert!(
        !wasm.as_slice().windows(weak_static_bytes.len()).any(|w| w == weak_static_bytes.as_slice()),
        "superseded WEAK_GLOBAL bytes (0x1234_5678) must not be emitted",
    );
}

/// Regression for Codex R3 Finding 2: when a written-block weak fn (whose body-local key is not
/// in `Records::each_item`) is passed as the VERY FIRST explicit root to `compile_items_to_wasm64`
/// on a brand-new `Maker` (before `self.made` is initialized), `Maker::local_weak_export_text`
/// lazily initializes the program and locates the enclosing body so the weak root still routes
/// to the prevailing strong definition.
#[test]
fn written_block_weak_fn_as_first_root_resolves_to_strong_on_wasm64() {
    static WASM64_CFG: [(&str, Option<&str>); 4] = [
        ("target_family", Some("wasm")),
        ("target_arch", Some("wasm64")),
        ("target_os", Some("wasi")),
        ("target_env", Some("p1")),
    ];
    let f = fixture_with_cfg(WASM64_LOCAL_WEAK_AND_EXPORT_GLOBAL_PROGRAM, &WASM64_CFG);
    let recs = reader(&f).records;
    let crate_key = recs.crate_key(0).expect("crate 0 key");
    let mut encloser_lib = None;
    recs.each_item(0, &mut |k, _| {
        if recs.kind_of_item(k) == Some(ItemKind::Function)
            && recs.name_of(k) == Some("call_written_block_weak")
        {
            encloser_lib = Some(k);
        }
    });
    let encloser_lib = encloser_lib.expect("call_written_block_weak item");
    let encloser_text = recs.text_of(encloser_lib).expect("call_written_block_weak text");
    let walked = blaze_ladder::front2::nested_exports::walk_every(
        blaze_ladder::front2::nested_exports::Top {
            text: encloser_text.text,
            name: "call_written_block_weak",
            library: Some((crate_key, encloser_lib)),
        },
        None,
        blaze_ladder::front2::nested_exports::Reading {
            edition: blaze_surface::Edition::E2024,
            atoms: &WASM64_CFG,
            cfg_version: false,
            alloc: alloc(),
        },
    )
    .unwrap_or_else(|e| panic!("walk_every failed: {e}"));
    let local_weak_lib = walked
        .locals
        .iter()
        .find(|l| l.name == "written_overridable")
        .and_then(|l| l.key.ok())
        .expect("written_overridable local key");
    let local_weak_item = checker_of(local_weak_lib);
    let local_weak_sym =
        fn_symbol_of_item(local_weak_item, alloc()).unwrap_or_else(|e| panic!("fn_symbol_of_item: {e}"));
    let b = builder();
    let opts = Wasm64BuildOpts {
        module_name: "wasm64_first_root_written_weak",
        start_symbol: None,
        exports: &[(local_weak_sym, "entry")],
        export_globals: &[],
        include_blaze_host_v1: false,
        opts: Wasm64Opts::DEFAULT,
    };
    let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
        reader(&f),
        Some(local_weak_item),
        MakerStart::Direct(local_weak_lib),
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
    let built = compile_items_to_wasm64(
        &[local_weak_item],
        &[],
        |_| Some(TestGrant),
        &mut wasm_maker,
        &opts,
        default_wasm64_import,
        &mut wasm,
        alloc(),
    )
    .unwrap_or_else(|e| panic!("compile_items_to_wasm64 failed for first-root written-block weak fn: {e}"));
    assert_eq!(built.import_count, 0);
    let checked = check_wasm64(wasm.as_slice())
        .unwrap_or_else(|e| panic!("check_wasm64 rejected module: {e}"));
    assert!(checked.memory64);
    let strong_written = encode_i32_const_wasm(0x4444_5555);
    let weak_written = encode_i32_const_wasm(0x6666_7777);
    assert!(
        wasm.as_slice().windows(strong_written.len()).any(|w| w == strong_written.as_slice()),
        "prevailing strong written_overridable (0x4444_5555) must be emitted for first-root weak fn",
    );
    assert!(
        !wasm.as_slice().windows(weak_written.len()).any(|w| w == weak_written.as_slice()),
        "superseded written-block weak fn (0x6666_7777) must not be emitted",
    );
}

const WASM64_TLS_WEAK_PROGRAM: &str = r#"
#![no_core]
#![feature(no_core, lang_items, linkage, thread_local)]

#[lang = "pointee_sized"]
pub trait PointeeSized {}

#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}

#[lang = "sized"]
pub trait Sized: MetaSized {}

#[lang = "copy"]
pub trait Copy {}

#[lang = "freeze"]
pub unsafe trait Freeze {}

impl Copy for i32 {}

#[thread_local]
#[unsafe(no_mangle)]
#[linkage = "weak"]
pub static WEAK_TLS: i32 = 7;

#[unsafe(no_mangle)]
pub extern "C-unwind" fn main() -> i32 {
    WEAK_TLS
}
"#;

/// Regression for Codex R3 Finding 4: `#[thread_local]` statics with `#[linkage = "weak"]` are
/// honestly refused even on `wasm64` (both single-threaded and with `target_feature = "atomics"`).
#[test]
fn thread_local_weak_static_is_refused_on_wasm64() {
    static WASM64_ST_CFG: [(&str, Option<&str>); 4] = [
        ("target_family", Some("wasm")),
        ("target_arch", Some("wasm64")),
        ("target_os", Some("wasi")),
        ("target_env", Some("p1")),
    ];
    static WASM64_ATOMICS_CFG: [(&str, Option<&str>); 5] = [
        ("target_family", Some("wasm")),
        ("target_arch", Some("wasm64")),
        ("target_os", Some("wasi")),
        ("target_env", Some("p1")),
        ("target_feature", Some("atomics")),
    ];
    for (label, cfg) in [("single-threaded wasm64", WASM64_ST_CFG.as_slice()), ("wasm64+atomics", WASM64_ATOMICS_CFG.as_slice())] {
        let f = fixture_with_cfg(WASM64_TLS_WEAK_PROGRAM, cfg);
        let entry = item_named(&f, ItemKind::Function, "main");
        let b = builder();
        let main_sym = fn_symbol_of_item(entry, alloc()).unwrap_or_else(|e| panic!("{label}: {e}"));
        let opts = Wasm64BuildOpts {
            module_name: "wasm64_tls_weak",
            start_symbol: Some(main_sym),
            exports: &[(main_sym, "main")],
            export_globals: &[],
            include_blaze_host_v1: false,
            opts: Wasm64Opts::DEFAULT,
        };
        let mut wasm_maker = Maker::<TestGrant, SecondCheck>::of_start(
            reader(&f),
            Some(entry),
            MakerStart::ByRule,
            SecondCheck,
            &b,
            None,
            alloc(),
        );
        let mut wasm: AVec<'static, u8> = OwnVec::new_in(alloc());
        let err = compile_items_to_wasm64(
            &[entry],
            &[],
            |_| Some(TestGrant),
            &mut wasm_maker,
            &opts,
            default_wasm64_import,
            &mut wasm,
            alloc(),
        )
        .err()
        .unwrap_or_else(|| panic!("{label}: #[thread_local] #[linkage = \"weak\"] must be refused"));
        let msg = format!("{err:?}");
        assert!(
            msg.contains("is not supported yet"),
            "{label}: expected unsupported weak linkage refusal, got {msg}",
        );
    }
}
