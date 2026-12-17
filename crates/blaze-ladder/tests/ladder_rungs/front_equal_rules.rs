//! Compare function facts over solved names and the two records written from the same solve.


use blaze_build::{Abi, Intrinsic, OverflowChecks, Panic, intrinsics::target::Target};
use blaze_drive::key::{ABSENT, Key, Kind, Name};
use blaze_engine::{CellId, Made, Phase, Planned, SVec, Stage, Task};
use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
use blaze_ladder::crates::{Inputs, Toolchain};
use blaze_ladder::front_words::{At, FnKind};
use blaze_ladder::front2::keys::{MemberKind, checker_of, member_key_of};
use blaze_ladder::front2::internal_symbol::{InternalRefused, definition};
use blaze_ladder::front2::program::{Front2Program, Front2Refusal, lazy::LazyProgram};
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::front2::tables::recorder::{Recorder, RecorderOpts, TableRead};
use blaze_ladder::front2::tables::task::{BodyFrame, Make, MakeRefused, check_body};
use blaze_ladder::front2::tables::view::{Tables, TablesOpts};
use blaze_ladder::program_texts::ProgramTexts;
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::{NewFront, RunError};
use blaze_ladder::seam::FrontEnd;
use blaze_mem::Frame;
use blaze_ladder::Covariant;
use blaze_own::Erased;
use blaze_own::cap::Vec as CapVec;
use blaze_scope::package_path::PackagePath;
use blaze_scope::graph::Sysroot;
use blaze_scope::names_cells::{NameCell, Section};
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, aligned, resolve_crates};
use blaze_scope::task::Serial;
use blaze_scope::{items_record, names_record};
use blaze_typeck::{Expr, ExprId, ItemKey, List, PortableTys};

const ROOT: &str = "src/main.rs";
const ISB: &str = "llvm.aarch64.isb";

// stdarch's arm_shared/barrier/mod.rs, with the aarch64 cfg_attr applied. The C block
// declares the same link name so that changing only the block ABI exercises the boundary.
const LLVM: &str = r#"#![feature(no_core, lang_items, link_llvm_intrinsics)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
unsafe extern "llvm-intrinsic" {
    #[link_name = "llvm.aarch64.isb"]
    fn isb(_: i32);
}
unsafe extern "C" {
    #[link_name = "llvm.aarch64.isb"]
    fn c_isb(_: i32);
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    unsafe { isb(15); c_isb(15); }
    0
}
"#;

// The module-level attribute and block used in alloc/src/alloc.rs. Its allocator names
// belong to alloc_shim, so use panic_unwind's declaration and supply the definition the
// whole program's reach walk requires in a separate module.
const INTERNAL: &str = r#"#![feature(no_core, lang_items, rustc_attrs)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
unsafe extern "Rust" {
    #[rustc_std_internal_symbol]
    safe fn __rust_drop_panic() -> !;
}
mod runtime {
    #[rustc_std_internal_symbol]
    pub fn __rust_drop_panic() -> ! { loop {} }
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 { __rust_drop_panic() }
"#;

const TRACKED: &str = r#"#![feature(no_core, lang_items, intrinsics, rustc_attrs)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
#[lang = "panic_location"]
struct Location<'a> { file: &'a str, line: u32, col: u32 }
#[rustc_intrinsic]
const fn caller_location() -> &'static Location<'static>;
impl<'a> Location<'a> {
    fn plain_member() {}
    #[track_caller]
    pub const fn caller() -> &'static Location<'static> { caller_location() }
}
#[track_caller]
fn tracked_free() { plain_free(); Location::caller(); }
fn plain_free() {}

struct Token;
trait Report {
    fn explicit(&self);
    #[track_caller] fn inherited(&self);
    fn plain(&self);
    #[track_caller] fn provided(&self) {}
    #[track_caller] fn overridden(&self) {}
}
impl Report for Token {
    #[track_caller] fn explicit(&self) {}
    fn inherited(&self) {}
    fn plain(&self) {}
    fn overridden(&self) {}
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    Location::plain_member();
    tracked_free();
    Report::explicit(&Token);
    Report::inherited(&Token);
    Report::plain(&Token);
    Report::provided(&Token);
    Report::overridden(&Token);
    0
}
"#;

/// Each fixture crate has one source file.
#[derive(Clone)]
struct KeptCrate<'a> {
    key: CrateItemKey,
    names: &'a [u8],
    items: &'a [u8],
    path: &'a str,
    text: &'a str,
    expansions: Vec<(LibKey, &'a str, &'a [u8])>,
}

struct Kept<'a>(Vec<KeptCrate<'a>>);

impl<'a> Load<'a> for Kept<'a> {
    fn names(&self, krate: usize) -> Option<&'a [u8]> {
        Some(self.0.get(krate)?.names)
    }

    fn items(&self, krate: usize) -> Option<&'a [u8]> {
        Some(self.0.get(krate)?.items)
    }

    fn file(&self, krate: usize, path: PackagePath<'_>) -> Option<&'a str> {
        let c = self.0.get(krate)?;
        (path.as_str() == c.path).then_some(c.text)
    }

    fn expansion(&self, krate: usize, call: LibKey) -> Option<LoadedExpansion<'a>> {
        let row = self.0.get(krate)?.expansions.iter().find(|e| e.0 == call)?;
        let bytes = row.2;
        let origins = if bytes.is_empty() { (&[][..], &[][..]) } else { blaze_scope::expansion_origins::split(bytes).expect("the fixture expansion's origin column") };
        Some(LoadedExpansion { text: row.1, origins: Some(origins) })
    }
}

fn keep<'a>(names: &Names<'_>, frame: &'a Frame, alloc: blaze_own::Alloc<'a>) -> &'a Kept<'a> {
    let crates = names.crates().iter().map(|c| {
        let file = &c.files[0];
        KeptCrate {
            key: c.key,
            names: aligned(&names_record::encode(blaze_own::testing::arena(), c).expect("names record"), blaze_own::testing::bump()),
            items: aligned(&items_record::encode_with(c, names, alloc).expect("items record"), blaze_own::testing::bump()),
            path: frame.alloc_str(file.package.as_str()),
            text: frame.alloc_str(file.text),
            expansions: c.expansions.iter().filter_map(|(call, e)| {
                use blaze_scope::expansion_origins::OriginsError;
                let made = e.made?;
                let origins: &[u8] = match made.origins {
                    Ok(bytes) => frame.alloc_slice_copy(bytes),
                    Err(OriginsError::Rewritten { .. } | OriginsError::Unplaced { .. }) => &[],
                    Err(error) => panic!("origins of expansion {call:x}: {error}"),
                };
                Some((*call, &*frame.alloc_str(made.text), origins))
            }).collect(),
        }
    }).collect();
    frame.alloc(Kept(crates))
}

fn on_checker_stack<R: Send + 'static>(run: impl FnOnce() -> R + Send + 'static) -> R {
    match std::thread::Builder::new().stack_size(256 << 20).spawn(run).expect("fixture thread").join() {
        Ok(result) => result,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

/// Every field of a declaration's function facts, plus the seam questions keyed by its head.
#[derive(Debug, PartialEq, Eq)]
struct Row<'a> {
    key: ItemKey,
    path: &'a str,
    at: At,
    text: &'a str,
    kind: FnKind,
    abi: Abi,
    symbol: &'a str,
    export: Option<&'a str>,
    has_body: bool,
    const_fn: bool,
    condition: bool,
    call_abi: Option<Abi>,
    intrinsic: Option<Intrinsic>,
    nounwind: Option<bool>,
    track_caller: Option<bool>,
}

fn row(front: &dyn FrontEnd, key: ItemKey) -> Row<'_> {
    let f = front.function(front.fn_index(key).expect("the caller reached the declaration")).expect("indexed function row");
    Row {
        key: f.key,
        path: f.path,
        at: f.at,
        text: f.text,
        kind: f.kind,
        abi: f.abi,
        symbol: f.symbol,
        export: f.export,
        has_body: f.body.is_some(),
        const_fn: f.const_fn,
        condition: f.condition,
        call_abi: front.fn_abi(key),
        intrinsic: front.intrinsic(key),
        nounwind: front.nounwind(key),
        track_caller: front.track_caller(key),
    }
}

fn with_programs<R: Send + 'static>(text: &'static str, inspect: impl for<'n> FnOnce(&'n Names<'n>, &dyn FrontEnd, &mut dyn FrontEnd) -> R + Send + 'static) -> R {
    let run = move || {
        let frame: &'static Frame = Box::leak(Box::new(Frame::new(blaze_mem::tag::Tag::Infer).expect("the fixture's frame")));
        let erased: &'static Erased<&'static Frame> = frame.alloc(Erased::new(frame));
        let a = erased.handle();
        let files = [SourceFile { path: ROOT, text }];
        let tc = Toolchain::none(a);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = ProgramTexts::new(&files, ROOT, new, &tc, Panic::Unwind).unwrap_or_else(|e| panic!("fixture texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("fixture inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("fixture names: {e}"));
        let whole = Front2Program::new(&names, frame, &files, a).unwrap_or_else(|e| panic!("whole program: {e}"));
        let entry = whole.function(whole.entry().expect("the fixture exports main")).expect("indexed function row").key;

        let c = names.krate(0);
        let kept = keep(&names, frame, a);
        let log = frame.alloc(Log::new(&["ladder"], a));
        let records = frame.alloc(Records::new(frame.alloc_slice_copy(&[c.key]), kept, log, frame, a));
        let mut lazy = LazyProgram::from_records(records, frame, &[0], Some(entry), a).unwrap_or_else(|e| panic!("lazy program: {e}"));
        lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).unwrap_or_else(|e| panic!("lazy entry: {e}"));
        lazy.check_one(entry).unwrap_or_else(|e| panic!("checking main: {e}")).expect("main has a body");
        let result = inspect(&names, &whole, &mut lazy);
        assert!(records.errors().is_empty(), "fixture record reads: {:?}", records.errors());
        result
    };
    on_checker_stack(run)
}

fn compare(text: &'static str, name: &'static str, block: &'static str, inspect: fn(Row<'_>, Row<'_>)) {
    with_programs(text, move |names, whole, lazy| {
        let lib = names.items(0).map(|(k, _, _)| k).find(|&k| names.name_of(k) == Some(name) && names.extern_abi(k) == Some(Some(block)))
            .unwrap_or_else(|| panic!("no declaration of {name} in an extern {block} block"));
        let key = checker_of(lib);
        let (w, l) = (row(whole, key), row(lazy, key));
        assert_eq!(w, l, "row of {name}");
        assert_eq!(w.key, key);
        assert!(!w.has_body);
        assert_eq!(w.call_abi, Some(w.abi));
        assert_eq!(w.track_caller, Some(false));
        inspect(w, l);
    });
}

#[test]
fn llvm_declaration_rows_agree() {
    compare(LLVM, "isb", "llvm-intrinsic", |w, _| {
        assert_eq!((w.kind, w.symbol, w.abi, w.nounwind), (FnKind::Free, "", Abi::C, Some(true)));
        assert_eq!(w.intrinsic, Some(Intrinsic::Target(Target::Aarch64Isb)));
        println!("isb has a symbol-less C nounwind row for llvm.aarch64.isb");
    });
}

#[test]
fn c_declaration_keeps_its_link_name() {
    compare(LLVM, "c_isb", "C", |w, _| {
        assert_eq!((w.kind, w.symbol, w.abi, w.nounwind, w.intrinsic), (FnKind::Foreign, ISB, Abi::C, Some(true), None));
        println!("c_isb has the foreign symbol llvm.aarch64.isb");
    });
}

#[test]
fn internal_declaration_rows_agree() {
    compare(INTERNAL, "__rust_drop_panic", "Rust", |w, _| {
        assert_eq!((w.kind, w.symbol, w.abi, w.nounwind, w.intrinsic), (FnKind::Free, "", Abi::Rust, Some(false), None));
        println!("__rust_drop_panic has a symbol-less free Rust row");
    });
}

#[test]
fn a_missing_llvm_target_is_caught() {
    compare(LLVM, "isb", "llvm-intrinsic", |w, mut l| {
        l.intrinsic = None;
        assert_ne!(w, l, "removing the lazy target must change the row");
        println!("caught a missing lazy intrinsic for isb");
    });
}

#[test]
fn a_planted_internal_symbol_is_caught() {
    compare(INTERNAL, "__rust_drop_panic", "Rust", |w, mut l| {
        l.symbol = "__rust_drop_panic";
        assert_ne!(w, l, "giving the lazy declaration a link symbol must change the row");
        println!("caught a planted lazy link symbol for __rust_drop_panic");
    });
}

const DROP_PANIC: &str = "__rust_drop_panic";
const CALLER: &str = r#"#![feature(no_core, lang_items, rustc_attrs)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
unsafe extern "Rust" {
    #[rustc_std_internal_symbol]
    safe fn __rust_drop_panic() -> !;
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 { __rust_drop_panic() }
"#;
const PROVIDER: &str = r#"#![feature(no_core, rustc_attrs)]
#![no_core]
mod runtime { #[rustc_std_internal_symbol] pub fn __rust_drop_panic() -> ! { loop {} } }
"#;
const DECOY: &str = r#"#![feature(no_core)]
#![no_core]
mod runtime { pub fn __rust_drop_panic() -> ! { loop {} } }
"#;
const WRONG: &str = r#"#![feature(no_core, rustc_attrs)]
#![no_core]
mod impostor { #[rustc_std_internal_symbol] pub fn __rust_drop_panic() -> ! { loop {} } }
"#;

struct FixtureFiles<'a>(&'a [(&'a str, &'static str)]);

/// Supply the real digest of the items sections used by binding. The remaining checker
/// cells need only be stable within this fixture.
impl<'a> Make<'a> for Kept<'_> {
    fn make(&self, want: &CellId, _: &mut SVec<'a, Made<'a>>) -> Result<ContentId, MakeRefused> {
        for c in &self.0 {
            let items = NameCell::Whole { krate: c.key.prefix(), section: Section::Items };
            if want.of == blaze_drive::key::crate_scope_name(&c.key) && want.cell.0 == items.key() {
                return Ok(blaze_scope::names_cells::whole_digest(Section::Items, c.items));
            }
            let syms = NameCell::InternalSymbols { krate: c.key.prefix() };
            if want.of == blaze_drive::key::crate_scope_name(&c.key) && want.cell.0 == syms.key() {
                let record = blaze_scope::names_record::NamesRecord::open(blaze_scope::names_record::Verified::check(c.names).expect("names record"));
                let text = c.text;
                let items_rec = blaze_scope::items_record::ItemsRecord::open_with_files(c.items, blaze_own::testing::heap().alloc(), move |index, _, _, edition, blaze| {
                    if index != 0 { return Ok(None); }
                    blaze_scope::items_record::CurrentFile::from_text_with_edition(index, text, edition, blaze, blaze_own::testing::bump()).map(Some)
                }).expect("items record");
                let read = |of: blaze_scope::items_record::TextOf<'_>| match of {
                    blaze_scope::items_record::TextOf::File { index: 0, .. } => Some(text),
                    blaze_scope::items_record::TextOf::File { .. } | blaze_scope::items_record::TextOf::Expansion { .. } => None,
                };
                return Ok(blaze_scope::names_cells::seen_by_record(&record, Some((&items_rec, &read)), &[], syms).expect("internal symbols cell").unwrap_or(ABSENT));
            }
            let exports = NameCell::Exports { krate: c.key.prefix() };
            if want.of == blaze_drive::key::crate_scope_name(&c.key) && want.cell.0 == exports.key() {
                let record = blaze_scope::names_record::NamesRecord::open(blaze_scope::names_record::Verified::check(c.names).expect("names record"));
                let text = c.text;
                let items_rec = blaze_scope::items_record::ItemsRecord::open_with_files(c.items, blaze_own::testing::heap().alloc(), move |index, _, _, edition, blaze| {
                    if index != 0 { return Ok(None); }
                    blaze_scope::items_record::CurrentFile::from_text_with_edition(index, text, edition, blaze, blaze_own::testing::bump()).map(Some)
                }).expect("items record");
                let read = |of: blaze_scope::items_record::TextOf<'_>| match of {
                    blaze_scope::items_record::TextOf::File { index: 0, .. } => Some(text),
                    blaze_scope::items_record::TextOf::File { .. } | blaze_scope::items_record::TextOf::Expansion { .. } => None,
                };
                return Ok(blaze_scope::names_cells::seen_by_record(&record, Some((&items_rec, &read)), &[], exports).expect("exports cell").unwrap_or(ABSENT));
            }
        }
        Ok(ContentId::of("internal binding fixture cell", &want.cell.0))
    }
}

impl<'a> SourceTexts<'a> for FixtureFiles<'_> {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        let &(root, text) = self.0.get(krate)?;
        (root == path).then_some(text)
    }
}

/// Use independent module paths for the planted definition, while keeping the declaration,
/// its caller, the crate keys and the definition's signature identical.
fn compare_binding(provider: &'static str, plant: bool) {
    on_checker_stack(move || {
        let frame: &'static Frame = Box::leak(Box::new(Frame::new(blaze_mem::tag::Tag::Infer).expect("fixture frame")));
        let erased: &'static Erased<&'static Frame> = frame.alloc(Erased::new(frame));
        let a = erased.handle();
        let files = [SourceFile { path: ROOT, text: CALLER }];
        let tc = Toolchain::none(a);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = ProgramTexts::new(&files, ROOT, new, &tc, Panic::Unwind).expect("fixture texts");
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).expect("fixture inputs");
        let app = inputs.crates()[0];
        let crates = [
            CrateInput { deps: &[("provider", 1)], ..app },
            CrateInput {
                name: "provider", key: CrateItemKey(ContentId::of("binding fixture crate", b"provider")),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root: "/provider/src/lib.rs", shown_from: "/provider", deps: &[], ..app
            },
        ];
        let solve = |provider| {
            let roots = [(app.root, CALLER), (crates[1].root, provider)];
            resolve_crates(&crates, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("fixture names")
        };
        let names = solve(provider);
        let lib = |krate, name| names.items(krate).map(|(k, _, _)| k).find(|&k| names.name_of(k) == Some(name)).expect("named fixture item");
        let declaration = lib(0, DROP_PANIC);
        let main = lib(0, "main");
        let entry = checker_of(main);
        let whole = Front2Program::new(&names, frame, &files, a);
        let planted;
        let from = if plant {
            planted = solve(WRONG);
            &planted
        } else {
            &names
        };
        let log = frame.alloc(Log::new(&["ladder", "provider"], a));
        let kept = keep(from, frame, a);
        let records = frame.alloc(Records::new(frame.alloc_slice_copy(&[crates[0].key, crates[1].key]), kept, log, frame, a));
        let mut lazy = LazyProgram::from_records(records, frame, &[0], Some(entry), a).expect("lazy fixture");
        lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let checked = lazy.check_one(entry);

        // Empty searches read the items section too. Adding an attributed definition to the
        // provider must invalidate the answer just as moving an existing definition does.
        let recorder = Recorder::new(RecorderOpts { alloc: a });
        let view = Tables::new(TablesOpts { records, impls: None, lang_crates: &[0], reads: &recorder });
        let target = definition(view, DROP_PANIC, Panic::Unwind, a);
        let planned = Planned {
            name: Name::new(Kind::BodyCheck, main.0), phase: Phase::new(Stage::Bodies, 0),
            source: ABSENT, file: Name::new(Kind::FileItems, ABSENT),
        };
        let body = BodyFrame { frame, alloc: a, plant_drop: None, cost: None, needs: blaze_ladder::front2::heads::NeedsMet::All,
        heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let filed = check_body(view, &Task { planned, key: Key(ABSENT) }, &body, kept, blaze_own::testing::heap().shared())
            .expect("the caller's BodyCheck read list");
        let reads = recorder.finish().expect("binding reads");
        for c in crates {
            let syms = TableRead::Names(NameCell::InternalSymbols { krate: c.key.prefix() });
            let items = TableRead::Names(NameCell::Whole { krate: c.key.prefix(), section: Section::Items });
            assert!(lazy.internal_binding_reads(entry).contains(&syms), "lazy main must record its internal-symbol lookup in {}", c.name);
            assert!(reads.contains(&items), "lookup read {}'s items", c.name);
            assert!(filed.reads.contains(&syms), "the caller must retain the lookup's read of {}'s internal symbols", c.name);
        }
        assert!(records.errors().is_empty(), "record reads: {:?}", records.errors());
        if provider == DECOY {
            let why = InternalRefused::NoDefinition { name: DROP_PANIC.into() };
            assert_eq!(target, Err(why.clone()));
            let Err(Front2Refusal::Unchecked { function, class, first }) = whole else { panic!("whole front must refuse the missing definition") };
            let Err(RunError::Front2(Front2Refusal::Unchecked { function: lf, class: lc, first: ld })) = checked else { panic!("lazy front must refuse the missing definition") };
            let shown = blaze_ladder::front2::item_shown::ItemShown::of_lib(&names, declaration).boxed();
            assert_eq!((&*function, &*class, &*first), (&*shown, why.class(), &*why.detail()));
            assert_eq!((lf, lc, ld), (function, class, first));
            return;
        }
        let whole = whole.expect("whole fixture");
        let (i, checked) = checked.expect("lazy check").expect("main has a body");
        let &[called] = checked.callees.column::<1>() else { panic!("main calls just the declaration") };
        assert_eq!(called, checker_of(declaration));
        let mut ground = PortableTys::new_in(a);
        let w = whole.resolve(whole.entry().expect("whole main"), called, List::EMPTY, &mut ground).expect("whole binding");
        let l = lazy.resolve(i, called, List::EMPTY, &mut ground).expect("lazy binding");
        assert_eq!(w, (checker_of(lib(1, DROP_PANIC)), List::EMPTY));
        assert_eq!(l, (checker_of(target.expect("record definition")), List::EMPTY));
        if plant {
            assert_ne!(w, l, "the comparison must catch the other module's definition");
            let syms = NameCell::InternalSymbols { krate: crates[1].key.prefix() };
            let bump = blaze_own::testing::bump();
            let orig_names = blaze_scope::resolve::aligned(&blaze_scope::names_record::encode(erased.arena(), names.krate(1)).expect("original provider names"), bump);
            let orig_items = blaze_scope::resolve::aligned(&items_record::encode_with(names.krate(1), &names, a).expect("original provider items"), bump);
            let digest_of = |n_bytes: &[u8], i_bytes: &[u8], text: &'static str| {
                let record = blaze_scope::names_record::NamesRecord::open(blaze_scope::names_record::Verified::check(n_bytes).expect("names record"));
                let items_rec = blaze_scope::items_record::ItemsRecord::open_with_files(i_bytes, blaze_own::testing::heap().alloc(), move |index, _, _, edition, blaze| {
                    if index != 0 { return Ok(None); }
                    blaze_scope::items_record::CurrentFile::from_text_with_edition(index, text, edition, blaze, blaze_own::testing::bump()).map(Some)
                }).expect("items record");
                let read = |of: blaze_scope::items_record::TextOf<'_>| match of {
                    blaze_scope::items_record::TextOf::File { index: 0, .. } => Some(text),
                    blaze_scope::items_record::TextOf::File { .. } | blaze_scope::items_record::TextOf::Expansion { .. } => None,
                };
                blaze_scope::names_cells::seen_by_record(&record, Some((&items_rec, &read)), &[], syms).expect("internal symbols").unwrap_or(ABSENT)
            };
            let before = digest_of(&orig_names, &orig_items, provider);
            let after = digest_of(kept.0[1].names, kept.0[1].items, kept.0[1].text);
            assert_ne!(before, after, "moving the definition must change the recorded internal-symbol cell");
            let id = CellId { of: blaze_drive::key::crate_scope_name(&crates[1].key), cell: blaze_drive::cells::Cell(syms.key()) };
            assert!(filed.done.reads.contains(&(id, after)), "the body record must carry the changed provider digest");
        } else {
            assert_eq!(w, l);
            assert!(lazy.check_one(l.0).expect("check the resolved definition").is_some());
        }
        assert!(records.errors().is_empty(), "resolution read every required record: {:?}", records.errors());
    });
}

#[test]
fn internal_call_binds_across_crates() {
    compare_binding(PROVIDER, false);
    println!("both calls reach provider::runtime::__rust_drop_panic");
}

#[test]
fn missing_internal_definition_is_refused() {
    compare_binding(DECOY, false);
    println!("both callers report the missing attributed definition of __rust_drop_panic");
}

#[test]
fn a_planted_internal_binding_is_caught() {
    compare_binding(PROVIDER, true);
    println!("caught the lazy binding to provider::impostor::__rust_drop_panic");
}

#[test]
fn panic_runtime_calls_bind_by_program_strategy() {
    const MAIN: &str = r#"#![feature(no_core, lang_items, rustc_attrs)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
unsafe extern "Rust" {
    #[rustc_std_internal_symbol] fn __rust_start_panic(payload: usize) -> u32;
    #[rustc_std_internal_symbol] fn __rust_panic_cleanup(payload: usize) -> u32;
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    unsafe { __rust_panic_cleanup(0); __rust_start_panic(0) as i32 }
}
"#;
    const RUNTIME: &str = r#"#![feature(no_core, rustc_attrs, panic_runtime)]
#![no_core]
#![panic_runtime]
#[rustc_std_internal_symbol] pub fn __rust_start_panic(_payload: usize) -> u32 { 7 }
#[rustc_std_internal_symbol] pub fn __rust_panic_cleanup(_payload: usize) -> u32 { 9 }
"#;
    on_checker_stack(|| {
        for (panic, selected, other) in [(Panic::Abort, 2, 1), (Panic::Unwind, 1, 2)] {
            let frame: &'static Frame = Box::leak(Box::new(Frame::new(blaze_mem::tag::Tag::Infer).expect("fixture frame")));
            let erased: &'static Erased<&'static Frame> = frame.alloc(Erased::new(frame));
            let a = erased.handle();
            let files = [SourceFile { path: ROOT, text: MAIN }];
            let tc = Toolchain::none(a);
            let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
            let texts = ProgramTexts::new(&files, ROOT, new, &tc, panic).expect("program texts");
            let user = texts.user();
            let inputs = Inputs::new(&user, &tc).expect("program inputs");
            let app = inputs.crates()[0];
            // As in panic_strategy.rs, the runtime crates keep the toolchain's cfg.
            let target = tc.program_cfg(Panic::Unwind);
            let runtime = |name: &'static str, root: &'static str| CrateInput {
                name, key: CrateItemKey(ContentId::of("runtime fixture crate", name.as_bytes())),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root, shown_from: "/", deps: &[], cfg: &target, ..app
            };
            let crates = [
                CrateInput { deps: &[("panic_unwind", 1), ("panic_abort", 2)], ..app },
                runtime("panic_unwind", "/panic_unwind/src/lib.rs"),
                runtime("panic_abort", "/panic_abort/src/lib.rs"),
            ];
            let roots = [(app.root, MAIN), (crates[1].root, RUNTIME), (crates[2].root, RUNTIME)];
            let names = resolve_crates(&crates, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("fixture names");
            let key = |krate, name: &str| {
                let (lib, _, _) = names.items(krate).find(|(lib, _, _)| names.name_of(*lib) == Some(name)).expect("named fixture item");
                checker_of(lib)
            };
            let entry = key(0, "main");
            let whole = Front2Program::new(&names, frame, &files, a).expect("whole program");
            let kept = keep(&names, frame, a);
            let log = frame.alloc(Log::new(&["ladder", "panic_unwind", "panic_abort"], a));
            let records = frame.alloc(Records::new(frame.alloc_slice_copy(&crates.map(|c| c.key)), kept, log, frame, a));
            let mut lazy = LazyProgram::from_records(records, frame, &[0], Some(entry), a).expect("lazy program");
            lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
            let (i, checked) = lazy.check_one(entry).expect("check main").expect("main has a body");
            for symbol in ["__rust_start_panic", "__rust_panic_cleanup"] {
                let decl = key(0, symbol);
                assert!(checked.callees.column::<1>().contains(&decl));
                let expected = key(selected, symbol);
                let mut ground = PortableTys::new_in(a);
                let w = whole.resolve(whole.entry().expect("whole main"), decl, List::EMPTY, &mut ground).expect("whole binding");
                let l = lazy.resolve(i, decl, List::EMPTY, &mut ground).expect("lazy binding");
                assert_eq!(w, (expected, List::EMPTY), "{panic:?} {symbol}");
                assert_eq!(l, w, "{panic:?} {symbol}");
                assert!(whole.fn_index(key(other, symbol)).is_none(), "the other runtime is unreachable");
                lazy.check_one(l.0).expect("check the selected runtime").expect("the definition has a body");
                for front in [&whole as &dyn FrontEnd, &lazy as &dyn FrontEnd] {
                    assert!(front.function(front.fn_index(decl).expect("declaration row")).expect("indexed function row").body.is_none());
                    let body = front.function(front.fn_index(expected).expect("selected definition row")).expect("indexed function row");
                    assert!(body.body.is_some());
                    assert_eq!(body.key, expected, "{panic:?} {symbol}");
                    let lib = records.key_beginning(body.key.0.to_be_bytes()).expect("the definition row's library key");
                    assert_eq!(names.crate_of(lib), Some(selected), "{panic:?} {symbol}");
                }
            }
            assert!(records.errors().is_empty(), "runtime record reads: {:?}", records.errors());
        }
    });
    println!("both front ends bind start and cleanup to panic_abort for Abort and panic_unwind for Unwind");
}

/// Identify an impl by one of its methods. Both the trait and its impl declare `inherited`,
/// so a search for that method by name alone would exercise the wrong key.
fn impl_with<'n>(names: &'n Names<'n>, method: &str) -> ItemKey {
    let mut owners = names.items(0).map(|(k, _, _)| k).filter(|&k| {
        names.kind_of_item(k) == Some(blaze_surface::ItemKind::Impl)
            && names.members(k).is_some_and(|members| members.iter().any(|m| m.name == Some(method)))
    });
    let key = owners.next().unwrap_or_else(|| panic!("fixture impl declaring {method}"));
    assert!(owners.next().is_none(), "two fixture impls declare {method}");
    checker_of(key)
}

fn tracking(whole: &dyn FrontEnd, lazy: &dyn FrontEnd, key: ItemKey) -> [Option<bool>; 2] {
    [whole.track_caller(key), lazy.track_caller(key)]
}

#[test]
fn track_caller_reads_the_function_and_its_trait_declaration() {
    with_programs(TRACKED, |names, whole, lazy| {
        let item = |name: &str| {
            let (key, _, _) = names.items(0).find(|&(k, _, _)| names.name_of(k) == Some(name)).unwrap_or_else(|| panic!("fixture item {name}"));
            checker_of(key)
        };
        let location = impl_with(names, "caller");
        let report = item("Report");
        let token = impl_with(names, "inherited");
        let member = |owner, name: &str| member_key_of(owner, MemberKind::Fn, name);
        let caller = member(location, "caller");
        // main names the sibling in the same impl. Only tracked_free's body calls caller.
        assert!(lazy.fn_index(caller).is_none(), "caller must have no lazy function row yet");
        assert!(lazy.fn_index(item("plain_free")).is_none(), "plain_free must have no lazy function row yet");
        for (key, label, expected) in [
            (caller, "Location::caller before its row", true),
            (member(location, "plain_member"), "Location::plain_member", false),
            (item("tracked_free"), "tracked_free", true),
            (item("plain_free"), "plain_free", false),
            (member(report, "explicit"), "Report::explicit", false),
            (member(token, "explicit"), "impl's own attribute", true),
            (member(token, "inherited"), "required trait declaration", true),
            (member(token, "plain"), "plain trait impl method", false),
            (member(report, "provided"), "provided trait method", true),
            (member(token, "overridden"), "override of provided method", true),
        ] {
            assert_eq!(tracking(whole, lazy, key), [Some(expected); 2], "{label}");
        }
        lazy.check_one(caller).expect("checking Location::caller").expect("caller has a body");
        assert_eq!(tracking(whole, lazy, caller), [Some(true); 2], "Location::caller with its row");
        println!("both front ends track Location::caller, tracked_free, and annotated or inheriting methods");
    });
}

#[test]
fn a_missing_lazy_track_caller_is_caught() {
    with_programs(TRACKED, |names, whole, lazy| {
        let key = member_key_of(impl_with(names, "caller"), MemberKind::Fn, "caller");
        let mut answers = tracking(whole, lazy, key);
        let expected = [Some(true); 2];
        assert_eq!(answers, expected, "Location::caller is tracked");
        answers[1] = None;
        assert_ne!(answers, expected, "losing the lazy answer must fail the same comparison");
        println!("caught a missing lazy track_caller answer for Location::caller");
    });
}

#[test]
fn a_stored_caller_site_uses_the_current_file_before_building_a_body() {
    with_programs(TRACKED, |names, whole, lazy| {
        let (lib, _, _) = names.items(0).find(|&(k, _, _)| names.name_of(k) == Some("main")).unwrap();
        let key = checker_of(lib);
        let (_, start) = names.item_start(lib).expect("main is written in the fixture file");
        let call = TRACKED.find("    tracked_free();").unwrap() + 4;
        let site = u32::try_from(call).unwrap() - start;
        let line = 1 + u32::try_from(TRACKED[..call].bytes().filter(|&b| b == b'\n').count()).expect("source position");
        assert_eq!(whole.source_position(key, site), Ok((line, 5)));
        assert_eq!(lazy.source_position(key, site), Ok((line, 5)));

        // Use the original names and items bytes over the changed file, exactly as a
        // first-call store hit does. No program has been made over these records.
        let frame: &'static Frame = Box::leak(Box::new(Frame::new(blaze_mem::tag::Tag::Infer).unwrap()));
        let erased = frame.alloc(Erased::new(frame));
        let a = erased.handle();
        let c = names.krate(0);
        let kept = keep(names, frame, a);
        let mut moved = kept.0.clone();
        moved[0].text = frame.alloc_str(&format!("\n\n\n{TRACKED}"));
        let kept = frame.alloc(Kept(moved));
        let log = frame.alloc(Log::new(&["ladder"], a));
        let records = frame.alloc(Records::new(frame.alloc_slice_copy(&[c.key]), kept, log, frame, a));
        assert_eq!(records.source_position(key, site, a), Ok((line + 3, 5)));
        assert!(records.errors().is_empty(), "{:?}", records.errors());
        println!("stored caller site: three lines later in the current file, still column 5");
    });
}

const SITE_HEAD: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
#[track_caller] const fn tracked(_: u8) -> u8 { 7 }
"#;

/// Place a previously sealed site using the original names records and today's file.
fn cold_position(names: &Names<'_>, current: &'static str, item: ItemKey, offset: u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
    let frame = Box::leak(Box::new(Frame::new(blaze_mem::tag::Tag::Infer).expect("records reader's frame")));
    let erased = frame.alloc(Erased::new(&*frame));
    let a = erased.handle();
    let mut old = keep(names, frame, a).0.clone();
    old[0].text = current;
    let kept = frame.alloc(Kept(old));
    let keys = frame.alloc_slice_copy(&[names.krate(0).key]);
    let log = frame.alloc(Log::new(&["ladder"], a));
    let records = frame.alloc(Records::new(keys, kept, log, frame, a));
    let result = records.source_position(item, offset, a);
    if result.is_ok() {
        assert!(records.errors().is_empty(), "{:?}", records.errors());
    }
    result
}

/// Each fixture has exactly one direct call in the body under inspection. The expected
/// coordinates come from the written program, independently of the lowering and either
/// front's idea of the beginning of the item.
fn check_site(decls: &str, main: &str, owner: &'static str, written: &'static str, insert_before: &str) {
    let text = format!("{SITE_HEAD}{decls}\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 {{ {main} }}");
    let insert = text.find(insert_before).expect("edit anchor");
    let mut moved = text.clone();
    moved.insert_str(insert, "\n\n\n");
    let inspect = |text: &'static str, current: &'static str, shift: u32| with_programs(text, move |names, whole, lazy| {
        let at = text.find(written).expect("the invocation is written in the fixture");
        assert_eq!(text.matches(written).count(), 1);
        let prefix = &text[..at];
        let line = 1 + u32::try_from(prefix.bytes().filter(|&b| b == b'\n').count()).expect("source position");
        let col = 1 + u32::try_from(prefix.rsplit('\n').next().unwrap().chars().count()).expect("source position");
        let ident = owner.split_whitespace().last().expect("fixture owner name");
        let mut owners = (0..whole.fn_count()).map(|i| whole.function(i).expect("indexed function row"))
            .filter(|f| f.body.is_some() && f.path.rsplit("::").next() == Some(ident));
        let body = owners.next().unwrap_or_else(|| panic!("no live body for {owner}"));
        assert!(owners.next().is_none(), "ambiguous owner {owner}");
        if let Some((outer, _, _)) = names.items(0).find(|&(k, _, _)| names.name_of(k) == Some("outer") && names.kind_of_item(k) == Some(blaze_surface::ItemKind::Function)) {
            lazy.check_one(checker_of(outer)).expect("check the enclosing body that declares the local item").expect("enclosing body");
        }
        lazy.check_one(body.key).expect("check the caller").expect("the caller has a body");
        let site = |label: &str, front: &dyn FrontEnd| {
            let row = front.function(front.fn_index(body.key).expect("owner row")).expect("indexed function row");
            let exprs = &row.body.expect("live caller").0.exprs;
            let mut calls = exprs.iter().enumerate().filter(|(_, e)| matches!(e, Expr::Call { .. }));
            let (i, _) = calls.next().expect("a direct call to tracked");
            assert!(calls.next().is_none(), "only the tracked call belongs to this body");
            let s = front.caller_site(row.key, ExprId(u32::try_from(i).expect("ExprId index"))).unwrap_or_else(|gap| panic!("{label}: call in {owner} has no source site: {gap}"));
            assert!(s.file.ends_with(ROOT), "shown path {}", s.file);
            if written.starts_with("tracked(") {
                let start = prefix.rfind(owner).expect("written declaration containing the tracked call");
                assert_eq!(usize::try_from(s.offset).expect("s.offset fits usize"), at - start, "{label}: offset from the written declaration");
            }
            if owner == "const SAMPLE" || owner == "static SAMPLE" {
                let (lib, _, _) = names.items(0).find(|&(k, _, _)| names.name_of(k) == Some(ident)).expect("initializer item");
                assert_eq!(s.item, checker_of(lib), "the initializer owns its tracked call");
            }
            assert_eq!(front.source_position(s.item, s.offset), Ok((line, col)), "{label}: {owner}");
            (s.file.to_owned(), s.item, s.offset)
        };
        let saved = site("lazy", lazy);
        assert_eq!(whole.source_position(saved.1, saved.2), Ok((line, col)), "site from a different front before this front produced it");
        assert_eq!(site("whole", whole), saved);
        assert_eq!(cold_position(names, current, saved.1, saved.2), Ok((line + shift, col)), "cold publication");
        (saved, line, col)
    });
    let text = Box::leak(text.into_boxed_str());
    let moved = Box::leak(moved.into_boxed_str());
    let (saved, line, col) = inspect(text, moved, 3);
    let after = inspect(moved, moved, 0);
    assert_eq!(after, (saved, line + 3, col));
    println!("{owner}: both fronts and cold records place the call three lines later in the same column");
}

#[test]
fn a_free_function_call_site_moves_with_its_item() {
    check_site("fn sample() -> u8 { tracked(1) }", "sample() as i32", "fn sample", "tracked(1)", "fn sample");
}

#[test]
fn an_inherent_method_call_site_starts_at_the_method() {
    check_site("struct S;\nimpl S {\n    fn sibling() {}\n    fn sample() -> u8 { tracked(2) }\n}",
        "S::sample() as i32", "fn sample", "tracked(2)", "    fn sample");
}

#[test]
fn a_member_offset_applied_to_the_impl_start_is_caught() {
    let text = Box::leak(format!("{SITE_HEAD}struct S;\nimpl S {{\n    fn other() {{}}\n    fn sample() -> u8 {{ tracked(2) }}\n}}\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 {{ S::sample() as i32 }}").into_boxed_str());
    with_programs(text, |names, whole, lazy| {
        let imp = impl_with(names, "sample");
        let key = member_key_of(imp, MemberKind::Fn, "sample");
        let (_, checked) = lazy.check_one(key).expect("check the method").expect("method body");
        let &[call] = checked.callees.column::<0>() else { panic!("sample calls tracked once") };
        let site = lazy.caller_site(key, call).expect("method's call site");
        let offset = u32::try_from("fn sample() -> u8 { ".len()).expect("source offset");
        let expected = (u32::try_from(SITE_HEAD.lines().count()).expect("source position") + 4, 5 + offset);
        for (label, front) in [("whole", whole), ("lazy", &*lazy)] {
            assert_eq!(front.source_position(site.item, site.offset), Ok(expected), "{label}: method's own declaration");
            let planted = front.source_position(imp, offset).expect("the impl has a start");
            assert_ne!(planted, expected, "using the impl's start must change the answer");
        }
        println!("caught the method offset placed at the impl's first byte");
    });
}

#[test]
fn a_trait_impl_method_call_site_starts_at_the_method() {
    check_site("struct S;\ntrait T { fn sample(&self) -> u8; }\nimpl T for S {\n    fn sample(&self) -> u8 { tracked(3) }\n}",
        "T::sample(&S) as i32", "fn sample", "tracked(3)", "    fn sample");
}

#[test]
fn a_provided_method_call_site_starts_at_the_method() {
    check_site("struct S;\ntrait T {\n    fn sample(&self) -> u8 { tracked(4) }\n}\nimpl T for S {}",
        "T::sample(&S) as i32", "fn sample", "tracked(4)", "    fn sample");
}

#[test]
fn a_closures_call_site_uses_its_enclosing_method() {
    check_site("struct S;\nimpl S {\n    fn sample() { let _f = || tracked(5); }\n}",
        "S::sample(); 0", "fn sample", "tracked(5)", "    fn sample");
}

#[test]
fn an_async_blocks_call_site_uses_its_enclosing_method() {
    check_site("struct S;\nimpl S {\n    fn sample() { let _f = async { tracked(6) }; }\n}",
        "S::sample(); 0", "fn sample", "tracked(6)", "    fn sample");
}

#[test]
fn a_nested_functions_call_site_uses_its_own_body() {
    check_site("fn outer() -> u8 {\n    fn sample() -> u8 { tracked(7) }\n    sample()\n}",
        "outer() as i32", "fn sample", "tracked(7)", "    fn sample");
}

/// curve25519-dalek 4.1.3 field.rs:116's shape: a fn local to a body, two doc comments and
/// an attribute above it. The lowering ranges it from its first `///`, the text scan from its
/// `#[inline(always)]`; before the fix no declaration matched and the call had no site
/// (`Adts::caller_site`, tempo's tests t1530). Its site counts from the attribute (seam_rules
/// local_position.rs `first_token`), warm, from the other front and cold, and moves with an
/// edit above it. The twin is [`a_documented_nested_functions_call_site_uses_its_own_body`];
/// the control, with no comment, [`a_nested_functions_call_site_uses_its_own_body`].
#[test]
fn a_documented_attributed_nested_functions_call_site_uses_its_own_body() {
    check_site("fn outer() -> u8 {\n    /// Helper to multiply.\n    /// Two lines.\n    #[inline(always)]\n    fn sample() -> u8 { tracked(17) }\n    sample()\n}",
        "outer() as i32", "#[inline(always)]\n    fn sample", "tracked(17)", "    /// Helper");
}

/// A fn declared in a body is printed by the path of the item whose body declares it and its
/// own name, as rustc spells a local item (`outer::sample`): front2 item_shown.rs
/// `ItemShown::of_in`. tempo t1530's NOT RUN lines named curve25519-dalek's `fn m` (local to
/// `<&FieldElement51 as Mul>::mul`) "an item the names source holds no path for". The control
/// is the cause removed: before the enclosing body is checked the store holds no local row
/// for it, and the printer has no path (`None`), as every body-local item had before the fix.
#[test]
fn a_body_local_fn_is_named_by_its_enclosing_items_path() {
    let text = format!("{SITE_HEAD}fn outer() -> u8 {{\n    fn sample() -> u8 {{ 1 }}\n    sample()\n}}\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 {{ outer() as i32 }}");
    let text: &'static str = Box::leak(text.into_boxed_str());
    with_programs(text, |names, whole, lazy| {
        let local = (0..whole.fn_count()).map(|i| whole.function(i).expect("indexed function row")).find(|f| f.path.rsplit("::").next() == Some("sample")).expect("the local fn's row in the whole program");
        let key = local.key;
        assert_eq!(lazy.item_named(key), None, "control: no local row before its enclosing body is checked");
        let (outer, _, _) = names.items(0).find(|&(k, _, _)| names.name_of(k) == Some("outer") && names.kind_of_item(k) == Some(blaze_surface::ItemKind::Function)).expect("outer");
        lazy.check_one(checker_of(outer)).expect("check the enclosing body").expect("outer has a body");
        let named = lazy.item_named(key).expect("a body-local fn has a path through its enclosing item");
        println!("BODY-LOCAL FN NAMED: {named}");
        assert!(named.ends_with("outer::sample"), "rustc's spelling of a local item: {named}");
    });
}

/// The twin: a doc comment and no attribute; the site counts from `fn`.
#[test]
fn a_documented_nested_functions_call_site_uses_its_own_body() {
    check_site("fn outer() -> u8 {\n    /** Block doc. */\n    /// Line doc.\n    fn sample() -> u8 { tracked(18) }\n    sample()\n}",
        "outer() as i32", "fn sample", "tracked(18)", "    /** Block");
}

#[test]
fn a_method_in_a_function_local_impl_uses_its_written_declaration() {
    check_site("fn outer() -> u8 {\n    struct S;\n    impl S {\n        fn sample() -> u8 { tracked(13) }\n    }\n    S::sample()\n}",
        "outer() as i32", "fn sample", "tracked(13)", "        fn sample");
}

#[test]
fn an_edit_inside_outer_moves_the_local_closures_caller() {
    check_site("fn outer() {\n    fn sample() { let _f = || tracked(14); }\n    sample()\n}",
        "outer(); 0", "fn sample", "tracked(14)", "    fn sample");
}

#[test]
fn an_edit_inside_a_local_impl_moves_its_methods_closure() {
    check_site("fn outer() {\n    struct S;\n    impl S {\n        fn sibling() {}\n        fn sample() { let _f = || tracked(15); }\n    }\n    S::sample()\n}",
        "outer(); 0", "fn sample", "tracked(15)", "        fn sample");
}

#[test]
fn removing_a_function_local_method_refuses_its_stored_site() {
    let text: &'static str = Box::leak(format!("{SITE_HEAD}fn outer() -> u8 {{ struct S; impl S {{ fn sample() -> u8 {{ tracked(16) }} }} S::sample() }}\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 {{ outer() as i32 }}").into_boxed_str());
    let changed = Box::leak(text.replace("sample", "sibling").into_boxed_str());
    with_programs(text, move |names, _, _| {
        let member = names.items(0).find_map(|(lib, _, _)| {
            names.members(lib)?.iter().find(|m| m.name == Some("sample")).map(|m| m.key)
        }).expect("the original method row");
        let offset = u32::try_from("fn sample() -> u8 { ".len()).expect("source offset");
        let col = u32::try_from(text.lines().find_map(|line| line.find("tracked(16)")).expect("original call") + 1).expect("column");
        assert_eq!(cold_position(names, text, checker_of(member), offset), Ok((u32::try_from(SITE_HEAD.lines().count()).expect("source position") + 1, col)));
        assert_eq!(cold_position(names, changed, checker_of(member), offset), Err(blaze_ladder::seam::PositionGap::NoItem));
        println!("removed local method: NoItem for its stored site");
    });
}

#[test]
fn an_expanded_calls_site_is_its_outermost_invocation() {
    check_site("macro_rules! inner { () => { tracked(8) } }\nmacro_rules! outer { () => { inner!() } }\nfn sample() -> u8 { outer!() }",
        "sample() as i32", "fn sample", "outer!()", "fn sample");
}

#[test]
fn a_macro_generated_functions_call_site_is_the_item_invocation() {
    check_site("macro_rules! define { () => { fn sample() -> u8 { tracked(9) } } }\ndefine!();",
        "sample() as i32", "fn sample", "define!()", "define!();");
}

#[test]
fn a_macro_generated_methods_call_site_is_the_member_invocation() {
    check_site("macro_rules! define_method { () => { fn sample() -> u8 { tracked(12) } } }\nstruct S;\nimpl S {\n    define_method!();\n}",
        "S::sample() as i32", "fn sample", "define_method!()", "    define_method!();");
}

// A closure gives the whole-program census a live owner row. Its value is the
// empty environment. Only the direct const fn call supplies the initializer's value.
#[test]
fn a_const_initializers_call_site_uses_the_constant() {
    check_site("const SAMPLE: u8 = { let _ = || (); tracked(10) };",
        "SAMPLE as i32", "const SAMPLE", "tracked(10)", "const SAMPLE");
}

#[test]
fn a_static_initializers_call_site_uses_the_static() {
    check_site("static SAMPLE: u8 = { let _ = || (); tracked(11) };",
        "SAMPLE as i32", "static SAMPLE", "tracked(11)", "static SAMPLE");
}

#[test]
fn pure_initializers_place_their_calls_without_a_runtime_function_row() {
    let inspect = |space: &'static str, shift: u32| {
        let text = Box::leak(format!("{SITE_HEAD}{space}const C: u8 = tracked(1);\nstatic S: u8 = tracked(2);\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 {{ let _ = C; S as i32 }}").into_boxed_str());
        with_programs(text, move |names, whole, lazy| {
            ["C", "S"].map(|name| {
                let (lib, _, _) = names.items(0).find(|&(lib, _, _)| names.name_of(lib) == Some(name)).expect("initializer");
                let key = checker_of(lib);
                let (_, checked) = lazy.check_one(key).expect("check initializer as a body").expect("initializer body");
                let &[call] = checked.callees.column::<0>() else { panic!("one tracked call in {name}") };
                let site = lazy.caller_site(key, call).expect("initializer call site");
                assert!(site.file.ends_with(ROOT));
                let (line, col) = match name {
                    "C" => (1, "const C: u8 = ".len() + 1),
                    _ => (2, "static S: u8 = ".len() + 1),
                };
                let expected = (u32::try_from(SITE_HEAD.lines().count()).expect("source position") + line + shift, u32::try_from(col).expect("column"));
                assert_eq!(whole.source_position(site.item, site.offset), Ok(expected));
                assert_eq!(lazy.source_position(site.item, site.offset), Ok(expected));
                (site.file.to_owned(), site.item, site.offset)
            })
        })
    };
    assert_eq!(inspect("", 0), inspect("\n\n\n", 3));
    println!("const and static initializer calls move by three lines with identical stored sites");
}

#[test]
fn same_program_no_mangle_and_export_name_bind_equally_and_external_c_falls_through() {
    on_checker_stack(|| {
        let caller: &'static str = r#"#![feature(no_core)]
#![no_core]
unsafe extern "C" {
    fn rt_no_mangle() -> i32;
    #[link_name = "rt_custom_sym"]
    fn rt_aliased() -> i32;
    fn external_libc_fn() -> i32;
    fn weak_fallback_fn() -> i32;
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    unsafe { rt_no_mangle() + rt_aliased() + external_libc_fn() + weak_fallback_fn() }
}
"#;
        let provider: &'static str = r#"#![feature(no_core, linkage)]
#![no_core]
mod inner {
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rt_no_mangle() -> i32 { 7 }

    #[unsafe(no_mangle)]
    #[unsafe(export_name = "rt_custom_sym")]
    pub unsafe extern "C" fn impl_custom() -> i32 { 11 }

    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    pub unsafe extern "C" fn weak_fallback_fn() -> i32 { 0 }
}
"#;
        let frame = Frame::new(blaze_mem::tag::Tag::Infer).expect("fixture frame");
        let a = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: ROOT, text: caller }];
        let tc = Toolchain::none(a);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = ProgramTexts::new(&files, ROOT, new, &tc, Panic::Unwind).expect("fixture texts");
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).expect("fixture inputs");
        let app = inputs.crates()[0];
        let crates = [
            CrateInput { deps: &[("provider", 1)], ..app },
            CrateInput {
                name: "provider",
                key: CrateItemKey(ContentId::of("export binding fixture crate", b"provider")),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root: "/provider/src/lib.rs",
                shown_from: "/provider",
                deps: &[],
                ..app
            },
        ];
        let roots = [(app.root, caller), (crates[1].root, provider)];
        let names = resolve_crates(&crates, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("fixture names");
        let lib = |krate, name| names.items(krate).map(|(k, _, _)| k).find(|&k| names.name_of(k) == Some(name)).expect("named item");
        let main = lib(0, "main");
        let entry = checker_of(main);
        let decl_nm = checker_of(lib(0, "rt_no_mangle"));
        let decl_alias = checker_of(lib(0, "rt_aliased"));
        let decl_ext = checker_of(lib(0, "external_libc_fn"));
        let decl_weak = checker_of(lib(0, "weak_fallback_fn"));
        let def_nm = checker_of(lib(1, "rt_no_mangle"));
        let def_custom = checker_of(lib(1, "impl_custom"));

        let whole = Front2Program::new(&names, &frame, &files, a).expect("whole program");
        let log = frame.alloc(Log::new(&["ladder", "provider"], a));
        let kept = keep(&names, &frame, a);
        let records = frame.alloc(Records::new(frame.alloc_slice_copy(&[crates[0].key, crates[1].key]), kept, log, &frame, a));
        let mut lazy = LazyProgram::from_records(records, &frame, &[0], Some(entry), a).expect("lazy program");
        lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let (li, _) = lazy.check_one(entry).expect("lazy check main").expect("main has a body");
        let wi = whole.entry().expect("whole main");

        let mut ground = PortableTys::new_in(a);
        // Strong Rust exports resolve identically in whole and lazy to their Rust definitions and become FnKind::Free.
        assert_eq!(whole.resolve(wi, decl_nm, List::EMPTY, &mut ground).expect("whole no_mangle"), (def_nm, List::EMPTY));
        assert_eq!(lazy.resolve(li, decl_nm, List::EMPTY, &mut ground).expect("lazy no_mangle"), (def_nm, List::EMPTY));
        assert_eq!(whole.resolve(wi, decl_alias, List::EMPTY, &mut ground).expect("whole export_name"), (def_custom, List::EMPTY));
        assert_eq!(lazy.resolve(li, decl_alias, List::EMPTY, &mut ground).expect("lazy export_name"), (def_custom, List::EMPTY));

        let check_row = |front: &dyn FrontEnd, key, want_kind, want_sym: &str| {
            let idx = front.fn_index(key).expect("tabled fn");
            let f = front.function(idx).expect("indexed function row");
            assert_eq!((f.kind, f.symbol), (want_kind, want_sym));
        };
        check_row(&whole, decl_nm, FnKind::Free, "");
        check_row(&lazy, decl_nm, FnKind::Free, "");
        check_row(&whole, decl_alias, FnKind::Free, "");
        check_row(&lazy, decl_alias, FnKind::Free, "");

        // External C symbol and weak-only Rust definition fall through to FnKind::Foreign.
        check_row(&whole, decl_ext, FnKind::Foreign, "external_libc_fn");
        check_row(&lazy, decl_ext, FnKind::Foreign, "external_libc_fn");
        check_row(&whole, decl_weak, FnKind::Foreign, "weak_fallback_fn");
        check_row(&lazy, decl_weak, FnKind::Foreign, "weak_fallback_fn");

        // BodyCheck and LazyProgram both record NameCell::Exports for every crate in scope (Rule 21).
        let recorder = Recorder::new(RecorderOpts { alloc: a });
        let view = Tables::new(TablesOpts { records, impls: None, lang_crates: &[0], reads: &recorder });
        let planned = Planned {
            name: Name::new(Kind::BodyCheck, main.0),
            phase: Phase::new(Stage::Bodies, 0),
            source: ABSENT,
            file: Name::new(Kind::FileItems, ABSENT),
        };
        let body = BodyFrame {
            frame: &frame, alloc: a, plant_drop: None, cost: None, needs: blaze_ladder::front2::heads::NeedsMet::All,
            heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None,
        };
        let filed = check_body(view, &Task { planned, key: Key(ABSENT) }, &body, kept, blaze_own::testing::heap().shared())
            .expect("caller BodyCheck read list");
        for c in crates {
            let exports = TableRead::Names(NameCell::Exports { krate: c.key.prefix() });
            assert!(lazy.export_binding_reads(entry).contains(&exports), "lazy main must record Exports read in {}", c.name);
            assert!(filed.reads.contains(&exports), "BodyCheck must retain Exports read of {}", c.name);
        }
        assert!(records.errors().is_empty(), "record reads: {:?}", records.errors());
    });
}

#[test]
fn duplicate_exported_symbol_is_refused_deterministically_in_whole_and_lazy() {
    on_checker_stack(|| {
        let caller: &'static str = r#"#![feature(no_core)]
#![no_core]
unsafe extern "C" {
    fn dup_sym() -> i32;
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    unsafe { dup_sym() }
}
"#;
        let provider: &'static str = r#"#![feature(no_core)]
#![no_core]
mod a { #[unsafe(no_mangle)] pub unsafe extern "C" fn dup_sym() -> i32 { 1 } }
mod b { #[unsafe(export_name = "dup_sym")] pub unsafe extern "C" fn other() -> i32 { 2 } }
"#;
        let frame = Frame::new(blaze_mem::tag::Tag::Infer).expect("fixture frame");
        let a = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: ROOT, text: caller }];
        let tc = Toolchain::none(a);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = ProgramTexts::new(&files, ROOT, new, &tc, Panic::Unwind).expect("fixture texts");
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).expect("fixture inputs");
        let app = inputs.crates()[0];
        let crates = [
            CrateInput { deps: &[("provider", 1)], ..app },
            CrateInput {
                name: "provider",
                key: CrateItemKey(ContentId::of("dup export fixture crate", b"provider")),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root: "/provider/src/lib.rs",
                shown_from: "/provider",
                deps: &[],
                ..app
            },
        ];
        let roots = [(app.root, caller), (crates[1].root, provider)];
        let names = resolve_crates(&crates, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("fixture names");
        let main = names.items(0).map(|(k, _, _)| k).find(|&k| names.name_of(k) == Some("main")).expect("main");
        let entry = checker_of(main);

        let whole = Front2Program::new(&names, &frame, &files, a);
        let log = frame.alloc(Log::new(&["ladder", "provider"], a));
        let kept = keep(&names, &frame, a);
        let records = frame.alloc(Records::new(frame.alloc_slice_copy(&[crates[0].key, crates[1].key]), kept, log, &frame, a));
        let mut lazy = LazyProgram::from_records(records, &frame, &[0], Some(entry), a).expect("lazy program");
        lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let checked = lazy.check_one(entry);

        let Err(Front2Refusal::Unchecked { class: wc, first: wd, .. }) = whole else {
            panic!("whole front must refuse duplicate exported symbol");
        };
        let Err(RunError::Front2(Front2Refusal::Lazy(blaze_ladder::front2::program::lazy::LazyRefusal::Row { refusal, .. }))) = checked else {
            panic!("lazy front must refuse duplicate exported symbol: got {checked:?}");
        };
        let Front2Refusal::Unchecked { class: lc, first: ld, .. } = *refusal else {
            panic!("lazy refusal must carry Unchecked payload: got {refusal:?}");
        };
        assert_eq!(wc, lc);
        assert_eq!(wd, ld);
        assert!(wd.contains("dup_sym") && wd.contains("defined twice"), "unexpected refusal detail: {wd}");
    });
}

#[test]
fn wasm_import_module_and_mismatched_arity_externs_stay_foreign() {
    on_checker_stack(|| {
        let caller: &'static str = r#"#![feature(no_core)]
#![no_core]
#[link(wasm_import_module = "blaze_seed")]
unsafe extern "C" {
    fn unlink(path: *const u8, len: usize) -> i32;
    fn same_arity_host(x: i32) -> i32;
}
unsafe extern "C" {
    fn mismatch_arity(a: i32, b: i32) -> i32;
    fn matched_rt(x: i32) -> i32;
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    #[link(wasm_import_module = "wasi_snapshot_preview1")]
    unsafe extern "C" {
        fn local_host(x: i32) -> i32;
    }
    let p = 0usize as *const u8;
    unsafe {
        unlink(p, 0) + same_arity_host(1) + local_host(2) + mismatch_arity(3, 4) + matched_rt(5)
    }
}
"#;
        let provider: &'static str = r#"#![feature(no_core)]
#![no_core]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn unlink(_path: *const u8) -> i32 { 10 }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn same_arity_host(_x: i32) -> i32 { 20 }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn local_host(_x: i32) -> i32 { 30 }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mismatch_arity(_a: i32) -> i32 { 40 }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn matched_rt(x: i32) -> i32 { x + 50 }
"#;
        let frame = Frame::new(blaze_mem::tag::Tag::Infer).expect("fixture frame");
        let a = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: ROOT, text: caller }];
        let tc = Toolchain::none(a);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = ProgramTexts::new(&files, ROOT, new, &tc, Panic::Unwind).expect("fixture texts");
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).expect("fixture inputs");
        let app = inputs.crates()[0];
        let crates = [
            CrateInput { deps: &[("provider", 1)], ..app },
            CrateInput {
                name: "provider",
                key: CrateItemKey(ContentId::of("wasm import fixture crate", b"provider")),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root: "/provider/src/lib.rs",
                shown_from: "/provider",
                deps: &[],
                ..app
            },
        ];
        let roots = [(app.root, caller), (crates[1].root, provider)];
        let names = resolve_crates(&crates, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("fixture names");
        let lib = |krate, name| names.items(krate).map(|(k, _, _)| k).find(|&k| names.name_of(k) == Some(name)).expect("named item");
        let main = lib(0, "main");
        let entry = checker_of(main);
        let decl_unlink = checker_of(lib(0, "unlink"));
        let decl_same_arity_host = checker_of(lib(0, "same_arity_host"));
        let decl_mismatch = checker_of(lib(0, "mismatch_arity"));
        let decl_matched = checker_of(lib(0, "matched_rt"));
        let def_matched = checker_of(lib(1, "matched_rt"));

        let whole = Front2Program::new(&names, &frame, &files, a).expect("whole program");
        let log = frame.alloc(Log::new(&["ladder", "provider"], a));
        let kept = keep(&names, &frame, a);
        let records = frame.alloc(Records::new(frame.alloc_slice_copy(&[crates[0].key, crates[1].key]), kept, log, &frame, a));
        let mut lazy = LazyProgram::from_records(records, &frame, &[0], Some(entry), a).expect("lazy program");
        lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let (li, checked) = lazy.check_one(entry).expect("lazy check main").expect("main has a body");
        let wi = whole.entry().expect("whole main");

        let decl_local_host = *checked
            .callees
            .column::<1>()
            .iter()
            .find(|&&k| k != decl_unlink && k != decl_same_arity_host && k != decl_mismatch && k != decl_matched)
            .expect("body-local wasm import callee");

        let check_row = |front: &dyn FrontEnd, key, want_kind, want_sym: &str| {
            let idx = front.fn_index(key).expect("tabled fn");
            let f = front.function(idx).expect("indexed function row");
            assert_eq!((f.kind, f.symbol), (want_kind, want_sym));
        };
        // Module-level wasm_import_module (both mismatched and identical arity) stay Foreign.
        check_row(&whole, decl_unlink, FnKind::Foreign, "unlink");
        check_row(&lazy, decl_unlink, FnKind::Foreign, "unlink");
        check_row(&whole, decl_same_arity_host, FnKind::Foreign, "same_arity_host");
        check_row(&lazy, decl_same_arity_host, FnKind::Foreign, "same_arity_host");
        // Body-local wasm_import_module stays Foreign even with identical arity.
        check_row(&whole, decl_local_host, FnKind::Foreign, "local_host");
        check_row(&lazy, decl_local_host, FnKind::Foreign, "local_host");
        // Plain extern with mismatched parameter count stays Foreign rather than misbinding.
        check_row(&whole, decl_mismatch, FnKind::Foreign, "mismatch_arity");
        check_row(&lazy, decl_mismatch, FnKind::Foreign, "mismatch_arity");

        // Plain extern with matching arity still binds to the same-program Rust export.
        let mut ground = PortableTys::new_in(a);
        assert_eq!(whole.resolve(wi, decl_matched, List::EMPTY, &mut ground).expect("whole matched_rt"), (def_matched, List::EMPTY));
        assert_eq!(lazy.resolve(li, decl_matched, List::EMPTY, &mut ground).expect("lazy matched_rt"), (def_matched, List::EMPTY));
        check_row(&whole, decl_matched, FnKind::Free, "");
        check_row(&lazy, decl_matched, FnKind::Free, "");
        assert!(records.errors().is_empty(), "record reads: {:?}", records.errors());
    });
}

#[test]
fn export_override_crates_take_precedence_and_preserve_duplicate_refusals() {
    on_checker_stack(|| {
        let app_src: &'static str = r#"#![feature(no_core)]
#![no_core]
unsafe extern "C" {
    fn rt_getenv() -> i32;
    fn rt_other() -> i32;
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    unsafe { rt_getenv() + rt_other() }
}
"#;
        let base_rt_src: &'static str = r#"#![feature(no_core)]
#![no_core]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rt_getenv() -> i32 { 1 }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rt_other() -> i32 { 2 }
"#;
        let shim_a_src: &'static str = r#"#![feature(no_core)]
#![no_core]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rt_getenv() -> i32 { 10 }
"#;
        let shim_b_src: &'static str = r#"#![feature(no_core)]
#![no_core]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rt_getenv() -> i32 { 20 }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rt_other() -> i32 { 30 }
"#;
        let frame = Frame::new(blaze_mem::tag::Tag::Infer).expect("fixture frame");
        let a = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: ROOT, text: app_src }];
        let tc = Toolchain::none(a);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = ProgramTexts::new(&files, ROOT, new, &tc, Panic::Unwind).expect("fixture texts");
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).expect("fixture inputs");
        let app = inputs.crates()[0];
        let lib_implicit = blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib);
        let crates = [
            // Crate 0 depends only on base_rt (crate 1), NOT on shim_a (crate 2) or shim_b (crate 3).
            CrateInput { deps: &[("base_rt", 1)], ..app },
            CrateInput {
                name: "base_rt",
                key: CrateItemKey(ContentId::of("override fixture crate", b"base_rt")),
                implicit: lib_implicit,
                root: "/base_rt/src/lib.rs",
                shown_from: "/base_rt",
                deps: &[],
                ..app
            },
            CrateInput {
                name: "shim_a",
                key: CrateItemKey(ContentId::of("override fixture crate", b"shim_a")),
                implicit: lib_implicit,
                root: "/shim_a/src/lib.rs",
                shown_from: "/shim_a",
                deps: &[],
                ..app
            },
            CrateInput {
                name: "shim_b",
                key: CrateItemKey(ContentId::of("override fixture crate", b"shim_b")),
                implicit: lib_implicit,
                root: "/shim_b/src/lib.rs",
                shown_from: "/shim_b",
                deps: &[],
                ..app
            },
        ];
        let roots = [
            (app.root, app_src),
            (crates[1].root, base_rt_src),
            (crates[2].root, shim_a_src),
            (crates[3].root, shim_b_src),
        ];
        let names = resolve_crates(&crates, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("fixture names");
        let lib = |krate, name| names.items(krate).map(|(k, _, _)| k).find(|&k| names.name_of(k) == Some(name)).expect("named item");
        let entry = checker_of(lib(0, "main"));
        let decl_getenv = checker_of(lib(0, "rt_getenv"));
        let decl_other = checker_of(lib(0, "rt_other"));
        let base_getenv = checker_of(lib(1, "rt_getenv"));
        let base_other = checker_of(lib(1, "rt_other"));
        let shim_a_getenv = checker_of(lib(2, "rt_getenv"));

        let log = frame.alloc(Log::new(&["ladder", "base_rt", "shim_a", "shim_b"], a));
        let kept = keep(&names, &frame, a);
        let keys = frame.alloc_slice_copy(&[crates[0].key, crates[1].key, crates[2].key, crates[3].key]);
        let records = frame.alloc(Records::new(keys, kept, log, &frame, a));

        // An unlinked sysroot crate can supply lang rows. Its exports stay out of the
        // program even when the same symbol exists in a workspace dependency.
        let mut ordinary = LazyProgram::from_records(records, &frame, &[0, 2], Some(entry), a).expect("lang rows from shim_a");
        ordinary.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let (li, _) = ordinary.check_one(entry).expect("lazy check main").expect("main has a body");
        let mut ground = PortableTys::new_in(a);
        assert_eq!(ordinary.resolve(li, decl_getenv, List::EMPTY, &mut ground).expect("workspace getenv"), (base_getenv, List::EMPTY));

        // Replacing shim_b must also remove it from the link roots or its rt_other
        // would still conflict with base_rt. Only shim_a overrides rt_getenv.
        let mut lazy = LazyProgram::from_records(records, &frame, &[0], Some(entry), a).expect("lazy program");
        lazy.set_export_override_crates(&[3]);
        lazy.set_export_override_crates(&[2]);
        lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let (li, _) = lazy.check_one(entry).expect("lazy check main").expect("main has a body");
        let mut ground = PortableTys::new_in(a);
        assert_eq!(lazy.resolve(li, decl_getenv, List::EMPTY, &mut ground).expect("override getenv"), (shim_a_getenv, List::EMPTY));
        assert_eq!(lazy.resolve(li, decl_other, List::EMPTY, &mut ground).expect("fallback other"), (base_other, List::EMPTY));

        // Two injected overrides still conflict.
        let mut ov_dup = LazyProgram::from_records(records, &frame, &[0], Some(entry), a).expect("override dup lazy");
        ov_dup.set_export_override_crates(&[2, 3]);
        ov_dup.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let err = ov_dup.check_one(entry);
        let Err(RunError::Front2(Front2Refusal::Lazy(blaze_ladder::front2::program::lazy::LazyRefusal::Row { refusal, .. }))) = err else {
            panic!("duplicate strong `rt_getenv` inside override_crates must refuse, got {err:?}");
        };
        let Front2Refusal::Unchecked { first, .. } = *refusal else {
            panic!("expected Unchecked payload, got {refusal:?}");
        };
        assert!(first.contains("rt_getenv") && first.contains("defined twice"), "unexpected refusal: {first}");

        assert!(records.errors().is_empty(), "record reads: {:?}", records.errors());

        // Give the app a real second dependency. With shim_a injected, only rt_other
        // conflicts. Without injection, linking shim_a directly conflicts on rt_getenv.
        let duplicate = |dep: (&'static str, usize), overrides: &[usize], symbol: &str| {
            let deps = [("base_rt", 1), dep];
            let mut linked = crates;
            linked[0].deps = &deps;
            linked[0].key = CrateItemKey(ContentId::of("override fixture app with dependency", dep.0.as_bytes()));
            let names = resolve_crates(&linked, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("linked names");
            let main = names.items(0).map(|(k, _, _)| k).find(|&k| names.name_of(k) == Some("main")).expect("linked main");
            let entry = checker_of(main);
            let log = frame.alloc(Log::new(&["ladder", "base_rt", "shim_a", "shim_b"], a));
            let kept = keep(&names, &frame, a);
            let keys = frame.alloc_slice_copy(&linked.map(|c| c.key));
            let records = frame.alloc(Records::new(keys, kept, log, &frame, a));
            let mut lazy = LazyProgram::from_records(records, &frame, &[0], Some(entry), a).expect("linked program");
            lazy.set_export_override_crates(overrides);
            lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
            let err = lazy.check_one(entry);
            let Err(RunError::Front2(Front2Refusal::Lazy(blaze_ladder::front2::program::lazy::LazyRefusal::Row { refusal, .. }))) = err else {
                panic!("duplicate strong `{symbol}` must refuse, got {err:?}");
            };
            let Front2Refusal::Unchecked { first, .. } = *refusal else {
                panic!("expected Unchecked payload, got {refusal:?}");
            };
            assert!(first.contains(symbol) && first.contains("defined twice"), "unexpected refusal: {first}");
            assert!(records.errors().is_empty(), "record reads: {:?}", records.errors());
        };
        duplicate(("shim_a", 2), &[], "rt_getenv");
        duplicate(("shim_b", 3), &[2], "rt_other");
    });
}

/// Regression & Rule 54 / Rule 23 proof for Linux AArch64 `symbol lookup error: undefined symbol: __rust_enable_lse`:
///
/// 1. `std::sys::configure_builtins::RUST_LSE_INIT` (`.init_array.90` static -> local `init_lse`
///    -> in-body `unsafe extern "C" { fn __rust_enable_lse(); }`) and sibling `compiler_builtins`
///    runtime builtins (`__rust_divhc3`, `__powitf2`, `__aarch64_cas4_acq_rel`, `sqrtf128`,
///    `fmaximum`) bind cleanly in BOTH `Front2Program` and `LazyProgram` to `compiler_builtins`'s
///    `#[unsafe(no_mangle)] #[linkage = "weak"]` wrappers (`FnKind::Free`, empty foreign symbol).
/// 2. Controls stay unbound (`FnKind::Foreign`):
///    - standard C99 `libm` fallbacks in `compiler_builtins` (`fma`, `roundeven`) yield to
///      `libm.so.6` / `seam_rules::libm_float_intrinsic`;
///    - weak `#[linkage = "weak"]` definitions in non-`compiler_builtins` crates stay unbound;
///    - a strong Rust export overrides `compiler_builtins`'s weak definition.
/// 3. Compiling the program (`main` + `.init_array.90` `RUST_LSE_INIT`) via `Maker` into Linux
///    AArch64 code records and exporting via `blaze_export::export(..., Platform::LinuxArm64, ...)`
///    produces a valid ELF with `DT_INIT_ARRAY`, ZERO undefined `__rust_enable_lse` (or sibling
///    compiler_builtins runtime) symbols in `.dynsym`, while keeping `fma` in `.dynsym`.
#[test]
fn compiler_builtins_weak_runtime_exports_bind_and_export_clean_linux_elf() {
    on_checker_stack(|| {
        let app_src: &'static str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "pointee_sized"]
trait PointeeSized {}
#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}
#[lang = "sized"]
trait Sized: MetaSized {}
#[lang = "copy"]
trait Copy {}
impl Copy for i32 {}
impl Copy for u32 {}
impl Copy for f64 {}
impl Copy for u8 {}

unsafe extern "Rust" {
    fn __rust_divhc3(a: u32, b: u32) -> u32;
}
unsafe extern "C" {
    fn __powitf2(a: u32, b: i32) -> u32;
    fn __aarch64_cas4_acq_rel(expected: u32, desired: u32) -> u32;
    fn sqrtf128(x: u32) -> u32;
    fn fmaximum(a: f64, b: f64) -> f64;
    fn fma(x: f64, y: f64, z: f64) -> f64;
    fn roundeven(x: f64) -> f64;
    fn __non_cb_weak_rt() -> i32;
}

#[unsafe(link_section = ".init_array.90")]
static RUST_LSE_INIT: extern "C" fn() = {
    extern "C" fn init_lse() {
        unsafe extern "C" {
            fn __rust_enable_lse();
        }
        unsafe {
            __rust_enable_lse();
        }
    }
    init_lse
};

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    unsafe {
        let a = __rust_divhc3(1, 2);
        let b = __powitf2(a, 3);
        let c = __aarch64_cas4_acq_rel(b, 4);
        let d = sqrtf128(c);
        let _m = fmaximum(1.0, 2.0);
        let _f = fma(1.0, 2.0, 3.0);
        let _r = roundeven(1.5);
        let _u = __non_cb_weak_rt();
        if d == 0 { 1 } else { 0 }
    }
}
"#;
        // Mirrors `library/compiler-builtins/compiler-builtins/src/macros.rs` (`intrinsics!`):
        // outer mangled `pub extern fn` + inner `mod $name { #[unsafe(no_mangle)] #[linkage = "weak"] }`.
        let cb_src: &'static str = r#"#![feature(no_core, linkage)]
#![no_core]

static mut HAVE_LSE_ATOMICS: u8 = 0;

pub extern "C" fn __rust_enable_lse() {
    unsafe { HAVE_LSE_ATOMICS = 1; }
}
mod __rust_enable_lse {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn __rust_enable_lse() {
        super::__rust_enable_lse()
    }
}

pub extern "Rust" fn __rust_divhc3(a: u32, b: u32) -> u32 { a + b }
mod __rust_divhc3 {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "Rust" fn __rust_divhc3(a: u32, b: u32) -> u32 {
        super::__rust_divhc3(a, b)
    }
}

pub extern "C" fn __powitf2(a: u32, _b: i32) -> u32 { a }
mod __powitf2 {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn __powitf2(a: u32, b: i32) -> u32 {
        super::__powitf2(a, b)
    }
}

pub extern "C" fn __aarch64_cas4_acq_rel(expected: u32, _desired: u32) -> u32 { expected }
mod __aarch64_cas4_acq_rel {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn __aarch64_cas4_acq_rel(expected: u32, desired: u32) -> u32 {
        super::__aarch64_cas4_acq_rel(expected, desired)
    }
}

pub extern "C" fn sqrtf128(x: u32) -> u32 { x }
mod sqrtf128 {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn sqrtf128(x: u32) -> u32 {
        super::sqrtf128(x)
    }
}

pub extern "C" fn fmaximum(a: f64, _b: f64) -> f64 { a }
mod fmaximum {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn fmaximum(a: f64, b: f64) -> f64 {
        super::fmaximum(a, b)
    }
}

// Standard C99 libm fallbacks in compiler_builtins: MUST stay unbound and yield to libm / intrinsics.
pub extern "C" fn fma(x: f64, _y: f64, _z: f64) -> f64 { x }
mod fma {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn fma(x: f64, y: f64, z: f64) -> f64 {
        super::fma(x, y, z)
    }
}

pub extern "C" fn roundeven(x: f64) -> f64 { x }
mod roundeven {
    #[unsafe(no_mangle)]
    #[linkage = "weak"]
    extern "C" fn roundeven(x: f64) -> f64 {
        super::roundeven(x)
    }
}
"#;
        // Non-compiler_builtins crate with a weak `__*` definition: MUST stay unbound.
        let other_src: &'static str = r#"#![feature(no_core, linkage)]
#![no_core]

#[unsafe(no_mangle)]
#[linkage = "weak"]
pub extern "C" fn __non_cb_weak_rt() -> i32 { 0 }
"#;
        // Strong override crate: strong `__rust_enable_lse` must beat compiler_builtins' weak one.
        let strong_override_src: &'static str = r#"#![feature(no_core)]
#![no_core]

#[unsafe(no_mangle)]
pub extern "C" fn __rust_enable_lse() {}
"#;

        let frame = Frame::new(blaze_mem::tag::Tag::Infer).expect("fixture frame");
        let a = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: ROOT, text: app_src }];
        let tc = Toolchain::none(a);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = ProgramTexts::new(&files, ROOT, new, &tc, Panic::Unwind).expect("fixture texts");
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).expect("fixture inputs");
        let app = inputs.crates()[0];
        let crates = [
            CrateInput { deps: &[("compiler_builtins", 1), ("other_rt", 2)], ..app },
            CrateInput {
                name: "compiler_builtins",
                key: CrateItemKey(ContentId::of("cb weak export fixture", b"compiler_builtins")),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root: "/compiler_builtins/src/lib.rs",
                shown_from: "/compiler_builtins",
                deps: &[],
                ..app
            },
            CrateInput {
                name: "other_rt",
                key: CrateItemKey(ContentId::of("cb weak export fixture", b"other_rt")),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root: "/other_rt/src/lib.rs",
                shown_from: "/other_rt",
                deps: &[],
                ..app
            },
            CrateInput {
                name: "strong_lse",
                key: CrateItemKey(ContentId::of("cb weak export fixture", b"strong_lse")),
                implicit: blaze_unit_graph::implicit(user.edition, &blaze_unit_graph::UnitKind::Lib),
                root: "/strong_lse/src/lib.rs",
                shown_from: "/strong_lse",
                deps: &[],
                ..app
            },
        ];
        let roots = [
            (app.root, app_src),
            (crates[1].root, cb_src),
            (crates[2].root, other_src),
            (crates[3].root, strong_override_src),
        ];
        let names = resolve_crates(&crates, Sysroot::default(), &FixtureFiles(&roots), &Serial, blaze_own::testing::bump()).expect("fixture names");
        let lib = |krate, name| {
            names
                .items(krate)
                .map(|(k, _, _)| k)
                .find(|&k| names.name_of(k) == Some(name) && names.kind_of_item(k) == Some(blaze_surface::ItemKind::Function))
                .unwrap_or_else(|| panic!("named fn `{name}` in crate {krate}"))
        };
        let lib_static = |krate, name| {
            names
                .items(krate)
                .map(|(k, _, _)| k)
                .find(|&k| names.name_of(k) == Some(name) && names.kind_of_item(k) == Some(blaze_surface::ItemKind::Static))
                .unwrap_or_else(|| panic!("named static `{name}` in crate {krate}"))
        };
        // Inside compiler_builtins, pick the inner `#[unsafe(no_mangle)]` wrapper fn.
        let cb_wrapper = |name| {
            names
                .items(1)
                .map(|(k, _, _)| k)
                .find(|&k| {
                    names.kind_of_item(k) == Some(blaze_surface::ItemKind::Function)
                        && names.name_of(k) == Some(name)
                        && names.text_of(k).is_some_and(|t| t.text.contains("no_mangle"))
                })
                .unwrap_or_else(|| panic!("no_mangle wrapper `{name}` in compiler_builtins"))
        };

        let main_key = checker_of(lib(0, "main"));
        let rust_lse_init_key = checker_of(lib_static(0, "RUST_LSE_INIT"));

        // 1. Verify Front2Program & LazyProgram agree on every compiler_builtins weak runtime symbol
        //    AND every negative control (fma, roundeven, non-compiler_builtins weak).
        let whole = Front2Program::new(&names, &frame, &files, a).expect("whole program");
        let log = frame.alloc(Log::new(&["ladder", "compiler_builtins", "other_rt", "strong_lse"], a));
        let kept = keep(&names, &frame, a);
        let crate_keys = frame.alloc_slice_copy(&[crates[0].key, crates[1].key, crates[2].key, crates[3].key]);
        let records = frame.alloc(Records::new(crate_keys, kept, log, &frame, a));
        let mut lazy = LazyProgram::from_records(records, &frame, &[0], Some(main_key), a).expect("lazy program");
        lazy.decide_start(blaze_ladder::run::special::MakerStart::ByRule).expect("exported main");
        let (li, _) = lazy.check_one(main_key).expect("lazy check main").expect("main has body");
        let wi = whole.entry().expect("whole main");
        let mut ground = PortableTys::new_in(a);

        for sym in ["__rust_divhc3", "__powitf2", "__aarch64_cas4_acq_rel", "sqrtf128", "fmaximum"] {
            let decl = checker_of(lib(0, sym));
            let def = checker_of(cb_wrapper(sym));
            assert_eq!(whole.resolve(wi, decl, List::EMPTY, &mut ground).expect(sym), (def, List::EMPTY), "whole must bind `{sym}` to compiler_builtins");
            assert_eq!(lazy.resolve(li, decl, List::EMPTY, &mut ground).expect(sym), (def, List::EMPTY), "lazy must bind `{sym}` to compiler_builtins");
            let wf = whole.function(whole.fn_index(decl).expect(sym)).expect("indexed function row");
            let lf = lazy.function(lazy.fn_index(decl).expect(sym)).expect("indexed function row");
            assert_eq!((wf.kind, wf.symbol), (FnKind::Free, ""), "whole `{sym}` must be FnKind::Free");
            assert_eq!((lf.kind, lf.symbol), (FnKind::Free, ""), "lazy `{sym}` must be FnKind::Free");
        }
        // Negative controls: standard C99 libm fallbacks (`fma`, `roundeven`) and non-cb weak stay Foreign!
        for sym in ["fma", "roundeven", "__non_cb_weak_rt"] {
            let decl = checker_of(lib(0, sym));
            let wf = whole.function(whole.fn_index(decl).expect(sym)).expect("indexed function row");
            let lf = lazy.function(lazy.fn_index(decl).expect(sym)).expect("indexed function row");
            assert_eq!((wf.kind, wf.symbol), (FnKind::Foreign, sym), "whole control `{sym}` must stay FnKind::Foreign");
            assert_eq!((lf.kind, lf.symbol), (FnKind::Foreign, sym), "lazy control `{sym}` must stay FnKind::Foreign");
        }
        // Strong override control: when `strong_lse` (crate 3) is linked alongside `compiler_builtins`,
        // strong `__rust_enable_lse` wins over `compiler_builtins`'s weak definition.
        let strong_def = lib(3, "__rust_enable_lse");
        let cb_lse_def = cb_wrapper("__rust_enable_lse");
        assert_eq!(
            blaze_ladder::front2::export_shim::definition(&names, &[0], "__rust_enable_lse", Some((0, false)), a),
            Ok(Some(cb_lse_def)),
            "without strong override, __rust_enable_lse binds to compiler_builtins weak wrapper"
        );
        assert_eq!(
            blaze_ladder::front2::export_shim::definition(&names, &[0, 3], "__rust_enable_lse", Some((0, false)), a),
            Ok(Some(strong_def)),
            "strong Rust export must beat compiler_builtins weak wrapper"
        );

        // 2. End-to-end Linux AArch64 codegen + ELF export of `main` + `.init_array.90` `RUST_LSE_INIT`:
        //    proves `RUST_LSE_INIT` -> `init_lse()` -> in-body `extern "C" { fn __rust_enable_lse(); }`
        //    AND every sibling compiler_builtins runtime symbol compiles through `Maker` (including
        //    `#[linkage = "weak"]` in `symbols_of`) and exports a Linux AArch64 ELF with ZERO undefined
        //    `__rust_enable_lse` (or sibling compiler_builtins) dynamic symbols!
        struct EveryItem;
        const READS: [blaze_ladder::body_ids::Read; 1] = [blaze_ladder::body_ids::Read { fact: [1; 32], digest: [2; 32] }];
        impl blaze_ladder::body_ids::BodyIds for EveryItem {
            fn body_check(&self, item: ItemKey) -> Option<blaze_ladder::body_ids::BodyId<'_>> {
                Some(blaze_ladder::body_ids::BodyId {
                    key: blaze_ids::Hasher::new("cb weak elf test item").part(&item.0.to_le_bytes()[..]).finish(),
                    reads: &READS,
                })
            }

            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                (*fact == READS[0].fact).then_some(READS[0].digest)
            }

            fn crate_fact(&self, _item: ItemKey) -> Option<blaze_ladder::body_ids::Read> {
                Some(blaze_ladder::body_ids::Read { fact: [8; 32], digest: [9; 32] })
            }
        }
        let producer = blaze_ids::producer::Producers::for_tests(b"cb weak elf").get::<blaze_ids::producer::CodeBuilder>();
        let builder = blaze_ladder::code_records::Builder {
            isa: blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: false, os: blaze_emit::Os::Linux },
            tier: blaze_ladder::code_records::TierName::Reference,
            settings: blaze_ladder::code_records::Settings::baseline(OverflowChecks::Off, Panic::Abort),
            toolchain: blaze_toolchain::ToolchainId([9; 32]),
            producer,
            edition: edition::PackageEdition::of_manifest("2024").expect("edition 2024"),
        };
        let lang_crates: &'static [usize] = &[0];
        let names_rec = blaze_ladder::run::make_one::NamesRecords {
            records,
            lang_crates,
            frame: &frame,
            body_sources: None,
            impl_shelf: None,
        };
        let mut store = blaze_ladder::code_records::MemoryStore::new_in(a);
        let mut maker = blaze_ladder::run::make_one::Maker::new(names_rec, Some(main_key), &builder, a);
        let mut walk = blaze_ladder::body_ids::Walk::new_in(a);
        let mut main_name = blaze_ladder::body_ids::EntryBuffer::new(blaze_own::cap::Vec::new(), a);
        with alloc = a {
            blaze_ladder::symbols::encode_instance_into(main_key, List::EMPTY, ground.view(), &mut main_name).expect("encode main");
        }
        let main_row = walk.root::<RunError>((main_key, &main_name), 256).expect("root main");
        let init_row = walk.root_static::<RunError>(rust_lse_init_key, 256).expect("root RUST_LSE_INIT");
        walk.run((main_key, &main_name), &EveryItem, &mut store, &builder, &producer, &mut maker, &blaze_ladder::body_ids::EntryForm, 256)
            .unwrap_or_else(|e| panic!("walk run failed: {e}"));
        assert!(records.errors().is_empty(), "record reads after walk: {:?}", records.errors());

        let main_sym = walk.symbol(main_row);
        let init_sym = walk.symbol(init_row);
        let mut exported_fns = Covariant::new(CapVec::<blaze_export::RecordFunction<'_>>::new(), a);
        let mut exported_data = Covariant::new(CapVec::<blaze_export::Data<'_>>::new(), a);
        for r in 0..walk.len() {
            let key = walk.key(r).unwrap_or_else(|| panic!("row {r} missing code key"));
            let entry_bytes = blaze_ladder::code_records::entry_of(&store, key).expect("read store").expect("entry bytes");
            let sym = walk.symbol(r);
            match walk.kind(r) {
                blaze_ladder::body_ids::RowKind::Instance => {
                    let view = blaze_ladder::code_records::EntryView::read(entry_bytes).expect("entry view");
                    with alloc = a {
                        exported_fns.push(blaze_export::RecordFunction { symbol: sym, record: view.record, tier: blaze_export::Tier::Fast });
                    }
                }
                blaze_ladder::body_ids::RowKind::Static => {
                    let se = blaze_ladder::code_records::statics::StaticEntryView::read(entry_bytes).expect("static entry");
                    let dv = se.datum;
                    let mut words = Covariant::new(CapVec::<blaze_export::DataWord>::new(), a);
                    for wi in 0..dv.words() {
                        let w = dv.word(wi);
                        let target = if w.target == u32::MAX {
                            None
                        } else {
                            let idx = usize::try_from(w.target).expect("target idx");
                            Some(dv.target(idx))
                        };
                        with alloc = a {
                            words.push(blaze_export::DataWord { at: w.at, target, addend: w.addend });
                        }
                    }
                    let place = match dv.place() {
                        blaze_code::datum::Place::ReadOnly => blaze_export::DataPlace::ReadOnly,
                        blaze_code::datum::Place::Writable => blaze_export::DataPlace::Writable,
                        blaze_code::datum::Place::Zeroed { len } => blaze_export::DataPlace::Zeroed { len },
                    };
                    let align = u32::try_from(dv.align()).expect("datum align");
                    let words_slice = frame.alloc_slice_copy(words.as_slice());
                    with alloc = a {
                        exported_data.push(blaze_export::Data {
                            target: blaze_code::record::Target { space: blaze_code::record::Space::Static, symbol: sym },
                            bytes: dv.bytes(),
                            align,
                            words: words_slice,
                            outside: &[],
                            place,
                        });
                    }
                }
                blaze_ladder::body_ids::RowKind::ThreadLocal => panic!("unexpected thread local"),
            }
        }
        let inits = [blaze_export::InitStatic { symbol: init_sym, priority: Some(90) }];
        let program_in = blaze_export::RecordsProgramIn {
            name: "linux-lse-test",
            functions: exported_fns.as_slice(),
            data: exported_data.as_slice(),
            entry: blaze_export::Entry::CMain { main: main_sym },
            panic: blaze_export::Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &inits,
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let mut elf_bytes = Covariant::new(CapVec::new(), a);
        blaze_export::export_records_par_into_sink_with_slots(
            &program_in,
            &[],
            blaze_export::Platform::LinuxArm64,
            blaze_export::IncrementalLayoutConfig::COMPACT,
            &mut blaze_export::VecImageSink::new(&mut elf_bytes, a),
            a,
            &blaze_export::SequentialExportRunner,
        )
        .expect("in-memory ELF sink is infallible")
        .expect("Linux AArch64 ELF export");
        let elf_facts = blaze_export::check::elf(&elf_bytes).expect("exported Linux AArch64 ELF must validate");
        assert!(elf_facts.init_array.is_some_and(|(_, sz)| sz == 8), "DT_INIT_ARRAY must contain RUST_LSE_INIT (8 bytes): {:?}", elf_facts.init_array);

        // Parse ELF `.dynsym` + `.dynstr` and assert ZERO undefined compiler_builtins runtime symbols!
        let u16_at = |at: usize| u16::from_le_bytes(elf_bytes[at..at + 2].try_into().expect("u16"));
        let u32_at = |at: usize| u32::from_le_bytes(elf_bytes[at..at + 4].try_into().expect("u32"));
        let u64_at = |at: usize| u64::from_le_bytes(elf_bytes[at..at + 8].try_into().expect("u64"));
        let phoff = usize::try_from(u64_at(32)).expect("e_phoff");
        let phnum = usize::from(u16_at(56));
        let mut loads = std::vec::Vec::new();
        let mut dyn_ph = None;
        for k in 0..phnum {
            let p = phoff + 56 * k;
            let kind = u32_at(p);
            let off = u64_at(p + 8);
            let va = u64_at(p + 16);
            let filesz = u64_at(p + 32);
            if kind == 1 {
                loads.push((off, va, filesz));
            } else if kind == 2 {
                dyn_ph = Some((off, filesz));
            }
        }
        let vaddr_to_off = |va: u64| -> usize {
            let l = loads.iter().find(|l| va >= l.1 && va < l.1 + l.2).expect("vaddr in PT_LOAD");
            usize::try_from(l.0 + (va - l.1)).expect("file offset")
        };
        let (dyn_off, dyn_len) = dyn_ph.expect("PT_DYNAMIC");
        let (mut strtab, mut strsz, mut symtab, mut hash_va) = (0u64, 0u64, 0u64, 0u64);
        let mut off = usize::try_from(dyn_off).expect("dyn_off");
        let dyn_end = off + usize::try_from(dyn_len).expect("dyn_len");
        while off < dyn_end {
            let (tag, val) = (u64_at(off), u64_at(off + 8));
            if tag == 0 {
                break;
            }
            match tag {
                4 => hash_va = val,
                5 => strtab = val,
                6 => symtab = val,
                10 => strsz = val,
                _ => {}
            }
            off += 16;
        }
        let str_off = vaddr_to_off(strtab);
        let str_len = usize::try_from(strsz).expect("strsz");
        let dynstr = &elf_bytes[str_off..str_off + str_len];
        let hash_off = vaddr_to_off(hash_va);
        let nsyms = usize::try_from(u32_at(hash_off + 4)).expect("nchain");
        let sym_off = vaddr_to_off(symtab);
        let mut undef_dynsyms = std::vec::Vec::new();
        for s in 1..nsyms {
            let at = sym_off + 24 * s;
            let st_name = usize::try_from(u32_at(at)).expect("st_name");
            let st_shndx = u16_at(at + 6);
            if st_shndx == 0 {
                let end = dynstr[st_name..].iter().position(|&b| b == 0).expect("nul");
                let name = core::str::from_utf8(&dynstr[st_name..st_name + end]).expect("utf8");
                undef_dynsyms.push(name);
            }
        }
        for must_be_resolved in ["__rust_enable_lse", "__rust_divhc3", "__powitf2", "__aarch64_cas4_acq_rel", "sqrtf128", "fmaximum"] {
            assert!(
                !undef_dynsyms.contains(&must_be_resolved),
                "Linux AArch64 ELF must NOT leave `{must_be_resolved}` as an undefined dynamic symbol; got {undef_dynsyms:?}"
            );
        }
        assert!(
            undef_dynsyms.contains(&"fma"),
            "control: standard libm `fma` must stay an undefined dynamic import; got {undef_dynsyms:?}"
        );
        assert!(
            undef_dynsyms.contains(&"__non_cb_weak_rt"),
            "control: non-compiler_builtins weak symbol must stay an undefined dynamic import; got {undef_dynsyms:?}"
        );
    });
}
