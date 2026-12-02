//! The BODY of an item a macro wrote resolves its paths by its words' marks (drive.md, "A token
//! keeps its mark"; blaze-lower `lower_body_expanding_marked`), over the solved names and over the
//! records alike.
//!
//! The Reference, "Macros By Example", Hygiene: `$crate` names "the crate where the macro was
//! defined". The names library writes an item an expansion holds as text, another crate's
//! `$crate` as the word `crate`, that crate kept only in the word's mark (blaze-scope crate_roots
//! `root_mark`). A body lowered from that text alone reads `crate` as the crate that expands it:
//! `blaze run` on hello world refused bstd's `main!` (crates/blaze-std/src/entry.rs writes
//! `$crate::launch_body!(..)` into `fn main`) with "Macro path `crate:: launch_body`, segment 0:
//! not found", and tempo's 1,067 derived bodies (`<impl crate::default::Default for
//! TempoOverrides>::default`, body `crate::default::Default::default()`) were checked in the
//! user's crate.
//!
//! Rows, each checked over both sources:
//! - (i) `in_body`: `dep::outer!()` in a fn body, `outer` writing `$crate::inner!()`, `inner`
//!   `7u8`: the body checks clean as a `u8`.
//! - (ii) `by_item` and `by_item_stmt`: `dep::outer_item!(..)` in item position writing `pub fn ..()
//!   -> u8 { $crate::inner!() }` and `pub fn ..() { $crate::inner!(); }` (bstd's entry shape):
//!   both check clean.
//! - (iii) `default` of `#[derive(Default)] pub struct Overrides`: checks with no diagnostic (needs
//!   the installed toolchain under `$HOME/.blaze/toolchain`, as tests/front2_records.rs).
//!
//! THE CONTROL is in the program itself: its root defines its own `#[macro_export] macro_rules!
//! inner` writing `only_the_wrong_inner_names_this`, which names nothing. Read without the mark,
//! (ii)'s `crate::inner!()` finds the program's `inner` and its body is E0425
//! (`UnresolvedPath`); (iii)'s `crate::default` is not found in the program's crate.
//!
//! What it prints when it passes:
//! ```text
//! front2_token_mark_bodies names: in_body: clean; by_item: clean; by_item_stmt: clean
//! front2_token_mark_bodies records: in_body: clean; by_item: clean; by_item_stmt: clean
//! test macro_written_bodies_resolve_by_their_marks ... ok
//! front2_token_mark_bodies names: main: clean
//! front2_token_mark_bodies records: main: clean
//! test macro_written_local_items_resolve_by_their_marks ... ok
//! front2_token_mark_bodies names: default: clean
//! front2_token_mark_bodies records: default: clean
//! test a_derived_body_checks_in_its_derive_s_crate ... ok
//! ```

#![feature(allocator_api)]

use std::collections::HashMap;

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate, syntax_of};
use blaze_ladder::front2::Front2;
use blaze_ladder::front2::body::{BodyError, lower_fn, lower_member};
use blaze_ladder::front2::check::{BuildOrder, CheckFail, Records as Check, check_body, eval_len};
use blaze_ladder::front2::consts::Consts;
use blaze_ladder::front2::heads::{HeadError, Store, Want};
use blaze_ladder::front2::index::Index;
use blaze_ladder::front2::keys::{Keys, MemberKind, checker_of};
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::front2::spell::Spelling;
use blaze_ladder::front2::types::Why;
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::resolve::{Ns, Paths};
use blaze_lower::scoped::Prepares;
use blaze_own::Alloc;
use blaze_scope::expansion_origins::OriginsError;
use blaze_scope::graph::Sysroot;
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, aligned, resolve_crates};
use blaze_scope::task::Serial;
use blaze_scope::{items_record, names_record};
use blaze_surface::ItemDetail;
use blaze_unit_graph::implicit;
use edition::PackageEdition;

const DEP: &str = "#![feature(no_core, lang_items)]
#![no_core]

#[lang = \"sized\"]
pub trait Sized {}

#[macro_export]
macro_rules! inner { () => { 7u8 } }

#[macro_export]
macro_rules! outer { () => { $crate::inner!() } }

#[macro_export]
macro_rules! outer_item {
    ($name:ident) => { pub fn $name() -> u8 { $crate::inner!() } };
    (stmt $name:ident) => { pub fn $name() { $crate::inner!(); } };
}
";

const ROOT: &str = "#![feature(no_core)]
#![no_core]
#![no_main]

#[macro_export]
macro_rules! inner { () => { only_the_wrong_inner_names_this } }

pub fn in_body() -> u8 { dep::outer!() }

dep::outer_item!(by_item);
dep::outer_item!(stmt by_item_stmt);
";

const ROOT_PATH: &str = "/marks/src/main.rs";
const DEP_PATH: &str = "/dep/src/lib.rs";

struct Files<'t> {
    root: &'t str,
    dep: &'t str,
}

impl<'t> SourceTexts<'t> for Files<'t> {
    fn read(&self, krate: usize, path: &str) -> Option<&'t str> {
        match (krate, path) {
            (0, ROOT_PATH) => Some(self.root),
            (1, DEP_PATH) => Some(self.dep),
            _ => None,
        }
    }
}

fn leak(s: &str) -> &'static str {
    Box::leak(s.to_string().into_boxed_str())
}

/// The records and texts as kept after the solve, each expansion's origin column with its text:
/// the loader serves the marks (tests/front2_records.rs `Kept`, its origins too).
struct Kept {
    names: Vec<&'static [u8]>,
    items: Vec<&'static [u8]>,
    files: Vec<HashMap<String, &'static str>>,
    expansions: Vec<HashMap<ItemKey, &'static str>>,
    origins: Vec<HashMap<ItemKey, &'static [u8]>>,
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

    fn expansion(&self, krate: usize, call: ItemKey) -> Option<LoadedExpansion<'static>> {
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

/// The origin column an expansion's text keeps: empty for a text that keeps none by design.
fn made_origins(call: ItemKey, origins: &Result<&[u8], OriginsError>) -> &'static [u8] {
    match origins {
        Ok(bytes) => Box::leak(bytes.to_vec().into_boxed_slice()),
        Err(OriginsError::Rewritten { .. } | OriginsError::Unplaced { .. }) => &[],
        Err(e) => panic!("the origins of expansion {call:x}: {e:?}"),
    }
}

/// Every record and text of the solve, kept.
fn kept_of(names: &Names<'_>) -> Kept {
    let g = Alloc::global();
    let mut kept = Kept { names: Vec::new(), items: Vec::new(), files: Vec::new(), expansions: Vec::new(), origins: Vec::new() };
    for c in names.crates().iter() {
        kept.names.push(aligned(&names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("the names record of `{}`: {e:?}", c.name)), blaze_own::testing::bump()));
        kept.items.push(aligned(&items_record::encode_with(c, names, g).unwrap_or_else(|e| panic!("the items record of `{}`: {e:?}", c.name)), blaze_own::testing::bump()));
        kept.files.push(c.files.iter().map(|f| (f.package.as_str().to_string(), leak(f.text))).collect());
        kept.expansions.push(c.expansions.iter().filter_map(|(call, e)| e.made.map(|m| (*call, leak(m.text)))).collect());
        kept.origins.push(c.expansions.iter().filter_map(|(call, e)| e.made.as_ref().map(|m| (*call, made_origins(*call, &m.origins)))).collect());
    }
    kept
}

/// A reader over `kept` alone, leaked: a `Records` borrows itself for its whole life.
fn reader(keys: &'static [CrateItemKey], crate_names: &'static [&'static str], kept: Kept) -> (&'static Records<'static>, &'static blaze_mem::Frame) {
    let frame: &'static blaze_mem::Frame = Box::leak(Box::new(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the records reader's frame")));
    let log: &'static Log<'static> = Box::leak(Box::new(Log::new(crate_names, Alloc::global())));
    let load: &'static Kept = Box::leak(Box::new(kept));
    (Box::leak(Box::new(Records::new(keys, load, log, frame, Alloc::global()))), frame)
}

/// A body to check: a free fn, or a member fn of an impl.
#[derive(Clone, Copy)]
enum Asked {
    Free(ItemKey),
    Member { impl_: ItemKey, name: &'static str },
}

/// `f` lowered and checked over `names`: `clean`, or what refused it. ONE function over both
/// sources: what differs between two calls is the source alone.
fn checked<'n, S: NamesSource<'n> + Copy>(names: S, prepared: &'n Prepares<'n>, keys: &mut Keys, index: &Index<'n>, store: &mut Store<'n>, f: Asked) -> String {
    let lowered = match f {
        Asked::Free(key) => match store.ensure(names, keys, Want::Fn(key)) {
            Ok(()) => lower_fn(names, prepared, keys, store, key),
            Err(e) => return format!("no head: {e:?}"),
        },
        // The member by front2's own key (keys.rs `member_key`: its container, kind and name),
        // filed when the impl's head is made; the names library's member key is another key.
        Asked::Member { impl_, name } => match store.ensure(names, keys, Want::Impl(impl_)) {
            Ok(()) => match keys.filed_member(checker_of(impl_), MemberKind::Fn, name) {
                Some(member) => lower_member(names, prepared, keys, store, member),
                None => return format!("impl {impl_:x}'s head files no fn `{name}`"),
            },
            Err(e) => return format!("no impl head: {e:?}"),
        },
    };
    let body = match lowered {
        Ok(body) => body,
        Err(e) => return format!("does not lower: {e}"),
    };
    let view = body.lowered.view();
    let spell = Spelling::of(&view).expect("the body's spelling");
    let scope = body.scope(&spell);
    let mut buckets = None;
    let mut check = Check { names, keys, index, store, buckets: &mut buckets, order: BuildOrder::AsAsked, consts: None };
    let said = match check_body(&mut check, &body, &scope) {
        Ok(done) if done.diags.is_empty() => "clean".to_string(),
        Ok(done) => format!("Ok with diagnostics {:?}", done.diags),
        Err(CheckFail::Diags { diags, .. }) => format!("diagnostics {diags:?}"),
        Err(other) => format!("{other:?}"),
    };
    said.chars().take(300).collect()
}

/// Each row's body over `names`: `name: said`, and the rows that did not check clean.
fn rows<'n, S: NamesSource<'n> + Copy>(names: S, index: &Index<'n>, keys: &mut Keys, frame: &'n blaze_mem::Frame, sized: Option<ItemKey>, fns: &[(&str, Asked)], failed: &mut Vec<String>) -> String {
    let prepared = Prepares::new_in(blaze_own::testing::bump());
    let mut store = Store::new(sized, frame, Alloc::global());
    let mut said = Vec::new();
    for &(name, f) in fns {
        let got = checked(names, prepared, keys, index, &mut store, f);
        if got != "clean" {
            failed.push(format!("{name}: {got}"));
        }
        said.push(format!("{name}: {got}"));
    }
    said.join("; ")
}

fn marks_crates<'a>(cfg: &'a [(&'a str, Option<&'a str>)]) -> [CrateInput<'a>; 2] {
    let rust = PackageEdition { syntax: edition::Edition::Edition2024, blaze: None };
    let lib = implicit(rust, &blaze_unit_graph::UnitKind::Lib);
    [
        CrateInput {
            name: "marks",
            key: CrateItemKey(ContentId::of("front2_token_mark_bodies program", b"marks")),
            edition: syntax_of(rust),
            implicit: lib,
            root: ROOT_PATH,
            shown_from: "/marks/",
            features: &[],
            deps: &[("dep", 1)],
            cfg,
            script: None,
        },
        CrateInput {
            name: "dep",
            key: CrateItemKey(ContentId::of("front2_token_mark_bodies test crate", b"dep")),
            edition: syntax_of(rust),
            implicit: lib,
            root: DEP_PATH,
            shown_from: "/dep/",
            features: &[],
            deps: &[],
            cfg,
            script: None,
        },
    ]
}

/// The invariant: macro-written item bodies resolve paths by their tokens' hygiene marks identically over solved names and over stored records.
/// (i) and (ii) over the solved names, then over the records of the same solve.
///
/// Prints `front2_token_mark_bodies names: in_body: clean; by_item: clean; by_item_stmt: clean`,
/// the same line for `records`, and `test macro_written_bodies_resolve_by_their_marks ... ok`.
#[test]
fn macro_written_bodies_resolve_by_their_marks() {
    let tc = Toolchain::none(Alloc::global());
    let cfg = tc.program_cfg(blaze_build::Panic::Unwind);
    let crates = marks_crates(&cfg);
    let crate_names: &'static [&'static str] = &["marks", "dep"];
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let files = Files { root: ROOT, dep: DEP };
    let names = resolve_crates(&crates, Sysroot::default(), &files, &Serial, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let fn_of = |name: &str| Paths { names: &names }.path(names.root(0), false, &[name], Ns::Value).unwrap_or_else(|e| panic!("`{name}` from the program's root: {e:?}")).key;
    let fns = [("in_body", Asked::Free(fn_of("in_body"))), ("by_item", Asked::Free(fn_of("by_item"))), ("by_item_stmt", Asked::Free(fn_of("by_item_stmt")))];
    let mut failed = Vec::new();

    let sources = [SourceFile { path: "src/main.rs", text: ROOT }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the test's frame");
    let solved = {
        let mut front = Front2::new(&names, &frame, &sources, Alloc::global()).unwrap_or_else(|e| panic!("front2: {e}"));
        rows(&names, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed)
    };
    println!("front2_token_mark_bodies names: {solved}");

    let (records, frame) = reader(keys, crate_names, kept_of(&names));
    let mut front = Front2::from_records(records, frame, &[0, 1], blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let over_records = rows(records, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed);
    println!("front2_token_mark_bodies records: {over_records}");
    let errors: Vec<String> = records.errors().iter().map(|e| e.to_string()).collect();
    assert!(errors.is_empty(), "the records filed {errors:?}");
    assert!(failed.is_empty(), "bodies that did not check clean: {failed:?}");
}

/// [`Kept`] with each expansion read counted by (crate, call).
struct Counted {
    kept: Kept,
    reads: std::cell::RefCell<HashMap<(usize, ItemKey), u32>>,
}

impl Load<'static> for Counted {
    fn names(&self, krate: usize) -> Option<&'static [u8]> {
        self.kept.names(krate)
    }

    fn items(&self, krate: usize) -> Option<&'static [u8]> {
        self.kept.items(krate)
    }

    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'static str> {
        self.kept.file(krate, path)
    }

    fn expansion(&self, krate: usize, call: ItemKey) -> Option<LoadedExpansion<'static>> {
        *self.reads.borrow_mut().entry((krate, call)).or_insert(0) += 1;
        self.kept.expansion(krate, call)
    }
}

/// (ii)'s two macro-written bodies checked over one records opening on a counting loader: the
/// reads of each expansion, the origin columns opened, and what each body said.
fn counted_reads(planted: bool) -> (Vec<((usize, ItemKey), u32)>, u64, String) {
    let tc = Toolchain::none(Alloc::global());
    let cfg = tc.program_cfg(blaze_build::Panic::Unwind);
    let crates = marks_crates(&cfg);
    let crate_names: &'static [&'static str] = &["marks", "dep"];
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let files = Files { root: ROOT, dep: DEP };
    let names = resolve_crates(&crates, Sysroot::default(), &files, &Serial, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let fn_of = |name: &str| Paths { names: &names }.path(names.root(0), false, &[name], Ns::Value).unwrap_or_else(|e| panic!("`{name}` from the program's root: {e:?}")).key;
    let fns = [("by_item", Asked::Free(fn_of("by_item"))), ("by_item_stmt", Asked::Free(fn_of("by_item_stmt")))];
    let frame: &'static blaze_mem::Frame = Box::leak(Box::new(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the records reader's frame")));
    let log: &'static Log<'static> = Box::leak(Box::new(Log::new(crate_names, Alloc::global())));
    let load: &'static Counted = Box::leak(Box::new(Counted { kept: kept_of(&names), reads: std::cell::RefCell::new(HashMap::new()) }));
    let records: &'static Records<'static> = Box::leak(Box::new(Records::new(keys, load, log, frame, Alloc::global())));
    if planted {
        records.plant_reread_origins();
    }
    let mut front = Front2::from_records(records, frame, &[0, 1], blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let mut failed = Vec::new();
    let said = rows(records, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed);
    assert!(failed.is_empty(), "bodies that did not check clean: {failed:?}");
    let errors: Vec<String> = records.errors().iter().map(|e| e.to_string()).collect();
    assert!(errors.is_empty(), "the records filed {errors:?}");
    let reads: Vec<((usize, ItemKey), u32)> = load.reads.borrow().iter().map(|(at, n)| (*at, *n)).collect();
    (reads, records.opened().origins, said)
}

/// F4 (rule 77, work once): ONE read of an expansion's record serves its text and its origins.
/// The records' loader keeps the origin parts each text read brought (front2 source.rs
/// `OriginParts`) and `text_marks` takes them there, so each expansion a body or its marks read
/// is read once per records opening, however many of its texts' marks are asked.
///
/// THE CONTROL (rule 23, the cause removed): `Records::plant_reread_origins` puts back the second
/// read F4 removed (`text_marks` asks the loader again for the parts); every expansion whose
/// marks were asked is then read twice (at least the `opened` ones), and the bodies still check
/// clean, so only the count tells the two apart.
///
/// Prints `text and marks: N expansions read once each, M origin columns opened; planted: M read
/// twice` and ok.
#[test]
fn an_expansion_s_text_and_its_marks_are_one_read() {
    let (reads, opened, said) = counted_reads(false);
    assert_eq!(said, "by_item: clean; by_item_stmt: clean");
    assert!(opened >= 1, "the macro-written bodies resolve by their marks, so at least one origin column is opened: {opened}");
    assert!(!reads.is_empty(), "the bodies' expansions are read through the loader");
    assert!(reads.iter().all(|(_, n)| *n == 1), "one read per expansion per records opening: {reads:?}");

    let (planted, planted_opened, planted_said) = counted_reads(true);
    assert_eq!(planted_said, said, "the plant changes no answer, only the reads");
    assert_eq!(planted_opened, opened);
    let twice = planted.iter().filter(|(_, n)| *n == 2).count() as u64;
    // Every marks ask reads again under the plant, a text with no column too, and an opened
    // column is one marks ask: at least the opened ones are read twice.
    assert!(twice >= opened, "control: with the second read planted, each expansion whose marks were opened is read twice: {planted:?}");
    assert!(planted.iter().all(|(_, n)| *n <= 2), "control: no read past the planted one: {planted:?}");
    println!("text and marks: {} expansions read once each, {opened} origin columns opened; planted: {twice} read twice", reads.len());
}

const WIDTH_DEP: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#[lang = "pointee_sized"] pub trait PointeeSized {}
#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang = "sized"] pub trait Sized: MetaSized {}

pub struct Width<const N: usize>;
pub fn width<const N: usize>() -> Width<N> { Width }
pub struct Make;
impl Make {
    pub fn width<const N: usize>(self) -> Width<N> { Width }
}
pub const fn measure(n: usize) -> usize { n }
#[macro_export]
macro_rules! width {
    ($n:literal) => {{
        const INPUT: usize = $n;
        $crate::width::<{ $crate::measure(INPUT) }>()
    }};
}
"#;

const WIDTH_ROOT: &str = "#![feature(no_core)]
#![no_core]
const INPUT: usize = 11;
const fn measure(_: usize) -> usize { 7 }
fn widths() -> (dep::Width<3>, dep::Width<5>) {
    (dep::width!(3), dep::width!(5))
}
";

/// The ordinary body-const driver: evaluate each requested constant, then check the
/// instantiated types. A refusal or a lowerer gap must fail both the test and its controls.
fn width_diagnostics<'n, S: NamesSource<'n>>(front: &mut Front2<'n, S>, item: ItemKey) -> Vec<&'static str> {
    let names = front.names;
    let prepared = Prepares::new_in(blaze_own::testing::bump());
    let mut store = Store::new(front.index.lang("sized"), front.frame, Alloc::global());
    let mut buckets = None;
    let mut consts = Consts::new_in(blaze_own::testing::heap().alloc());
    let mut records = Check { names, keys: &mut front.keys, index: &front.index, store: &mut store, buckets: &mut buckets, order: BuildOrder::AsAsked, consts: Some((&mut consts, prepared)) };
    // At most one fresh request per width plus the final lowering.
    for _ in 0..3 {
        match lower_fn(names, prepared, records.keys, records.store, item) {
            Ok(body) => {
                let view = body.lowered.view();
                let spell = Spelling::of(&view).expect("the widths body's spelling");
                let scope = body.scope(&spell);
                return match check_body(&mut records, &body, &scope) {
                    Ok(done) => done.diags.iter().map(|d| d.code.code()).collect(),
                    Err(CheckFail::Diags { diags, .. }) => diags.iter().map(|(code, _, _)| code.code()).collect(),
                    Err(error) => panic!("checking the two widths: {error}"),
                };
            }
            Err(BodyError::Convert { why: Some(Why::NeedConst(c, _)), .. } | BodyError::Head { error: HeadError::Item(_, Why::NeedConst(c, _)), .. }) => {
                eval_len(&mut records, c).unwrap_or_else(|error| panic!("evaluating the length {c:x}: {error}"));
            }
            Err(error) => panic!("lowering the two widths: {error}"),
        }
    }
    panic!("lowering did not finish after evaluating both widths")
}

fn check_widths(dep: &str, planted: bool) {
    let tc = Toolchain::none(Alloc::global());
    let cfg = tc.program_cfg(blaze_build::Panic::Unwind);
    let crates = marks_crates(&cfg);
    let files = Files { root: WIDTH_ROOT, dep };
    let names = resolve_crates(&crates, Sysroot::default(), &files, &Serial, blaze_own::testing::bump()).expect("resolve marks and dep");
    let item = Paths { names: &names }.path(names.root(0), false, &["widths"], Ns::Value).expect("the widths function").key;
    let sources = [SourceFile { path: "src/main.rs", text: WIDTH_ROOT }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the widths frame");
    let mut front = Front2::new(&names, &frame, &sources, Alloc::global()).unwrap_or_else(|e| panic!("front2: {e}"));
    let from_names = width_diagnostics(&mut front, item);
    let keys = Vec::leak(crates.iter().map(|c| c.key).collect());
    let (records, frame) = reader(keys, &["marks", "dep"], kept_of(&names));
    let mut front = Front2::from_records(records, frame, &[0, 1], blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let from_records = width_diagnostics(&mut front, item);
    assert_eq!(from_names, from_records, "both sources must agree on the widths");
    assert!(records.errors().is_empty(), "the scope and mark records must be readable");
    if planted {
        assert!(!from_names.is_empty() && from_names.iter().all(|&d| d == "E0308"), "wrong widths must be type mismatches: {from_names:?}");
    } else {
        assert!(from_names.is_empty(), "the dependency's measure yields the two block-local widths 3 and 5: {from_names:?}");
    }
}

#[test]
fn an_expanded_anonymous_const_keeps_its_crate_and_block() {
    check_widths(WIDTH_DEP, false);
    println!("anonymous const: widths 3 and 5 check over names and records");
}

#[test]
fn a_method_const_argument_keeps_the_expansion_block() {
    check_widths(&WIDTH_DEP.replace("$crate::width::<", "$crate::Make.width::<"), false);
    println!("method const arguments: widths 3 and 5 check over names and records");
}

#[test]
fn the_oracle_catches_the_callers_measure_and_the_module_input() {
    // Simulate discarding the definition-site root, then resolving INPUT outside its block.
    // Every other token, including the generic call and its expansion sites, stays the same.
    check_widths(&WIDTH_DEP.replace("$crate::measure(INPUT)", "crate::measure(INPUT)"), true);
    check_widths(&WIDTH_DEP.replace("$crate::measure(INPUT)", "$crate::measure(crate::INPUT)"), true);
    println!("anonymous const: caller measure and module input each give E0308");
}

const LOCAL_DEP: &str = "#![feature(no_core, lang_items)]
#![no_core]

#[lang = \"sized\"]
pub trait Sized {}

pub struct T;

#[macro_export]
macro_rules! noop { () => {} }

#[macro_export]
macro_rules! tail { () => { struct Z; static N: $crate::T = $crate::T; let _n = &N; $crate::noop!(); } }

#[macro_export]
macro_rules! entry {
    () => {
        fn main() { static M: $crate::T = $crate::T; fn inner(_: &$crate::T) {} struct L(#[allow(dead_code)] $crate::T); inner(&M); let _l = L($crate::T); $crate::tail!(); }
    };
}
";

const LOCAL_ROOT: &str = "#![feature(no_core)]
#![no_core]

dep::entry!();
";

const LOCAL_ROOT_PATH: &str = "/locals/src/main.rs";
const LOCAL_DEP_PATH: &str = "/ldep/src/lib.rs";

struct LocalFiles;

impl<'t> SourceTexts<'t> for LocalFiles {
    fn read(&self, krate: usize, path: &str) -> Option<&'t str> {
        match (krate, path) {
            (0, LOCAL_ROOT_PATH) => Some(LOCAL_ROOT),
            (1, LOCAL_DEP_PATH) => Some(LOCAL_DEP),
            _ => None,
        }
    }
}

/// The local items of a `main` another crate's macro wrote resolve their `$crate` paths by their
/// marks, over the solved names and over the records. `dep::entry!()` writes `main` with a local
/// `static M: $crate::T`, `fn inner(_: &$crate::T)` and `struct L($crate::T)` (written in main's
/// own text: R1's `Enclosing::marks`; `L` also lands in the block's module, blaze-scope
/// resolve.rs `make_blocks`, whose text keeps the body's marks moved by `module_text`'s copies),
/// and the statement call `$crate::tail!()`, whose `static N: $crate::T` is a row a call INSIDE
/// the body wrote: its text a copy into the frame, its marks made with it (front2 locals.rs
/// `Locals::keep`, `View::marks_in`, `mark_site::column_of_copy`). The program defines no `T`,
/// `tail`, `noop` or `inner`: a `crate` read as the program's names nothing.
///
/// Without `make_blocks`' moved column, the block module's `crate::T` (L's field) and
/// `crate::noop!()` (in `tail!`'s statements) are not found in `locals` and the names line is
/// not `main: clean`. Without the copy's column, `N`'s head reads `crate::T` in `locals` and
/// `main` does not lower. The `Expand` trait's `path_mark` (blaze-lower driver.rs) is reached
/// only by `lower_file`, not by front2, so this test does not cover it.
///
/// Prints `front2_token_mark_bodies names: main: clean`, the same line for `records`, and
/// `test macro_written_local_items_resolve_by_their_marks ... ok`.
#[test]
fn macro_written_local_items_resolve_by_their_marks() {
    let tc = Toolchain::none(Alloc::global());
    let cfg = tc.program_cfg(blaze_build::Panic::Unwind);
    let rust = PackageEdition { syntax: edition::Edition::Edition2024, blaze: None };
    let lib = implicit(rust, &blaze_unit_graph::UnitKind::Lib);
    let deps: [(&str, usize); 1] = [("dep", 1)];
    let crates = [
        CrateInput {
            name: "locals",
            key: CrateItemKey(ContentId::of("front2_token_mark_bodies locals program", b"locals")),
            edition: syntax_of(rust),
            implicit: lib,
            root: LOCAL_ROOT_PATH,
            shown_from: "/locals/",
            features: &[],
            deps: &deps,
            cfg: &cfg,
            script: None,
        },
        CrateInput {
            name: "dep",
            key: CrateItemKey(ContentId::of("front2_token_mark_bodies locals dep", b"dep")),
            edition: syntax_of(rust),
            implicit: lib,
            root: LOCAL_DEP_PATH,
            shown_from: "/ldep/",
            features: &[],
            deps: &[],
            cfg: &cfg,
            script: None,
        },
    ];
    let crate_names: &'static [&'static str] = &["locals", "dep"];
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let names = resolve_crates(&crates, Sysroot::default(), &LocalFiles, &Serial, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let main = Paths { names: &names }.path(names.root(0), false, &["main"], Ns::Value).unwrap_or_else(|e| panic!("`main` from the program's root: {e:?}")).key;
    let fns = [("main", Asked::Free(main))];
    let mut failed = Vec::new();

    let sources = [SourceFile { path: "src/main.rs", text: LOCAL_ROOT }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the test's frame");
    let solved = {
        let mut front = Front2::new(&names, &frame, &sources, Alloc::global()).unwrap_or_else(|e| panic!("front2: {e}"));
        rows(&names, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed)
    };
    println!("front2_token_mark_bodies names: {solved}");

    let (records, frame) = reader(keys, crate_names, kept_of(&names));
    let mut front = Front2::from_records(records, frame, &[0, 1], blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let over_records = rows(records, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed);
    println!("front2_token_mark_bodies records: {over_records}");
    let errors: Vec<String> = records.errors().iter().map(|e| e.to_string()).collect();
    assert!(errors.is_empty(), "the records filed {errors:?}");
    assert!(failed.is_empty(), "bodies that did not check clean: {failed:?}");
}

/// The derived `default` of `#[derive(Default)]` (whose body is `crate::default::Default::default()`
/// in the impl's text, `crate` core's by its mark), over the solved names and over the records.
///
/// Prints `front2_token_mark_bodies names: default: clean`, the same line for `records`, and
/// `test a_derived_body_checks_in_its_derive_s_crate ... ok`.
#[test]
fn a_derived_body_checks_in_its_derive_s_crate() {
    const MAIN: &str = "#[derive(Default)]
pub struct Overrides {
    pub a: u8,
    pub b: bool,
}

fn main() {}
";
    let home = std::env::var("HOME").expect("HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let files = [("/derived/src/main.rs".to_string(), MAIN.to_string())];
    let edition = PackageEdition::of_manifest("blaze-2026.11").expect("a known edition");
    let user = UserCrate { name: "derived", dir: "/derived/", root: "/derived/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let crate_names: &'static [&'static str] = Vec::leak(crates.iter().map(|c| leak(c.name)).collect());
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let position = |name: &str| crate_names.iter().position(|n| *n == name);
    let lang_crates: Vec<usize> = [Some(0), position("core"), position("alloc"), position("std"), position("bstd"), position("blaze_std")].into_iter().flatten().collect();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));

    // The one impl of the program (the derive's), and its `default`.
    let impls: Vec<ItemKey> = names.items(0).map(|(key, _, _)| key).filter(|&key| NamesSource::detail_of(&names, key).is_some_and(|d| matches!(d, ItemDetail::Impl))).collect();
    let [impl_] = impls.as_slice() else { panic!("the program holds {} impls, not the derive's one: {impls:?}", impls.len()) };
    let fns = [("default", Asked::Member { impl_: *impl_, name: "default" })];
    let mut failed = Vec::new();

    let sources = [SourceFile { path: "src/main.rs", text: MAIN }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the test's frame");
    let solved = {
        let mut front = Front2::new(&names, &frame, &sources, Alloc::global()).unwrap_or_else(|e| panic!("front2: {e}"));
        rows(&names, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed)
    };
    println!("front2_token_mark_bodies names: {solved}");

    let (records, frame) = reader(keys, crate_names, kept_of(&names));
    let mut front = Front2::from_records(records, frame, &lang_crates, blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let over_records = rows(records, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed);
    println!("front2_token_mark_bodies records: {over_records}");
    assert!(failed.is_empty(), "bodies that did not check clean: {failed:?}");
}

/// token-mark-3: a `cfg_aliases!`-shaped macro-generating-macro in a dependency crate invoked
/// inside `fn main()` generates a local `macro_rules! __cfg_aliases_matcher__` whose arms call
/// `$crate::cfg_aliases!(@parser ...)` and `$crate::cfg_aliases!(@cfg_is_set $e)`, alongside
/// `if $crate::cfg_aliases!(...) { emit_line!(stringify!(...)); }` blocks.
///
/// Verifies BOTH `blaze-scope` (creating `__blaze_block_x...` modules with zero
/// `ForeignDollarCrate` notes) AND `front2` lowering/checking over solved `Names` and encoded
/// `Records` (zero `dependency source not read` or `$crate` mis-attribution).
#[test]
fn macro_generated_cfg_aliases_checks_clean_in_front2() {
    const CORE_STUB: &str = "#![feature(no_core, lang_items)]
#![no_core]

#[lang = \"sized\"]
pub trait Sized {}

#[macro_export]
#[rustc_builtin_macro]
macro_rules! stringify { () => {} }

#[macro_export]
macro_rules! emit_line {
    ($fmt:expr, $arg:expr) => {{
        let _a: &str = $fmt;
        let _b: &str = $arg;
    }};
}
";
    const CFG_ALIASES_DEP: &str = "#![feature(no_core)]
#![no_core]

#[macro_export]
macro_rules! cfg_aliases {
    (@with_dollar[$d:tt] $($alias:ident : { $($config:tt)* }),* $(,)?) => {
        macro_rules! __cfg_aliases_matcher__ {
            $(
                ($alias) => { $crate::cfg_aliases!(@parser $($config)*) };
            )*
            ($e:ident) => { $crate::cfg_aliases!(@cfg_is_set $e) };
        }
        $(
            core::emit_line!(\"cargo:rustc-check-cfg=cfg({})\", core::stringify!($alias));
            if $crate::cfg_aliases!(@parser $($config)*) {
                core::emit_line!(\"cargo:rustc-cfg={}\", core::stringify!($alias));
            }
        )*
    };
    (@parser_emit all $({$($grouped:tt)+})+) => {
        ($(
            ($crate::cfg_aliases!(@parser $($grouped)+))
        )&&+)
    };
    (@parser_emit any $({$($grouped:tt)+})+) => {
        ($(
            ($crate::cfg_aliases!(@parser $($grouped)+))
        )||+)
    };
    (@parser_clause $op:ident [$({$($grouped:tt)+})*] [, $($rest:tt)*] $($current:tt)+) => {
        $crate::cfg_aliases!(@parser_clause $op [$({$($grouped)+})* {$($current)+}] [$($rest)*]);
    };
    (@parser_clause $op:ident [$({$($grouped:tt)+})*] [$tok:tt $($rest:tt)*] $($current:tt)*) => {
        $crate::cfg_aliases!(@parser_clause $op [$({$($grouped)+})*] [$($rest)*] $($current)* $tok);
    };
    (@parser_clause $op:ident [$({$($grouped:tt)+})*] [] $($current:tt)+) => {
        $crate::cfg_aliases!(@parser_emit $op $({$($grouped)+})* {$($current)+});
    };
    (@parser all($($tokens:tt)+)) => { $crate::cfg_aliases!(@parser_clause all [] [$($tokens)+]) };
    (@parser any($($tokens:tt)+)) => { $crate::cfg_aliases!(@parser_clause any [] [$($tokens)+]) };
    (@parser not($($tokens:tt)+)) => { !($crate::cfg_aliases!(@parser $($tokens)+)) };
    (@parser target_os = $v:literal) => { true };
    (@parser $alias:ident) => { __cfg_aliases_matcher__!($alias) };
    (@cfg_is_set $e:ident) => {{
        let _name: &str = core::stringify!($e);
        true
    }};
    ($($tt:tt)*) => {
        $crate::cfg_aliases!(@with_dollar[$] $($tt)*);
    };
}
";
    const BUILD_MAIN: &str = "#![feature(no_core)]
#![no_core]
#![no_main]

macro_rules! local_semi {
    () => {
        1u8;
    };
}

pub fn main() {
    cfg_aliases::cfg_aliases! {
        linux: { target_os = \"linux\" },
        my_alias: { linux },
        combined: { all(linux, not(any(my_alias, target_os = \"macos\"))) },
    }
}

pub fn local_semi_err() -> u8 {
    local_semi!()
}
";
    const MAIN_PATH: &str = "/build_app/src/main.rs";
    const CFG_PATH: &str = "/cfg_aliases/src/lib.rs";
    const CORE_PATH: &str = "/core_stub/src/lib.rs";

    struct CfgFiles;
    impl SourceTexts<'static> for CfgFiles {
        fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
            match (krate, path) {
                (0, MAIN_PATH) => Some(BUILD_MAIN),
                (1, CFG_PATH) => Some(CFG_ALIASES_DEP),
                (2, CORE_PATH) => Some(CORE_STUB),
                _ => None,
            }
        }
    }

    let rust = PackageEdition { syntax: edition::Edition::Edition2021, blaze: None };
    let lib = implicit(rust, &blaze_unit_graph::UnitKind::Lib);
    const CFG: &[(&str, Option<&str>)] = &[];
    const APP_DEPS: &[(&str, usize)] = &[("cfg_aliases", 1), ("core", 2)];
    const CFG_DEPS: &[(&str, usize)] = &[("core", 2)];
    let crates = [
        CrateInput {
            name: "build_app",
            key: CrateItemKey(ContentId::of("front2_token_mark_bodies cfg_aliases app", b"build_app")),
            edition: syntax_of(rust),
            implicit: lib,
            root: MAIN_PATH,
            shown_from: "/build_app/",
            features: &[],
            deps: APP_DEPS,
            cfg: CFG,
            script: None,
        },
        CrateInput {
            name: "cfg_aliases",
            key: CrateItemKey(ContentId::of("front2_token_mark_bodies cfg_aliases dep", b"cfg_aliases")),
            edition: syntax_of(rust),
            implicit: lib,
            root: CFG_PATH,
            shown_from: "/cfg_aliases/",
            features: &[],
            deps: CFG_DEPS,
            cfg: CFG,
            script: None,
        },
        CrateInput {
            name: "core",
            key: CrateItemKey(ContentId::of("front2_token_mark_bodies cfg_aliases core", b"core")),
            edition: syntax_of(rust),
            implicit: lib,
            root: CORE_PATH,
            shown_from: "/core_stub/",
            features: &[],
            deps: &[],
            cfg: CFG,
            script: None,
        },
    ];
    let crate_names: &'static [&'static str] = &["build_app", "cfg_aliases", "core"];
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let names = resolve_crates(&crates, Sysroot::default(), &CfgFiles, &Serial, blaze_own::testing::bump())
        .unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    assert!(names.notes(0).is_empty(), "build_app scope notes must be empty: {:?}", names.notes(0));

    let main = Paths { names: &names }
        .path(names.root(0), false, &["main"], Ns::Value)
        .unwrap_or_else(|e| panic!("`main` from root: {e:?}"))
        .key;
    let local_semi_err = Paths { names: &names }
        .path(names.root(0), false, &["local_semi_err"], Ns::Value)
        .unwrap_or_else(|e| panic!("`local_semi_err` from root: {e:?}"))
        .key;
    let fns = [("main", Asked::Free(main))];
    let mut failed = Vec::new();

    let sources = [SourceFile { path: "src/main.rs", text: BUILD_MAIN }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("frame");
    let (solved, local_names_err) = {
        let mut front = Front2::new(&names, &frame, &sources, blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2: {e}"));
        let solved = rows(&names, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed);
        let prepared = Prepares::new_in(blaze_own::testing::bump());
        let mut store = Store::new(front.index.lang("sized"), front.frame, blaze_own::testing::heap().alloc());
        let local_err = checked(&names, prepared, &mut front.keys, &front.index, &mut store, Asked::Free(local_semi_err));
        (solved, local_err)
    };
    println!("front2_token_mark_bodies cfg_aliases names: {solved}; local_semi_err: {local_names_err}");
    assert!(local_names_err.starts_with("does not lower:"), "local macro with trailing `;` must be refused over names: {local_names_err}");

    let (records, frame) = reader(keys, crate_names, kept_of(&names));
    let mut front = Front2::from_records(records, frame, &[0, 1, 2], blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let over_records = rows(records, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &fns, &mut failed);
    let prepared = Prepares::new_in(blaze_own::testing::bump());
    let mut store = Store::new(front.index.lang("sized"), front.frame, blaze_own::testing::heap().alloc());
    let local_records_err = checked(records, prepared, &mut front.keys, &front.index, &mut store, Asked::Free(local_semi_err));
    println!("front2_token_mark_bodies cfg_aliases records: {over_records}; local_semi_err: {local_records_err}");
    assert!(local_records_err.starts_with("does not lower:"), "local macro with trailing `;` must be refused over records: {local_records_err}");
    let errors: Vec<String> = records.errors().iter().map(|e| e.to_string()).collect();
    assert!(errors.is_empty(), "the records filed {errors:?}");
    assert!(failed.is_empty(), "cfg_aliases bodies that did not check clean: {failed:?}");
}

/// End-to-end `CallSite.ctx` hygiene across `blaze-scope` -> `blaze-lower` -> `blaze-ladder`
/// (exact `Snafu` pattern + nested `macro_rules!` -> `#[derive]`, `#[attr]`, item fn-like proc
/// macro, body-level proc macro, plus `def_site`/`mixed_site` negative controls) over BOTH solved
/// `Names` and `Records`.
#[test]
fn call_site_ctx_hygiene_for_macro_generated_derive_attr_fn_like_and_body_calls() {
    use blaze_expand::{
        HostAsk, HostError, HostWhy, MacroDefinition, ProcCall, ProcKind, Produced, Reads,
        TokenOrigin, Transparency, lex,
    };
    use blaze_own::AVec;
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    const PROC_CRATE: &str = "#![no_core]
#[proc_macro_derive(SnafuCallSite)]
pub fn snafu_call_site(input: TokenStream) -> TokenStream { input }
#[proc_macro_derive(SnafuDefSite)]
pub fn snafu_def_site(input: TokenStream) -> TokenStream { input }
#[proc_macro_derive(SnafuMixedSite)]
pub fn snafu_mixed_site(input: TokenStream) -> TokenStream { input }
#[proc_macro_attribute]
pub fn inject_host_read(_attr: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro]
pub fn emit_item_with_host(input: TokenStream) -> TokenStream { input }
#[proc_macro]
pub fn body_read_call_site(input: TokenStream) -> TokenStream { input }
#[proc_macro]
pub fn body_read_def_site(input: TokenStream) -> TokenStream { input }
";

    const DEP_MACROS: &str = "#![feature(no_core, lang_items)]
#![no_core]

#[lang = \"sized\"]
pub trait Sized {}

#[macro_export]
macro_rules! make_err {
    () => {
        #[derive(procs::SnafuCallSite)]
        pub enum TakeoverError {
            ReplicaDown { host: u32 },
        }
    };
}

#[macro_export]
macro_rules! wrap_make_err {
    () => {
        $crate::make_err_nested!();
    };
}

#[macro_export]
macro_rules! make_err_nested {
    () => {
        #[derive(procs::SnafuCallSite)]
        pub enum NestedError {
            ReplicaDown { host: u32 },
        }
    };
}

#[macro_export]
macro_rules! make_err_neg_def {
    () => {
        #[derive(procs::SnafuDefSite)]
        pub enum DefSiteErr {
            ReplicaDown { host: u32 },
        }
    };
}

#[macro_export]
macro_rules! make_err_neg_mixed {
    () => {
        #[derive(procs::SnafuMixedSite)]
        pub enum MixedSiteErr {
            ReplicaDown { host: u32 },
        }
    };
}

#[macro_export]
macro_rules! make_attr_fn {
    () => {
        #[procs::inject_host_read]
        pub fn attr_fn() -> u32 {
            let host: u32 = 11u32;
            0u32
        }
    };
}

#[macro_export]
macro_rules! make_fn_like_item {
    () => {
        procs::emit_item_with_host!(host);
    };
}

#[macro_export]
macro_rules! make_body_macro_fn {
    () => {
        pub fn body_call_ok() -> u32 {
            let host: u32 = 19u32;
            procs::body_read_call_site!()
        }
        pub fn body_call_neg_def() -> u32 {
            let host: u32 = 19u32;
            procs::body_read_def_site!()
        }
    };
}
";

    const APP: &str = "#![feature(no_core)]
#![no_core]
#![no_main]

dep::make_err!();
dep::wrap_make_err!();
dep::make_err_neg_def!();
dep::make_err_neg_mixed!();
dep::make_attr_fn!();
dep::make_fn_like_item!();
dep::make_body_macro_fn!();
";

    const PROC_PATH: &str = "/procs/src/lib.rs";
    const DEP_PATH: &str = "/dep/src/lib.rs";
    const APP_PATH: &str = "/app/src/main.rs";
    const RUNNER: CrateItemKey = CrateItemKey(ContentId([0x5A; 32]));

    struct ProcWorld;
    impl SourceTexts<'static> for ProcWorld {
        fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
            match (krate, path) {
                (0, APP_PATH) => Some(APP),
                (1, DEP_PATH) => Some(DEP_MACROS),
                (2, PROC_PATH) => Some(PROC_CRATE),
                _ => None,
            }
        }

        fn proc_macro_key(&self, krate: usize) -> Option<CrateItemKey> {
            (krate == 2).then_some(RUNNER)
        }

        fn run_proc_macro<'b>(
            &self,
            _: usize,
            def: &MacroDefinition<'_>,
            call: ProcCall<'_>,
            alloc: Alloc<'b>,
        ) -> Result<Produced<'b>, HostError> {
            let refused = HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused };
            let find_tok = |want: &str| -> Option<u32> {
                (0..call.input.len())
                    .find(|&i| call.input.text_at(i) == want)
                    .and_then(|i| u32::try_from(i).ok())
            };
            let emit_with_host_ref = |src: &str, host_idx: u32, ref_transparency: Transparency| -> Result<Produced<'b>, HostError> {
                let tokens = lex(src, blaze_expand::Edition::E2021, alloc).map_err(|_| refused)?;
                let mut origins = AVec::new_in(alloc);
                let mut host_seen = 0u32;
                for i in 0..tokens.len() {
                    if tokens.text_at(i) == "host" {
                        host_seen += 1;
                        if host_seen == 1 {
                            origins.push(TokenOrigin::Input(host_idx));
                        } else {
                            origins.push(TokenOrigin::Made(ref_transparency));
                        }
                    } else {
                        origins.push(TokenOrigin::Made(Transparency::Transparent));
                    }
                }
                Ok(Produced { tokens, origins, reads: Reads::new_in(alloc), diagnostics: AVec::new_in(alloc), text: AVec::new_in(alloc) })
            };
            match (call.kind, def.proc_name()) {
                (ProcKind::Derive, Some(name @ ("SnafuCallSite" | "SnafuDefSite" | "SnafuMixedSite"))) => {
                    let made_t = match name {
                        "SnafuCallSite" => Transparency::Transparent,
                        "SnafuDefSite" => Transparency::Opaque,
                        _ => Transparency::SemiOpaque,
                    };
                    let enum_idx = (0..call.input.len())
                        .find(|&i| call.input.text_at(i) == "enum")
                        .and_then(|i| u32::try_from(i + 1).ok())
                        .ok_or(refused)?;
                    let enum_name = call.input.text_at(usize::try_from(enum_idx).map_err(|_| refused)?);
                    let host_idx = find_tok("host").ok_or(refused)?;
                    let fn_name = match enum_name {
                        "TakeoverError" => "fmt_takeover",
                        "NestedError" => "fmt_nested",
                        "DefSiteErr" => "fmt_def_site",
                        "MixedSiteErr" => "fmt_mixed_site",
                        _ => return Err(refused),
                    };
                    // Emit:
                    //   pub fn <fn_name>(e: &<Enum>) -> u32 {
                    //       match *e { <Enum>::ReplicaDown { ref host } => *host }
                    //   }
                    // where `host` in `ref host` is `TokenOrigin::Input(host_idx)` (exact Snafu
                    // pattern) and `host` in `*host` is `TokenOrigin::Made(made_t)`.
                    let src = format!(
                        "pub fn {fn_name}(e: &{enum_name}) -> u32 {{ match *e {{ {enum_name}::ReplicaDown {{ ref host }} => *host }} }}"
                    );
                    emit_with_host_ref(&src, host_idx, made_t)
                }
                (ProcKind::Attr, Some("inject_host_read")) => {
                    let host_idx = find_tok("host").ok_or(refused)?;
                    emit_with_host_ref(
                        "pub fn attr_fn() -> u32 { let host: u32 = 11u32; host }",
                        host_idx,
                        Transparency::Transparent,
                    )
                }
                (ProcKind::FnLike, Some("emit_item_with_host")) => {
                    let host_idx = find_tok("host").ok_or(refused)?;
                    emit_with_host_ref(
                        "pub fn fn_like_item() -> u32 { let host: u32 = 23u32; host }",
                        host_idx,
                        Transparency::Transparent,
                    )
                }
                (ProcKind::FnLike, Some("body_read_call_site")) => {
                    let tokens = lex("host", blaze_expand::Edition::E2021, alloc).map_err(|_| refused)?;
                    let mut origins = AVec::new_in(alloc);
                    origins.extend(tokens.tokens().iter().map(|_| TokenOrigin::Made(Transparency::Transparent)));
                    Ok(Produced { tokens, origins, reads: Reads::new_in(alloc), diagnostics: AVec::new_in(alloc), text: AVec::new_in(alloc) })
                }
                (ProcKind::FnLike, Some("body_read_def_site")) => {
                    let tokens = lex("host", blaze_expand::Edition::E2021, alloc).map_err(|_| refused)?;
                    let mut origins = AVec::new_in(alloc);
                    origins.extend(tokens.tokens().iter().map(|_| TokenOrigin::Made(Transparency::Opaque)));
                    Ok(Produced { tokens, origins, reads: Reads::new_in(alloc), diagnostics: AVec::new_in(alloc), text: AVec::new_in(alloc) })
                }
                _ => Err(refused),
            }
        }
    }

    let rust = PackageEdition { syntax: edition::Edition::Edition2021, blaze: None };
    let lib = implicit(rust, &blaze_unit_graph::UnitKind::Lib);
    let proc_implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: true, entry: false };
    const CFG: &[(&str, Option<&str>)] = &[];
    const APP_DEPS: &[(&str, usize)] = &[("dep", 1), ("procs", 2)];
    let crates = [
        CrateInput {
            name: "app",
            key: CrateItemKey(ContentId::of("front2_callsite_ctx app", b"app")),
            edition: syntax_of(rust),
            implicit: lib,
            root: APP_PATH,
            shown_from: "/app/",
            features: &[],
            deps: APP_DEPS,
            cfg: CFG,
            script: None,
        },
        CrateInput {
            name: "dep",
            key: CrateItemKey(ContentId::of("front2_callsite_ctx dep", b"dep")),
            edition: syntax_of(rust),
            implicit: lib,
            root: DEP_PATH,
            shown_from: "/dep/",
            features: &[],
            deps: &[],
            cfg: CFG,
            script: None,
        },
        CrateInput {
            name: "procs",
            key: CrateItemKey(ContentId::of("front2_callsite_ctx procs", b"procs")),
            edition: syntax_of(rust),
            implicit: proc_implicit,
            root: PROC_PATH,
            shown_from: "/procs/",
            features: &[],
            deps: &[],
            cfg: CFG,
            script: None,
        },
    ];
    let bump = blaze_own::testing::bump();
    let test_alloc = blaze_own::testing::heap().alloc();
    let crate_names: &'static [&'static str] = &["app", "dep", "procs"];
    let mut keys_vec = blaze_own::Vec::new_in(bump);
    keys_vec.extend(crates.iter().map(|c| c.key));
    let keys: &'static [CrateItemKey] = keys_vec.into_bump_slice();
    static WORLD: ProcWorld = ProcWorld;
    let body_sources: &'static dyn blaze_ladder::front2::body_host::BodySources =
        bump.alloc_val(blaze_ladder::front2::body_host::Sourced(&WORLD));
    let names = resolve_crates(&crates, Sysroot::default(), &WORLD, &Serial, bump)
        .unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    assert!(names.notes(0).is_empty(), "app scope notes must be empty: {:?}", names.notes(0));

    let fn_key = |name: &str| {
        Paths { names: &names }
            .path(names.root(0), false, &[name], Ns::Value)
            .unwrap_or_else(|e| panic!("`{name}` from app root: {e:?}"))
            .key
    };
    let positive_fns = [
        ("fmt_takeover", Asked::Free(fn_key("fmt_takeover"))),
        ("fmt_nested", Asked::Free(fn_key("fmt_nested"))),
        ("attr_fn", Asked::Free(fn_key("attr_fn"))),
        ("fn_like_item", Asked::Free(fn_key("fn_like_item"))),
        ("body_call_ok", Asked::Free(fn_key("body_call_ok"))),
    ];
    let negative_fns = [
        ("fmt_def_site", Asked::Free(fn_key("fmt_def_site")), "OpaqueWithoutModule"),
        ("fmt_mixed_site", Asked::Free(fn_key("fmt_mixed_site")), "UnresolvedPath"),
        ("body_call_neg_def", Asked::Free(fn_key("body_call_neg_def")), "OpaqueWithoutModule"),
    ];

    let mut failed = blaze_own::Vec::new_in(test_alloc);
    let sources = [SourceFile { path: "src/main.rs", text: APP }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("frame");
    {
        let mut front = Front2::new(&names, &frame, &sources, test_alloc).unwrap_or_else(|e| panic!("front2: {e}"));
        let prepared = Prepares::new_in(bump);
        let mut store = Store::new(front.index.lang("sized"), front.frame, test_alloc);
        store.sources = Some(body_sources);
        for &(name, f) in &positive_fns {
            let got = checked(&names, prepared, &mut front.keys, &front.index, &mut store, f);
            if got != "clean" {
                failed.push(format!("{name} (names): {got}"));
            }
        }
        for &(name, f, expect) in &negative_fns {
            let got = checked(&names, prepared, &mut front.keys, &front.index, &mut store, f);
            assert!(got.contains(expect), "{name} (names) must fail with {expect}, got: {got}");
        }
    }

    let (records, frame) = reader(keys, crate_names, kept_of(&names));
    let mut front = Front2::from_records(records, frame, &[0, 1, 2], blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let prepared = Prepares::new_in(bump);
    let mut store = Store::new(front.index.lang("sized"), front.frame, test_alloc);
    store.sources = Some(body_sources);
    for &(name, f) in &positive_fns {
        let got = checked(records, prepared, &mut front.keys, &front.index, &mut store, f);
        if got != "clean" {
            failed.push(format!("{name} (records): {got}"));
        }
    }
    for &(name, f, expect) in &negative_fns {
        let got = checked(records, prepared, &mut front.keys, &front.index, &mut store, f);
        assert!(got.contains(expect), "{name} (records) must fail with {expect}, got: {got}");
    }
    assert!(records.errors().is_empty(), "the records filed {:?}", records.errors());
    assert!(failed.is_empty(), "positive CallSite.ctx bodies failed: {failed:?}");
}

/// Recursive `macro_rules!` local hygiene on `TextMark` (`prost::encoding::varint!` pattern):
/// Arm 1 emits a recursive call to Arm 2 passing its own `value` identifier (`to_uint64(value)`
/// and `from_uint64(value)`), while Arm 2 declares parameter `value: &mut $ty`, binds
/// `let $from_uint64_value: u64 = 42u64;`, and assigns `*value = $from_uint64;` (plus passes both
/// `value`s through a body-level helper `id!($e)` to prove `lex_marked` + `as_outer_mark()`
/// preserves Arm 1 vs Arm 2 distinctness).
///
/// Negative control: `varint_same_arm!` binds `let value: u64 = 42u64;` and derefs `*value` in
/// the SAME expansion arm and MUST fail with `CantDeref` (E0614).
#[test]
fn recursive_macro_rules_varint_local_hygiene_isolates_arms() {
    const VARINT_ROOT: &str = "#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"pointee_sized\"]
pub trait PointeeSized {}
#[lang = \"meta_sized\"]
pub trait MetaSized: PointeeSized {}
#[lang = \"sized\"]
pub trait Sized: MetaSized {}
#[lang = \"deref\"]
pub trait Deref: PointeeSized {
    #[lang = \"deref_target\"]
    type Target: PointeeSized;
    fn deref(&self) -> &Self::Target;
}
#[lang = \"deref_mut\"]
pub trait DerefMut: Deref + PointeeSized {
    fn deref_mut(&mut self) -> &mut Self::Target;
}

macro_rules! id {
    ($e:expr) => { $e };
}

macro_rules! varint {
    ($ty:ty, $proto_ty:ident) => (
        varint!($ty, $proto_ty,
                to_uint64(value) { *value as u64 },
                from_uint64(value) { value as $ty });
    );
    ($ty:ty, $proto_ty:ident,
     to_uint64($to_uint64_value:ident) $to_uint64:expr,
     from_uint64($from_uint64_value:ident) $from_uint64:expr) => (
        pub mod $proto_ty {
            pub fn to_u64(value: &$ty) -> u64 {
                let $to_uint64_value = value;
                $to_uint64
            }
            pub fn merge(value: &mut $ty) {
                let $from_uint64_value: u64 = 42u64;
                *value = $from_uint64;
            }
            pub fn merge_via_inner_macro(value: &mut $ty) {
                let $from_uint64_value: u64 = 42u64;
                *id!(value) = id!($from_uint64);
            }
        }
    );
}

macro_rules! varint_same_arm {
    ($ty:ty, $proto_ty:ident) => (
        pub mod $proto_ty {
            pub fn merge(value: &mut $ty) {
                let value: u64 = 42u64;
                *value = value as $ty;
            }
        }
    );
}

varint!(i32, int32);
varint_same_arm!(i32, bad_int32);
";
    const VARINT_PATH: &str = "/varint_app/src/main.rs";
    struct VarintFiles;
    impl SourceTexts<'static> for VarintFiles {
        fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
            (krate == 0 && path == VARINT_PATH).then_some(VARINT_ROOT)
        }
    }

    let rust = PackageEdition { syntax: edition::Edition::Edition2021, blaze: None };
    let lib = implicit(rust, &blaze_unit_graph::UnitKind::Lib);
    const CFG: &[(&str, Option<&str>)] = &[];
    let crates = [CrateInput {
        name: "varint_app",
        key: CrateItemKey(ContentId::of("front2_token_mark_bodies varint", b"varint_app")),
        edition: syntax_of(rust),
        implicit: lib,
        root: VARINT_PATH,
        shown_from: "/varint_app/",
        features: &[],
        deps: &[],
        cfg: CFG,
        script: None,
    }];
    let bump = blaze_own::testing::bump();
    let crate_names: &'static [&'static str] = &["varint_app"];
    let mut keys_vec = blaze_own::Vec::new_in(bump);
    keys_vec.extend(crates.iter().map(|c| c.key));
    let keys: &'static [CrateItemKey] = keys_vec.into_bump_slice();
    let names = resolve_crates(&crates, Sysroot::default(), &VarintFiles, &Serial, bump)
        .unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    assert!(names.notes(0).is_empty(), "varint_app scope notes must be empty: {:?}", names.notes(0));

    let fn_key = |segments: &[&str]| {
        Paths { names: &names }
            .path(names.root(0), false, segments, Ns::Value)
            .unwrap_or_else(|e| panic!("`{segments:?}` from varint_app root: {e:?}"))
            .key
    };
    let positive_fns = [
        ("int32::to_u64", Asked::Free(fn_key(&["int32", "to_u64"]))),
        ("int32::merge", Asked::Free(fn_key(&["int32", "merge"]))),
        ("int32::merge_via_inner_macro", Asked::Free(fn_key(&["int32", "merge_via_inner_macro"]))),
    ];
    let bad_merge = Asked::Free(fn_key(&["bad_int32", "merge"]));

    let mut failed = Vec::new();
    let sources = [SourceFile { path: "src/main.rs", text: VARINT_ROOT }];
    let test_alloc = blaze_own::testing::heap().alloc();
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("frame");
    {
        let mut front = Front2::new(&names, &frame, &sources, test_alloc).unwrap_or_else(|e| panic!("front2: {e}"));
        let solved = rows(&names, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &positive_fns, &mut failed);
        let prepared = Prepares::new_in(blaze_own::testing::bump());
        let mut store = Store::new(front.index.lang("sized"), front.frame, test_alloc);
        let bad = checked(&names, prepared, &mut front.keys, &front.index, &mut store, bad_merge);
        println!("front2_token_mark_bodies varint names: {solved}; bad_int32::merge: {bad}");
        assert!(bad.contains("CantDeref"), "same-arm shadowing must fail with CantDeref (E0614) over names, got: {bad}");
    }

    let (records, frame) = reader(keys, crate_names, kept_of(&names));
    let mut front = Front2::from_records(records, frame, &[0], blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("front2 over records: {e}"));
    let over_records = rows(records, &front.index, &mut front.keys, front.frame, front.index.lang("sized"), &positive_fns, &mut failed);
    let prepared = Prepares::new_in(blaze_own::testing::bump());
    let mut store = Store::new(front.index.lang("sized"), front.frame, test_alloc);
    let bad_rec = checked(records, prepared, &mut front.keys, &front.index, &mut store, bad_merge);
    println!("front2_token_mark_bodies varint records: {over_records}; bad_int32::merge: {bad_rec}");
    assert!(bad_rec.contains("CantDeref"), "same-arm shadowing must fail with CantDeref (E0614) over records, got: {bad_rec}");
    assert!(records.errors().is_empty(), "the records filed {:?}", records.errors());
    assert!(failed.is_empty(), "recursive varint bodies failed: {failed:?}");
}
