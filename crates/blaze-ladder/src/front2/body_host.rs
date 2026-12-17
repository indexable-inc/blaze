//! The host a body's macro calls expand with (census 13, brief 13): the SAME answers the
//! crate's item-level expansion gets from blaze-scope's `Host` (resolve.rs), so a call means
//! one thing wherever it is written.
//!
//! - `env!`/`option_env!`: the crate's environment, `blaze_scope::crate_env::CrateEnv` (one per
//!   unit: the package's name and version, the crate's name, `CARGO_MANIFEST_DIR` as the
//!   package's stable `/package/N`, `OUT_DIR` and the `rustc-env` pairs of the joined build
//!   script record), through [`SourceTexts::crate_env`]: in `blaze check`, the owner crate's
//!   environment made by `CrateEnv::of` from the crate list's facts of it (blaze-cli
//!   body_types.rs `owner_env`), the one construction the item host's comes from. A name cargo sets whose value is not
//!   known, or a source with no environment, is refused (rule 3), never answered unset; a name
//!   the crate is compiled without is unset, and blaze-expand makes `env!` of it the
//!   Reference's compile error naming the variable (`Diagnostic::EnvNotDefined`).
//! - proc macros (tokio's `select!` calls tokio-macros' `select_priv_*`, `paste::paste!`): the
//!   sources' runner ([`SourceTexts::run_proc_macro`]), the one item expansion uses, in the
//!   crate's package and edition.
//! - `include!`/`include_str!`/`include_bytes!`: a file under the build script's `OUT_DIR` from
//!   its record (as blaze-build-script's `ScriptCx`), else the file the calling file's folder
//!   and the written path name (core's `include_str!`: "The file is located relative to the
//!   current file"). Data includes read bytes under the same source root as the item host.
//! - `cfg!`: the crate's cfg atoms (a fn-like call in a body is answered by the body's own set
//!   first: blaze-zir's `BodyCx`).
//! - `file!()`/`module_path!()` in eager input (`concat!(file!(), ..)`): the file's STABLE name
//!   (`SourceFile::shown`, past the package's folder: never a machine path) and the module's
//!   path; each answer is recorded by the expander in the call's read list (`ReadKind::File`,
//!   `ReadKind::ModulePath`), which joins the body's (`ByName::reads`). A plain `line!()`,
//!   `column!()` or `file!()` never asks: it is a hole the expansion keeps, filled where the
//!   item's place is known (rule 71). Eager positions use the written call or the
//!   included file's original token offsets, before ZIR inserts spaces.
//!
//! Every answer is a function of the crate, the body's file and the question: no machine path,
//! no ambient environment (rule 75).

use core::cell::{Cell, OnceCell};

pub use blaze_consteval::code_id::{CrateInputs, HashedEnvironment};
use blaze_expand::seen::SeenRoot;
use blaze_expand::{ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, Place, PlaceOf, ProcCall, Produced, TokenStream};
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_own::Alloc;
use blaze_own::cap::String;
use blaze_scope::resolve::{At, SourceTexts};
use blaze_zir::body::{BodyCall, BodyOut, CallInput, Expand, Expansion};

use super::heads::CrateCfg;
use super::source::{FilePaths, NamesSource};
use crate::guarded::Covariant;

fn refused(ask: HostAsk) -> HostError {
    HostError { ask, why: HostWhy::Refused }
}

/// A run's sources as a body's expansion reads them, by crate index: an object with no
/// lifetime parameter of its own, so a [`super::heads::Store`] can hold it
/// ([`super::heads::Store::sources`]) without tying its own lifetime to the sources'.
/// [`Sourced`] gives it for any [`SourceTexts`].
pub trait BodySources {
    /// The text of the file at `path` (absolute, under the crate's package folder).
    fn read(&self, krate: usize, path: &str) -> Option<&str>;
    /// Bytes of a data include at `path`, with the calling file for the job's read list.
    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&[u8]>;
    /// Fallible sources keep an unread include distinct from an absent file.
    fn source_data(&self, krate: usize, from: &str, path: &str) -> blaze_own::found::Found<&[u8], blaze_own::found::Unread<'_>> {
        blaze_own::found::Found::of_table(self.read_data(krate, from, path))
    }
    /// The variable `name` of the crate's environment: `Ok(None)` when it is unset; refused
    /// when the source has no environment for the crate or cargo sets it to a value not known.
    fn env(&self, krate: usize, name: &str) -> Result<Option<&str>, HostError>;
    /// Cover even environment names supplied by a deferred macro expansion.
    /// A point lookup alone cannot certify the complete environment.
    fn code_environment(&self, krate: usize, inputs: &mut CrateInputs) -> Option<HashedEnvironment>;
    /// The crate's package folder with its trailing `/` (`/package/N/`): an include's bound.
    fn folder(&self, krate: usize) -> Option<&str>;
    /// The root the crate sees (D96: `/package`, `/workspace/<dir>`): an absolute include path
    /// under it is the package's file. `None`: no environment, and such a path is outside.
    fn seen(&self, krate: usize) -> Option<SeenRoot<'_>> {
        let _ = krate;
        None
    }
    /// What `file!()` gives for the file at `path` (package-relative) in the crate: the item
    /// host's answer (`blaze_scope::crate_env::CrateEnv::shown_file`, D96 (4)). `None`: no
    /// environment naming the package, and the read is refused.
    fn shown_file<'b>(&self, krate: usize, path: &str, alloc: Alloc<'b>) -> Option<Covariant<'b, String>> {
        let _ = (krate, path, alloc);
        None
    }
    /// The file at `path` when `path` is under the crate's build script's `OUT_DIR`: `Some` of
    /// the record's bytes or `Some(Ok(None))` when the record has no such file, `Some(Err)`
    /// when it names a stored file whose bytes could not be read; `None` when the path is not
    /// under it (or the crate has no joined record).
    fn script_file(&self, krate: usize, path: &str) -> Option<Result<Option<&[u8]>, HostError>>;
    /// Runs the proc macro `def` on `call`, written in the crate at `krate`.
    fn run_proc_macro<'b>(&self, krate: usize, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'b>) -> Result<Produced<'b>, HostError>;
    /// Decision D111: files, as findings at `call`, the reads of `reads` in `span` a member's
    /// proc macro made outside its own dir, through blaze-scope's one filing
    /// (`blaze_scope::left_reads::file_left_reads`), the item host's own; returns how many.
    /// Required, never defaulted: no body source can leave the finding out (super::body_left).
    fn file_left_reads(&self, krate: usize, call: blaze_scope::left_reads::CallAt<'_>, reads: &blaze_expand::Reads<'_>, span: core::ops::Range<usize>, alloc: Alloc<'_>) -> u32;
    /// Decision D111: an include a body's call made whose file lies outside its member's own
    /// package and inside the workspace, told as `left` to the item host's one sink
    /// (`SourceTexts::left_package`: a warning at the call). Required, never defaulted: no body
    /// source can leave the finding out (super::body_left `file_body_left_includes`).
    fn left_package(&self, krate: usize, left: blaze_scope::include_place::LeftPackage<'_>);
}

/// A [`SourceTexts`] as a body's [`BodySources`]: the same texts, environment and runner
/// item-level expansion reads.
pub struct Sourced<'s, S>(pub &'s S);

impl<'s, 'a: 's, S: SourceTexts<'a>> BodySources for Sourced<'s, S> {
    fn read(&self, krate: usize, path: &str) -> Option<&str> {
        self.0.read(krate, path)
    }

    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&[u8]> {
        self.0.read_data(krate, from, path)
    }

    fn source_data(&self, krate: usize, from: &str, path: &str) -> blaze_own::found::Found<&[u8], blaze_own::found::Unread<'_>> {
        self.0.source_data(krate, from, path)
    }

    fn env(&self, krate: usize, name: &str) -> Result<Option<&str>, HostError> {
        let env = self.0.crate_env(krate).ok_or(refused(HostAsk::Env))?;
        env.get(name).map_err(|_| refused(HostAsk::Env))
    }

    fn code_environment(&self, krate: usize, inputs: &mut CrateInputs) -> Option<HashedEnvironment> {
        let env = self.0.crate_env(krate)?;
        Some(inputs.environment_inventory(env.vars(), env.unknown()))
    }

    fn folder(&self, krate: usize) -> Option<&str> {
        self.0.crate_env(krate).map(|env| env.read_folder())
    }

    fn seen(&self, krate: usize) -> Option<SeenRoot<'_>> {
        self.0.crate_env(krate).map(|env| env.seen())
    }

    fn shown_file<'b>(&self, krate: usize, path: &str, alloc: Alloc<'b>) -> Option<Covariant<'b, String>> {
        let text = self.0.crate_env(krate)?.shown_file(path, alloc)?;
        Some(with alloc = alloc { Covariant::new(String::from_str(text.as_str()), alloc) })
    }

    fn script_file(&self, krate: usize, path: &str) -> Option<Result<Option<&[u8]>, HostError>> {
        let script = self.0.crate_env(krate)?.script()?;
        // A stored file (a native script's `OUT_DIR` file) is read from the record's file
        // area, this one file only; one it cannot read is an unreadable include, never no file.
        let unreadable = |_| HostError { ask: HostAsk::Include, why: HostWhy::Unreadable };
        script.file_at(path).map(|file| file.map(|file| script.bytes_of(file).map_err(unreadable)).transpose())
    }

    fn run_proc_macro<'b>(&self, krate: usize, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'b>) -> Result<Produced<'b>, HostError> {
        self.0.run_proc_macro(krate, def, call, alloc)
    }

    fn file_left_reads(&self, krate: usize, call: blaze_scope::left_reads::CallAt<'_>, reads: &blaze_expand::Reads<'_>, span: core::ops::Range<usize>, alloc: Alloc<'_>) -> u32 {
        blaze_scope::left_reads::file_left_reads(self.0, krate, call, reads, span, alloc)
    }

    fn left_package(&self, krate: usize, left: blaze_scope::include_place::LeftPackage<'_>) {
        self.0.left_package(krate, left)
    }
}

/// #4006 keeps an include's expansion for hygiene and a separate physical
/// location for its source. Check only the held slice, as RecordHost does.
pub(super) fn included_body<'n, S: NamesSource<'n>>(names: S, krate: usize, item: LibKey) -> Option<blaze_scope::task::Loc> {
    let solved = names.solved()?.crates().get(krate)?;
    let index = solved.bodies.binary_search_by_key(&item, |body| body.src.key).ok()?;
    let src = solved.bodies.get(index)?.src;
    src.included_dir?;
    let file = solved.files.get(blaze_own::blaze_int::idx(src.loc.file))?;
    let start = blaze_own::blaze_int::idx(src.loc.offset);
    let end = start.checked_add(src.text.len())?;
    (file.path == src.written && file.text.get(start..end) == Some(src.text)).then_some(src.loc)
}

/// Signatures, bodies and expanded types share the enclosing item's syntax.
pub(super) fn item_extensions<'n, S: NamesSource<'n>>(names: S, krate: usize, item: LibKey) -> parser::Extensions {
    let extensions = names.blaze_extensions(krate);
    if body_file(names, krate, item).is_some_and(|f| parser::is_bl_file(f.package.as_str())) {
        extensions.with(parser::Extensions::ALL_BLAZE)
    } else {
        extensions
    }
}

/// The file the body of `item` is written in (the outermost call's file for a body a macro
/// wrote): where its includes are placed from (here, and super::body_left's D111 filing).
pub(super) fn body_file<'h, S: NamesSource<'h>>(names: S, krate: usize, item: LibKey) -> Option<FilePaths<'h>> {
    if let Some(loc) = included_body(names, krate, item) {
        return names.file_paths(krate, loc.file);
    }
    let place = match names.place_of(item) {
        Some(place) => place,
        // A MEMBER (body.rs `body_at` places a method's body at its member row) is no item
        // row of the items record (source/item_grain.rs `row_now` reads item rows; members
        // are `member_now`'s): its text is in its container's, written there or by a call in
        // it, so its file is the container's (the Reference, `include!` and `file!`: the file
        // of the outermost call site). tempo rt-loop a2210: `include_str!` refused (`HostError
        // Include`) in four members of crates/node/tests/it/utils.rs and zones' (`new`,
        // `reference_genesis`, `launch`, the associated const `TESTNET_REFERENCE_GENESIS`)
        // and in none of the same crate's free fns.
        None => names.place_of(names.member_owner(item)?.0)?,
    };
    if place.krate != krate {
        return None;
    }
    let At::Expansion(mut call) = place.at else {
        let At::File(file) = place.at else { return None };
        return names.file_paths(krate, file);
    };

    // The text each call is written in, outward to the outermost call's file (the Reference,
    // `include!`: relative to the file of the outermost call site): the call part of the
    // expansion's origins (`NamesSource::call_text`), which solved names and records both
    // serve. An expansion's call is no item row, so its `place_of` answers nothing over records.
    for _ in 0..super::expansion_origin::MOST_LEVELS {
        // A macro invoked inside an included file inherits that file. Its
        // origin column can still point through the include to another file.
        if let Some(src) = names.solved().and_then(|s| s.crates().get(krate)).and_then(|c| c.tables.calls.get(&call)) {
            return names.file_paths(krate, src.loc.file);
        }
        match names.call_text(krate, call)? {
            At::File(file) => return names.file_paths(krate, file),
            At::Expansion(parent) => call = parent,
        }
    }
    None
}

/// Where the text a body is lowered from stands in its file, as the library item `lib` whose
/// file and first byte the names answer ([`Placed::of`]) and the text's place in that
/// item's text: what `line!()`/`column!()` in eager input of the body's calls count from. Made
/// by the lowering, which knows the body (front2 body.rs `body_at`): a free fn's or a member's
/// own item at 0; a local item's (a fn, const or static declared in a body: tracing's
/// callsite `static`) is its outermost enclosing item's, at the local's place in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BodyAt<'h> {
    pub lib: LibKey,
    /// Where the body's text starts in `lib`'s text (`fixed`: where every call in it is).
    pub off: u32,
    /// Synthetic prefix bytes prepended to the body's text (a head anonymous constant's
    /// `"const _: {prim} = { "` wrapper): subtracted from each call's byte offset before
    /// adding to `lib`'s file start + `off`. Zero for every other body.
    pub sub: u32,
    /// The body's text is a copy of an expansion's (a local a macro call in the enclosing body
    /// wrote): every call in it is placed at that call, written at `off` (core `line!`: "the
    /// first macro invocation leading up to the expansion"), not at its own byte in the copy.
    pub fixed: bool,
    /// Leaf substitutions (`const_inherent`/`const_qpath`) applied to a head anonymous constant's
    /// text, mapping offsets past `sub` back to original source offsets.
    pub edits: &'h [super::anon::TextEdit],
}

/// [`BodyAt`] with its item's file text and first byte read: what [`BodyHost::place_of_call`]
/// counts in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Placed<'h> {
    /// The whole text of the file.
    pub text: &'h str,
    /// The byte of `text` the body's text starts at (`fixed`: every call's).
    pub start: u32,
    /// Synthetic prefix bytes prepended to the body's text (`BodyAt::sub`): subtracted from
    /// `call` before adding to `start`.
    pub sub: u32,
    pub fixed: bool,
    /// Leaf substitutions (`BodyAt::edits`) applied to the expression text.
    pub edits: &'h [super::anon::TextEdit],
}

impl<'h> Placed<'h> {
    /// `at.lib`'s place in its file (program/lazy seam_rules.rs `body_place`, the rule a
    /// `#[track_caller]` `Location` is placed by), the body's place in it added: the whole text
    /// of the file and `at.lib`'s first byte there (rule 71: turned into a line only here, when
    /// a call asks), each call at its item-relative start after it (blaze-zir by_name.rs
    /// `BodyCx`). An item or member a macro call wrote (at module level, a derive, an attribute)
    /// is at the OUTERMOST call's site, and so is every call in it, whatever `at` says (core
    /// `line!`). `None`: no place in crate `krate` (an item of another crate, a call whose
    /// origins are not kept): `line!()` refused by name.
    fn of<S: NamesSource<'h>>(names: S, krate: usize, at: BodyAt<'h>, alloc: Alloc<'_>) -> Option<Placed<'h>> {
        if let Some(loc) = included_body(names, krate, at.lib) {
            let text = names.file_text(krate, loc.file)?;
            return Some(Placed { text, start: loc.offset.checked_add(at.off)?, sub: at.sub, fixed: at.fixed, edits: at.edits });
        }
        let (in_crate, text, start, by_call) = crate::front2::program::lazy::body_place(names, at.lib, alloc).ok()?;
        if in_crate != krate {
            return None;
        }
        if by_call {
            return Some(Placed { text, start, sub: 0, fixed: true, edits: &[] });
        }
        Some(Placed { text, start: start.checked_add(at.off)?, sub: at.sub, fixed: at.fixed, edits: at.edits })
    }
}

/// Script paths are already stable names. Package files have a separate
/// display name, which can be unavailable without a crate environment.
#[derive(Clone, Copy)]
enum IncludeOrigin<'a> {
    Script,
    Package(Option<&'a str>),
}

/// The physical source of a token expansion. Ordinary macro descendants
/// inherit the invoking site, siblings select their own expansion parent.
#[derive(Clone, Copy)]
struct IncludedSite<'a> {
    path: &'a str,
    origin: IncludeOrigin<'a>,
    text: &'a str,
    byte: Option<u32>,
}

pub(super) struct IncludeFiles<'a> {
    bump: blaze_own::Bump<'a>,
    current: Cell<Option<IncludedSite<'a>>>,
    supplied: Cell<Option<IncludedSite<'a>>>,
}

impl<'a> IncludeFiles<'a> {
    pub(super) fn new(bump: blaze_own::Bump<'a>) -> Self {
        Self { bump, current: Cell::new(None), supplied: Cell::new(None) }
    }

    pub(super) fn track<'s, E: Expand>(&'s self, inner: &'s mut E, sites: &'s mut blaze_hash::cap::Map<u32, (&'a str, u32)>) -> impl Expand + 's {
        Tracking { files: self, inner, sites, origins: blaze_scope::GuardedVec::new_in(self.bump.alloc()) }
    }
}

struct Tracking<'s, 'a, E> {
    files: &'s IncludeFiles<'a>,
    inner: &'s mut E,
    sites: &'s mut blaze_hash::cap::Map<u32, (&'a str, u32)>,
    // Only expansions inside an include have rows. A direct include maps
    // ZIR's space-separated words back to the original lexer positions.
    origins: blaze_scope::GuardedVec<'a, (u32, IncludedSite<'a>, &'a [(u32, u32)])>,
}

impl<E: Expand> Expand for Tracking<'_, '_, E> {
    fn begin_body(&mut self) {
        self.inner.begin_body();
        self.sites.clear();
        self.origins = blaze_scope::GuardedVec::new_in(self.files.bump.alloc());
        self.files.current.set(None);
        self.files.supplied.set(None);
    }

    fn expand_body<'out>(&mut self, call: BodyCall<'_>, cfg: &mut dyn blaze_zir::body::Cfg, out: &mut BodyOut<'out>) -> Expansion using alloc: Alloc<'out> {
        let parent = match call.input {
            CallInput::Text(_) => None,
            CallInput::Expanded { expansion, .. } => self.origins.binary_search_by_key(&expansion, |row| row.0).ok()
                .and_then(|i| self.origins.as_slice().get(i)).map(|&(_, mut site, words)| {
                    if !words.is_empty() {
                        site.byte = call.expansions.holding(call.range.start).and_then(|(_, offset)| {
                            words.binary_search_by_key(&offset, |w| w.0).ok().and_then(|j| words.get(j)).map(|w| w.1)
                        });
                    }
                    site
                }),
        };
        if let Some(site) = parent {
            with alloc = self.files.bump.alloc() {
                self.sites.insert(call.range.start, (site.path, site.byte.unwrap_or(0)));
            }
        }
        self.files.current.set(parent);
        let result = self.inner.expand_body(call, cfg, out);
        self.files.current.set(None);
        let supplied = self.files.supplied.take();
        if matches!(result, Expansion::Expanded) {
            let index = call.expansions.len();
            if let Some(site) = supplied {
                use blaze_expand::origin_column::{InputShape, input_places};
                let bump = self.files.bump;
                let mut words = blaze_scope::GuardedVec::new_in(alloc);
                if let Ok(places) = input_places(site.text, InputShape::Whole, call.edition, alloc) {
                    let mut spaces = 0u32;
                    for word in out.words.words.iter() {
                        spaces += u32::from(word.space_before);
                        if let Some(&(byte, _)) = places.get(blaze_own::blaze_int::idx(word.token)) {
                            if let Some(offset) = word.text.0.checked_add(spaces) {
                                words.push((offset, byte));
                            }
                        }
                    }
                }
                self.origins.push((index, site, bump.alloc_slice_copy(&words)));
            } else if let Some(site) = parent {
                self.origins.push((index, site, &[]));
            }
        }
        result
    }
}

/// Cache a successful lookup or a refusal. Refuse recursive access while
/// the outer call owns the initializer.
struct Lookup<T, F> {
    init: Cell<Option<F>>,
    answer: OnceCell<Option<T>>,
}

impl<T: Copy, F: FnOnce() -> Option<T>> Lookup<T, F> {
    fn new(init: F) -> Self {
        Self { init: Cell::new(Some(init)), answer: OnceCell::new() }
    }

    fn get(&self) -> Option<T> {
        if let Some(answer) = self.answer.get() {
            return *answer;
        }
        let init = self.init.take()?;
        *self.answer.get_or_init(init)
    }
}

/// The expansion host of one body: see the module's doc.
pub struct BodyHost<'h, F = fn() -> Option<FilePaths<'h>>, G = fn() -> Option<Placed<'h>>, L = fn(CrateItemKey) -> bool> {
    includes: Option<&'h IncludeFiles<'h>>,
    sources: Option<&'h dyn BodySources>,
    krate: usize,
    /// Only includes and file-place queries depend on the items record's file row.
    file: Lookup<FilePaths<'h>, F>,
    /// [`Placed`], read at the first `line!()`/`column!()` a call asks.
    placed: Lookup<Placed<'h>, G>,
    /// `file!()`'s answer, made on the first ask; `None` inside: refused.
    shown_file: OnceCell<Option<Covariant<'h, String>>>,
    module_path: Option<&'h str>,
    blaze_edition: Option<edition::BlazeEdition>,
    library_macros: L,
    cfg: CrateCfg<'h>,
    alloc: Alloc<'h>,
}

pub(super) fn library_macros<'n>(names: impl NamesSource<'n>, key: CrateItemKey) -> bool {
    // crate_of indexes by prefix. Confirm the full key before trusting the slot.
    names.crate_of(LibKey(key.0)).is_some_and(|i| names.crate_key(i) == Some(key) && names.library_macros(i))
}

impl<'h> BodyHost<'h> {
    /// The host of the body of `item` (a fn, or a member's container), written in `module` of
    /// the crate at `krate`; `sources` is the run's ([`super::heads::Store::sources`]): `None`
    /// refuses every env read, include and proc macro by name.
    pub fn of<S: NamesSource<'h>>(names: S, sources: Option<&'h dyn BodySources>, krate: usize, item: LibKey, module: LibKey, alloc: Alloc<'h>) -> impl ExpandCx {
        Self::of_body(names, sources, krate, item, Some(BodyAt { lib: item, off: 0, sub: 0, fixed: false, edits: &[] }), module, None, alloc)
    }

    /// [`Self::of`] for a body the lowering placed ([`BodyAt`]: a local item's is its
    /// enclosing item's): `file!()` and the includes are `at.lib`'s file, `line!()`/`column!()`
    /// count from its place. `None`: a text with no place in a file (an anonymous constant's
    /// rendering): `file!()` is `item`'s, `line!()` refused by name.
    pub(super) fn of_body<'n: 'h, S: NamesSource<'n>>(names: S, sources: Option<&'h dyn BodySources>, krate: usize, item: LibKey, at: Option<BodyAt<'n>>, module: LibKey, includes: Option<&'h IncludeFiles<'h>>, alloc: Alloc<'h>) -> impl ExpandCx {
        let file_of = at.map_or(item, |at| at.lib);
        let mut host = Self::from_file_lookup(names, sources, krate, module, alloc, move || body_file(names, krate, file_of), move || at.and_then(|at| Placed::of(names, krate, at, alloc)));
        host.includes = includes;
        host
    }

    /// The host of a body whose item was written by a macro. The body stage supplies the
    /// physical file of the invocation because records do not retain the expansion-origin
    /// column needed to recover it from the item key alone.
    pub fn of_with_file<S: NamesSource<'h>>(names: S, sources: Option<&'h dyn BodySources>, krate: usize, item: LibKey, module: LibKey, file: FilePaths<'h>, alloc: Alloc<'h>) -> impl ExpandCx {
        Self::from_file_lookup(
            names,
            sources,
            krate,
            module,
            alloc,
            move || match names.place_of(item) {
                Some(place) if place.krate == krate && matches!(place.at, At::Expansion(_)) => Some(file),
                Some(_) | None => body_file(names, krate, item),
            },
            move || Placed::of(names, krate, BodyAt { lib: item, off: 0, sub: 0, fixed: false, edits: &[] }, alloc),
        )
    }

    fn from_file_lookup<'n: 'h, S: NamesSource<'n>, F: FnOnce() -> Option<FilePaths<'h>>, G: FnOnce() -> Option<Placed<'h>>>(
        names: S, sources: Option<&'h dyn BodySources>, krate: usize, module: LibKey, alloc: Alloc<'h>, file: F, placed: G,
    ) -> BodyHost<'h, F, G, impl Fn(CrateItemKey) -> bool> {
        BodyHost {
            includes: None,
            sources,
            krate,
            file: Lookup::new(file),
            placed: Lookup::new(placed),
            shown_file: OnceCell::new(),
            module_path: names.module_path(module),
            blaze_edition: names.blaze_edition(krate),
            library_macros: move |key| library_macros(names, key),
            cfg: CrateCfg::of(names, krate, names.cfg_atoms(krate).unwrap_or(&[])),
            alloc,
        }
    }

    #[cfg(test)]
    pub(super) fn planted_solved_file<S: NamesSource<'h>>(names: S, sources: &'h dyn BodySources, krate: usize, item: LibKey, module: LibKey, alloc: Alloc<'h>) -> impl ExpandCx {
        Self::from_file_lookup(names, Some(sources), krate, module, alloc, move || body_file(names.solved()?, krate, item), move || Placed::of(names, krate, BodyAt { lib: item, off: 0, sub: 0, fixed: false, edits: &[] }, alloc))
    }
}

impl<'h, F: FnOnce() -> Option<FilePaths<'h>>, G: FnOnce() -> Option<Placed<'h>>, L: Fn(CrateItemKey) -> bool> ExpandCx for BodyHost<'h, F, G, L> {
    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        let sources = self.sources.ok_or(refused(HostAsk::Env))?;
        let value = sources.env(self.krate, name)?;
        if value.is_none()
            && name == "STD_ENV_ARCH"
            && sources.env(self.krate, "CARGO_CRATE_NAME").ok().flatten() == Some("std")
        {
            if let Some(arch) = self.cfg.atoms.iter().find_map(|&(k, v)| (k == "target_arch").then_some(v).flatten()) {
                return Ok(Some(arch));
            }
        }
        Ok(value)
    }

    /// The crate's cfg atoms: a predicate is true exactly when the crate is compiled with it.
    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        blaze_zir::body::cfg_outcome(predicate, &mut { self.cfg }, self.alloc)
    }

    fn cfg_version_enabled(&self) -> bool {
        self.cfg.cfg_version
    }

    fn blaze_edition(&self) -> Option<edition::BlazeEdition> {
        self.blaze_edition
    }

    fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        (self.library_macros)(krate)
    }

    fn include(&self, written: &str, how: IncludeAs) -> Result<Included<'_>, HostError> {
        let sources = self.sources.ok_or(refused(HostAsk::Include))?;
        let supply = |path: &str, package: Option<&str>, bytes: Option<&'h [u8]>| {
            if let (IncludeAs::Tokens, Some(files), Some(bytes)) = (how, self.includes, bytes) {
                // Leave malformed UTF-8 to the builtin's IncludeFailure diagnostic.
                if let Ok(text) = core::str::from_utf8(bytes) {
                    let origin = match package {
                        None => IncludeOrigin::Script,
                        Some(package) => {
                            let relative = blaze_scope::package_path::PackagePath::of(path, package, files.bump);
                            let shown = sources.shown_file(self.krate, relative.as_str(), self.alloc);
                            IncludeOrigin::Package(shown.map(|s| &*files.bump.alloc_str(s.as_str())))
                        }
                    };
                    files.supplied.set(Some(IncludedSite {
                        path: files.bump.alloc_str(path),
                        origin,
                        text: text.strip_prefix('\u{feff}').unwrap_or(text),
                        byte: None,
                    }));
                }
            }
            bytes.map_or(Included::Missing, Included::Bytes)
        };
        let current = self.includes.and_then(|files| files.current.get());
        if let Some(site) = current.filter(|s| matches!(s.origin, IncludeOrigin::Script) && !written.starts_with('/')) {
            // Normalize relative to the generated file. Only the joined record
            // can serve the result, so leaving OUT_DIR cannot reach package data.
            let Some(path) = blaze_scope::included::included_file("/", None, site.path, written, self.alloc) else {
                return Ok(Included::Outside);
            };
            return match sources.script_file(self.krate, &path) {
                Some(file) => Ok(supply(&path, None, file?)),
                None => Ok(Included::Outside),
            };
        }
        if let Some(file) = sources.script_file(self.krate, written) {
            return Ok(supply(written, None, file?));
        }
        let package = sources.folder(self.krate).ok_or(refused(HostAsk::Include))?;
        let root;
        let from = match current {
            Some(site) => site.path,
            None => {
                let file = self.file.get().ok_or(refused(HostAsk::Include))?;
                root = file.package.in_package(package, self.alloc).ok_or(refused(HostAsk::Include))?;
                root.as_str()
            }
        };
        // The one place an include's path is made, the item host's too (D96 (4): an absolute
        // path under the root the crate sees is its package's).
        let Some(path) = blaze_scope::included::included_file(package, sources.seen(self.krate), from, written, self.alloc) else {
            return Ok(Included::Outside);
        };
        // Every kind is a read of the file's bytes, listed with the calling file (the body's
        // WHOLE read of it, rule 21): `include!` in a body is parsed as one expression (the
        // Reference, "Macros", core `include!`), so its block's meaning is the file's whole
        // text, as blaze-scope's item host reads a body's `include!` (resolve.rs
        // `Host::include`). Read as a module text it was in no read list, and an edit of the
        // file left the body's check standing.
        let bytes = sources.source_data(self.krate, from, &path).known()
            .map_err(|_| HostError { ask: HostAsk::Include, why: HostWhy::Unreadable })?;
        Ok(supply(&path, Some(package), bytes))
    }

    fn place(&self, what: PlaceOf) -> Result<Place<'_>, HostError> {
        match what {
            // D96 (4): the item host's answer, byte-equal (one read, one answer in both layers).
            PlaceOf::File => {
                if let Some(site) = self.includes.and_then(|files| files.current.get()) {
                    return match site.origin {
                        IncludeOrigin::Script => Ok(Place::Text(site.path)),
                        IncludeOrigin::Package(shown) => shown.map(Place::Text).ok_or(refused(HostAsk::Place)),
                    };
                }
                let file = self.file.get().ok_or(refused(HostAsk::Place))?;
                let shown = self.shown_file.get_or_init(|| {
                    self.sources?.shown_file(self.krate, file.shown, self.alloc)
                });
                shown.as_ref().map(|text| Place::Text(text.as_str())).ok_or(refused(HostAsk::Place))
            }
            PlaceOf::ModulePath => self.module_path.map(Place::Text).ok_or(refused(HostAsk::Place)),
            // Not told which call asks: no item-relative position to answer (module doc); the
            // caller that knows asks `place_of_call`.
            PlaceOf::Line | PlaceOf::Column => Err(refused(HostAsk::Place)),
        }
    }

    /// `line!()`/`column!()` in eager input of the body call written at byte `call` of the
    /// body's text (tracing's `concat!(file!(), ":", line!())`, written by `event!` in a hand-
    /// written fn): counted in the file's text at the item's first byte plus `call`
    /// ([`Placed::of`]; `PlaceOf::counted`, the one count), the outermost written call as core
    /// `line!` says; in an item a macro call wrote, at module level or as a local
    /// ([`Placed::fixed`]), that call's place, whatever `call` is in the copy. Refused for a
    /// body with no place ([`Placed::of`] `None`). The answer is a read of the expansion
    /// ([`ExpandCx::place`]'s, cx.rs `Recorder::place`): the body's read list holds the line it
    /// read, as the item host's does.
    fn place_of_call(&self, what: PlaceOf, call: u32) -> Result<Place<'_>, HostError> {
        match what {
            PlaceOf::Line | PlaceOf::Column => {
                if let Some(site) = self.includes.and_then(|files| files.current.get()) {
                    let byte = site.byte.ok_or(refused(HostAsk::Place))?;
                    return what.counted(site.text, blaze_own::blaze_int::idx(byte)).map(Place::Number).ok_or(refused(HostAsk::Place));
                }
                let Placed { text, start, sub, fixed, edits } = self.placed.get().ok_or(refused(HostAsk::Place))?;
                let unreadable = HostError { ask: HostAsk::Place, why: HostWhy::Unreadable };
                let at = if fixed {
                    start
                } else {
                    let rel = call.checked_sub(sub).ok_or(unreadable)?;
                    let rel = super::anon::orig_offset(edits, rel).ok_or(unreadable)?;
                    start.checked_add(rel).ok_or(unreadable)?
                };
                what.counted(text, blaze_own::blaze_int::idx(at)).map(Place::Number).ok_or(unreadable)
            }
            PlaceOf::File | PlaceOf::ModulePath => self.place(what),
        }
    }

    fn run_proc_macro<'b>(&self, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'b>) -> Result<Produced<'b>, HostError> {
        self.sources.ok_or(refused(HostAsk::ProcMacro))?.run_proc_macro(self.krate, def, call, alloc)
    }
}

#[cfg(test)]
mod tests {
    use blaze_expand::{ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, Place, PlaceOf, ProcCall, Produced};
    use blaze_own::Alloc;

    use super::{BodyHost, BodySources, FilePaths, Lookup, OnceCell, Placed};

    /// One crate (index 0) of package `/package/3/`: `CARGO_PKG_NAME` is `tempo-node`,
    /// `CARGO_PKG_AUTHORS` is cargo's but not known, and one file besides the body's.
    struct One;

    impl BodySources for One {
        fn read(&self, krate: usize, path: &str) -> Option<&str> {
            (krate == 0 && path == "/package/3/src/abi.json").then_some("[]")
        }
        fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&[u8]> {
            (krate == 0 && from == "/package/3/src/lib.rs" && path == "/package/3/src/abi.json").then_some(b"[]")
        }
        fn source_data(&self, krate: usize, from: &str, path: &str) -> blaze_own::found::Found<&[u8], blaze_own::found::Unread<'_>> {
            const UNREAD: &str = "/package/3/src/unread";
            if path == UNREAD {
                return blaze_own::found::Found::Unknown(blaze_own::found::Unread { path: UNREAD, why: &"denied" });
            }
            blaze_own::found::Found::of_table(self.read_data(krate, from, path))
        }
        fn env(&self, krate: usize, name: &str) -> Result<Option<&str>, HostError> {
            match (krate, name) {
                (0, "CARGO_PKG_NAME") => Ok(Some("tempo-node")),
                (0, "CARGO_PKG_AUTHORS") => Err(HostError { ask: HostAsk::Env, why: HostWhy::Refused }),
                _ => Ok(None),
            }
        }
        fn code_environment(&self, krate: usize, inputs: &mut super::CrateInputs) -> Option<super::HashedEnvironment> {
            (krate == 0).then(|| inputs.environment_inventory(
                [("CARGO_PKG_NAME", "tempo-node")].into_iter(),
                ["CARGO_PKG_AUTHORS"].into_iter(),
            ))
        }
        fn folder(&self, krate: usize) -> Option<&str> {
            (krate == 0).then_some("/package/3/")
        }
        fn seen(&self, krate: usize) -> Option<blaze_expand::seen::SeenRoot<'_>> {
            (krate == 0).then_some(blaze_expand::seen::SeenRoot::Package)
        }
        fn shown_file<'b>(&self, krate: usize, path: &str, alloc: Alloc<'b>) -> Option<super::Covariant<'b, super::String>> {
            // As `CrateEnv::shown_file` for the dependency tempo-node 1.0.0.
            let mut out = super::Covariant::new(super::String::new(), alloc);
            core::fmt::Write::write_fmt(&mut out, format_args!("tempo-node-1.0.0/{path}")).ok()?;
            (krate == 0).then_some(out)
        }
        fn script_file(&self, _: usize, _: &str) -> Option<Result<Option<&[u8]>, HostError>> {
            None
        }
        fn run_proc_macro<'b>(&self, _: usize, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'b>) -> Result<Produced<'b>, HostError> {
            Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Failed })
        }
        // Its macros never run: nothing to file.
        fn file_left_reads(&self, _: usize, _: blaze_scope::left_reads::CallAt<'_>, _: &blaze_expand::Reads<'_>, _: core::ops::Range<usize>, _: Alloc<'_>) -> u32 {
            0
        }
        // Its one data file is in its package: nothing to tell.
        fn left_package(&self, _: usize, _: blaze_scope::include_place::LeftPackage<'_>) {}
    }

    /// A file whose second item `fn b` starts at byte 10 (line 2, column 1) and writes
    /// `tracing::info!` at its byte 13 (line 3, column 5).
    const TEXT: &str = "fn a() {}\nfn b() {\n    tracing::info!(\"x\");\n}\n";

    fn host(sources: Option<&'static dyn BodySources>) -> BodyHost<'static> {
        host_with(sources, || Some(Placed { text: TEXT, start: 10, sub: 0, fixed: false, edits: &[] }))
    }

    /// [`host`] whose body is placed by `placed` ([`super::Placed::of`]'s answer).
    fn host_with(sources: Option<&'static dyn BodySources>, placed: fn() -> Option<Placed<'static>>) -> BodyHost<'static> {
        BodyHost {
            includes: None,
            sources,
            krate: 0,
            file: Lookup::new(|| Some(FilePaths { package: crate::must_ok(blaze_scope::package_path::PackagePath::new("src/lib.rs"), "package path"), shown: "src/lib.rs" })),
            placed: Lookup::new(placed),
            shown_file: OnceCell::new(),
            module_path: Some("tempo_node::rpc"),
            blaze_edition: None,
            library_macros: |_| false,
            cfg: super::CrateCfg::atoms_only(&[("unix", None)]),
            alloc: blaze_own::testing::heap().alloc(),
        }
    }

    #[test]
    fn body_host_applies_the_callers_edition_to_rust_macros() {
        use blaze_expand::{
            BlazeEdition, Call, CallSite, DefAt, DefSite, Edition, ExpandError, Expanded,
            Export, ForbiddenMacroKind, LocalInner, TokenStream, expand, lex,
        };
        use blaze_id::{ContentId, CrateItemKey};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_scope::task::Serial;

        struct Caller;
        impl<'a> SourceTexts<'a> for Caller {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == "/caller/lib.rs").then_some("#![no_core]\npub fn f() {}")
            }
        }

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "caller frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let site = CallSite::root(Edition::E2024);
        let at = DefAt {
            site: DefSite { krate: CrateItemKey(ContentId([1; 32])), module: None },
            edition: site.edition,
            export: Export::Local,
            local_inner: LocalInner::No,
            transparency: None,
        };
        let def = MacroDefinition::rules(crate::must_ok(lex("() => { 7 }", site.edition, alloc), "rules"), at);
        let args = TokenStream::new_in(alloc);
        let call = Call::fn_like(&args, site);
        for (manifest, expected) in [
            ("2024", None),
            ("blaze-2026.11", Some(BlazeEdition::Blaze2026_11)),
            ("blaze-2027", Some(BlazeEdition::Blaze2027)),
        ] {
            let package = crate::must_ok(edition::PackageEdition::of_manifest(manifest), "edition");
            let input = CrateInput {
                name: "caller",
                key: CrateItemKey(ContentId::of("caller", manifest.as_bytes())),
                root: "/caller/lib.rs",
                shown_from: "/caller/",
                edition: Edition::E2024,
                implicit: blaze_unit_graph::implicit(package, &blaze_unit_graph::UnitKind::Lib),
                features: &[], deps: &[], cfg: &[], script: None,
            };
            let names = crate::must_ok(resolve_crates(&[input], Sysroot::default(), &Caller, &Serial, bump), "resolve caller");
            let (item, module, _) = crate::must_some(names.items(0)
                .find(|(key, _, _)| names.item_text(*key).and_then(|row| row.name) == Some("f")), "caller function");
            let host = BodyHost::of(&names, None, 0, item, module, alloc);
            assert_eq!(host.blaze_edition(), expected);
            let result = expand(&def, &call, &host, alloc);
            match expected {
                Some(edition) => assert_eq!(result.err(), Some(ExpandError::MacrosForbiddenInBlazeEdition {
                    edition, kind: ForbiddenMacroKind::MacroRules,
                })),
                None => assert!(matches!(result, Ok(Expanded::Expansion(out))
                    if !out.tokens.is_empty() && out.diagnostics.is_empty())),
            }
        }
    }

    /// CLEAN: a body's `env!("CARGO_PKG_NAME")` reads the crate's environment (was refused by
    /// `NoHost`: tempo census 13, `34 Macro ::core::env`); `file!()` in eager input is the
    /// file's stable name, never a machine path; an include reads under the package.
    /// core's `env!` doc (pinned library, `macros/mod.rs`): "Inspects an environment variable
    /// at compile time. This macro will expand to the value of the named environment variable
    /// at compile time, yielding an expression of type `&'static str`." Prints nothing; passes.
    #[test]
    fn a_body_s_env_reads_the_crate_s_environment_and_its_file_is_the_stable_name() {
        static SOURCES: One = One;
        let h = host(Some(&SOURCES));
        assert_eq!(h.env("CARGO_PKG_NAME"), Ok(Some("tempo-node")));
        // D96 (4): a dependency's file by name and version, as the item host answers it.
        assert_eq!(h.place(PlaceOf::File), Ok(Place::Text("tempo-node-1.0.0/src/lib.rs")));
        assert_eq!(h.place(PlaceOf::ModulePath), Ok(Place::Text("tempo_node::rpc")));
        assert_eq!(h.include("abi.json", IncludeAs::Str), Ok(Included::Bytes(&b"[]"[..])));
        assert_eq!(h.include("unread", IncludeAs::Bytes), Err(HostError { ask: HostAsk::Include, why: HostWhy::Unreadable }));
        assert_eq!(h.include("missing", IncludeAs::Bytes), Ok(Included::Missing));
        assert_eq!(h.include("../../outside.rs", IncludeAs::Str), Ok(Included::Outside));
        // D96 (4): `include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/abi.json"))` reads the
        // package's file; any other absolute path names the machine and stays outside.
        assert_eq!(h.include("/package/src/abi.json", IncludeAs::Str), Ok(Included::Bytes(&b"[]"[..])));
        assert_eq!(h.include("/etc/abi.json", IncludeAs::Str), Ok(Included::Outside));
    }

    /// REFUSED: a name the crate is compiled without is unset, which blaze-expand makes the
    /// Reference's error ("If the environment variable is not defined, then a compilation
    /// error will be emitted": core's `env!` doc); a name cargo sets to a value not known, a
    /// host with no sources, and `line!()` in eager input (no call position given) are
    /// refused by name, never answered. Prints nothing; passes.
    #[test]
    fn an_unset_name_is_none_and_an_unknown_one_is_refused() {
        static SOURCES: One = One;
        let h = host(Some(&SOURCES));
        let env_refused = HostError { ask: HostAsk::Env, why: HostWhy::Refused };
        assert_eq!(h.env("TEMPO_NOT_SET"), Ok(None));
        assert_eq!(h.env("CARGO_PKG_AUTHORS"), Err(env_refused));
        assert_eq!(host(None).env("CARGO_PKG_NAME"), Err(env_refused));
        assert_eq!(h.place(PlaceOf::Line), Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused }));
    }

    /// tempo t1855d: tracing's `event!` writes `concat!(file!(), ":", line!())` in a body;
    /// `line!()` in that eager input was refused (`BodyHost::place`, no call told). Told the
    /// written call's item-relative start (blaze-zir by_name.rs `BodyCx`), the host counts in
    /// the file at the item's first byte plus it: `tracing::info!` at the body's byte 13 is
    /// line 3, column 5 (core `line!`: "the first macro invocation leading up to the
    /// expansion"; `column!`: 1-based, in characters). Twin: the body's byte 0 is the item's
    /// own line 2, column 1. Control: `place` alone still refuses `line!()`, `file!()` is the
    /// same answer either way, and an item a macro wrote (no text placed) is refused by name.
    /// Prints nothing; passes.
    #[test]
    fn a_body_call_s_line_is_its_written_call_s_in_the_file() {
        static SOURCES: One = One;
        let h = host(Some(&SOURCES));
        assert_eq!((h.place_of_call(PlaceOf::Line, 13), h.place_of_call(PlaceOf::Column, 13)), (Ok(Place::Number(3)), Ok(Place::Number(5))));
        assert_eq!((h.place_of_call(PlaceOf::Line, 0), h.place_of_call(PlaceOf::Column, 0)), (Ok(Place::Number(2)), Ok(Place::Number(1))), "twin: the item's own first byte");
        let refused = HostError { ask: HostAsk::Place, why: HostWhy::Refused };
        assert_eq!(h.place(PlaceOf::Line), Err(refused), "control: no call told");
        assert_eq!(h.place_of_call(PlaceOf::File, 13), h.place(PlaceOf::File), "control: `file!()` is the body's file either way");
        let written_by_a_macro = host_with(Some(&SOURCES), || None);
        assert_eq!(written_by_a_macro.place_of_call(PlaceOf::Line, 13), Err(refused), "control: an item a macro wrote is not placed here");
        let past = h.place_of_call(PlaceOf::Line, 1000);
        assert_eq!(past, Err(HostError { ask: HostAsk::Place, why: HostWhy::Unreadable }), "a call past the file is unreadable, never a line");
    }

    /// tempo rt-loop a2000 (394 items not checked): tracing's `event!` writes its callsite
    /// `static` in the user's fn, and the static's initializer holds `concat!(file!(), ":",
    /// line!())`. Since local statics are checked as bodies of their own (every_body.rs), that
    /// initializer was lowered with a host placed at the LOCAL key, which the names do not place:
    /// `line!()` was refused. Placed as a copy at the outermost call (`fixed`: the `info!` at
    /// byte 13 of `fn b`, file byte 23), every call in the copy is that call's line 3, column 5
    /// (core `line!`: "the first macro invocation leading up to the expansion"), whatever its
    /// byte in the copy. Twin: the same place not fixed counts the call's own byte (byte 0 is
    /// line 3, column 5; byte 5 is column 10). Control: `place` alone still refuses `line!()`.
    /// Prints nothing; passes.
    #[test]
    fn a_call_in_a_local_a_macro_wrote_is_placed_at_the_outermost_call() {
        static SOURCES: One = One;
        let copy = host_with(Some(&SOURCES), || Some(Placed { text: TEXT, start: 23, sub: 0, fixed: true, edits: &[] }));
        assert_eq!((copy.place_of_call(PlaceOf::Line, 0), copy.place_of_call(PlaceOf::Column, 0)), (Ok(Place::Number(3)), Ok(Place::Number(5))));
        assert_eq!((copy.place_of_call(PlaceOf::Line, 400), copy.place_of_call(PlaceOf::Column, 400)), (Ok(Place::Number(3)), Ok(Place::Number(5))), "any byte of the copy: the call's place");
        let written = host_with(Some(&SOURCES), || Some(Placed { text: TEXT, start: 23, sub: 0, fixed: false, edits: &[] }));
        assert_eq!((written.place_of_call(PlaceOf::Line, 0), written.place_of_call(PlaceOf::Column, 5)), (Ok(Place::Number(3)), Ok(Place::Number(10))), "twin: a written local counts its own byte");
        let prefixed = host_with(Some(&SOURCES), || Some(Placed { text: TEXT, start: 10, sub: 18, fixed: false, edits: &[] }));
        assert_eq!((prefixed.place_of_call(PlaceOf::Line, 18), prefixed.place_of_call(PlaceOf::Column, 18)), (Ok(Place::Number(2)), Ok(Place::Number(1))), "prefix byte maps to expression start");
        assert_eq!((prefixed.place_of_call(PlaceOf::Line, 31), prefixed.place_of_call(PlaceOf::Column, 31)), (Ok(Place::Number(3)), Ok(Place::Number(5))), "prefix-shifted call preserves line and column");
        assert_eq!(prefixed.place_of_call(PlaceOf::Line, 17), Err(HostError { ask: HostAsk::Place, why: HostWhy::Unreadable }), "call inside synthetic prefix is unreadable");
        assert_eq!(copy.place(PlaceOf::Line), Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused }), "control: no call told");
    }
}
