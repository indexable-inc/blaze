//! The `CrateScope` task: one crate's names resolved from its dependencies' records
//! (docs/plan/design/drive.md).
//!
//! The world (blaze-world: every crate's `CrateInput`, its key and where its files are) is
//! made once a command from the `UnitGraph` record, the lock, the pinned toolchain on the
//! shelf under the home and the fetched sources' records. The `UnitGraph` job's record names
//! one `CrateScope` part per crate of the world ([`parts`]), its subject the crate's key: a
//! dependent names a dependency's record from the key alone.
//!
//! A task asks for its direct dependencies' and the sysroot crates' records, then runs
//! blaze-scope's `resolve_crate`; a `Need` from it asks for those records too and enters again.
//! The record is a head, then the exports record, the inner one, the names record and the
//! items record ([`sections`]); its out is the digest of the EXPORTS only, so a private change does not move a dependent. The task's key is the crate's key (an
//! identity, no text): every checkout file the resolution read is listed in its reads as that
//! file's `Surface`, so a body edit (every `Surface` out unchanged) runs no `CrateScope` task,
//! and a signature edit runs that crate's. A fetched or toolchain file is under the key.
//!
//! A crate whose unit has a build script reads that script's run, its unit's `Script` record
//! (scripts.rs, decision D115 (B)): the task Needs it, joins its `rustc-cfg` atoms and record
//! into the crate's input and its `OUT_DIR` and `rustc-env` pairs into the crate's
//! environment, and lists it in its reads; never in its key.
//!
//! Proc macro calls run through the world's runner (`Names::procs`, proc_runner.rs; names/scope.rs
//! `run_proc_macro`). The public crates' records (the toolchain's and checksummed registry
//! archives') go to the machine store ([`tell_public`]); a project's own stay in its store.
//!
//! Interim: a path package must be a workspace member (each is read under its own directory;
//! one outside the workspace root is refused by name); the world and the records are held in
//! the global allocator for the command.

use std::alloc::Global;
use std::string::String;

use blaze_build::compiled_world::{ChunkItem, split_top_level_chunks};
use blaze_drive::{Kind, Name, TaskFailure, Why};
use blaze_fetch::SourceId;
use blaze_fetch::pack::PackView;
use blaze_ids::ContentId;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::Alloc;
use blaze_scope::names_cells::{Section, VerifiedAppend, VerifiedOwned, VerifiedSlot, VerifiedWhole};
use blaze_unit_graph::{Records, StoreSources};
use blaze_world::crate_list::{CrateGraph, CrateList};
use blaze_world::{Fetched, Listed, Tree, World, WorldError};
use bstd::cx::Cx;
use bstd::int::Int;
use bstd::fs::{Dir, ReadOnly, ReadWrite};
use bstd::path::Path;
use bstd::mem::{Bytes, Frame};

use crate::CliError;
use crate::fetch::FetchEnv;
use crate::store::Store;

pub(crate) use blaze_cli_records::expansion_texts;
pub(crate) mod failed_call;
pub(crate) mod module_missing;
pub(crate) mod include_outside;
pub(crate) mod test_marks;
pub(crate) mod metered;
mod scope;

pub(crate) mod sections {
    pub(crate) use blaze_cli_records::sections::{
        ALIGN, FORM, HEAD, MAGIC, SECTIONS, Section, Sections, SectionsError, cell_of, next_section, sections,
    };

    pub(crate) fn write(unresolved: u32, parts: [&[u8]; SECTIONS]) -> blaze_own::Box<[u8], super::Global> {
        blaze_cli_records::sections::write(unresolved, parts, super::Global)
    }

    /// Tests: the one crate whose dependency payload, as a dependent read it from the store, is
    /// kept for the test to look at ([`watch`]). Set by the one test that reads it.
    #[cfg(test)]
    pub(crate) static WATCHED: blaze_core::lock::Lock<Watched> =
        blaze_core::lock::Lock::new("names.watched (tests)", Watched { krate: "", payload: std::vec::Vec::new() });

    /// The crate a test watches and its payload once read.
    #[cfg(test)]
    pub(crate) struct Watched {
        pub krate: &'static str,
        pub payload: std::vec::Vec<u8>,
    }

    /// Tests: the first payload WRITTEN with a non-empty tests section, kept for the test to look at
    /// ([`watch_tests`]). A test unit is no dependency of anything, so [`WATCHED`] never sees it.
    #[cfg(test)]
    pub(crate) static WATCHED_TESTS: blaze_core::lock::Lock<Watched> =
        blaze_core::lock::Lock::new("names.watched_tests (tests)", Watched { krate: "", payload: std::vec::Vec::new() });

    /// A payload as the names step wrote it: kept when its crate is the one watched and its tests
    /// section is not empty (the crate's test unit, not its plain library).
    #[cfg(test)]
    pub(crate) fn watch_tests(krate: &str, payload: &[u8], tests: &[u8]) {
        let mut watched = WATCHED_TESTS.lock();
        if !watched.krate.is_empty() && watched.krate == krate && !tests.is_empty() && watched.payload.is_empty() {
            watched.payload.extend_from_slice(payload);
        }
    }

    /// A dependency's payload as read from the store: kept when its crate is the one watched.
    #[cfg(test)]
    pub(crate) fn watch(krate: &str, payload: &[u8]) {
        let mut watched = WATCHED.lock();
        if !watched.krate.is_empty() && watched.krate == krate && watched.payload.is_empty() {
            watched.payload.extend_from_slice(payload);
        }
    }
}

// The subject and source domains name the payload's form ([`sections::FORM`] 6) and its producer:
// an old home's records (form 1: exports then inner; form 2: no tests section; "3": form 3 by
// the old name fill, before blaze-scope's cell core became the writer; "4": form 3, without the
// expansion texts; "5": an out of the names record alone, see [`OUT_DOMAIN`]; "6": a names
// section of names record version 1, without the failed calls; "7": form 4, without the link
// table; "8": form 5, without the cell table; "9": a cell table without the names section's
// whole row; "10": a cell table without the `MemberOf`, `VariantOf` and `Beginning` rows, whose
// readers would read those cells absent; "11": an items record of version 8, whose item rows
// hold no `extern` block ABI, and `Item` cells that do not cover it; "12": the expansion texts
// section (form 3) in place of the expansions directory, the texts and columns in the record
// itself); "13": a cell table whose `Module` cell still held the module's textual macro list and
// marks, with no `Textual` or `Incoherent` cell (lane BH1: blaze-scope names_cells.rs, cell
// digest domain 2), whose readers would read those cells absent) are under other names, never
// found, made again. Source 14 reported every unresolved path as a missing name.
// The subject's domain is blaze-drive key.rs `CRATE_SCOPE_DOMAIN` (the name's one home,
// `crate_scope_name`): it names the crate's task, not its record's form, so a form change
// moves this source domain alone (every key moves; the name a reader reads by stays). Bump it
// there only when what a name stands for changes. Source 18: D104 implicit `fn main` reads on
// blaze-edition binary roots (engine_names.rs `finish`, rule 21) and expansion record keys in
// `OUT_DOMAIN` 3. Source 19: `CrateScope` form 7 (32-byte `NameCell` rows + columnar `ItemsRecord` v14).
// Source 20: `OUT_DOMAIN` 4 digests exports + Section 2 (`names_record`) + Section 3
// (`items_record`) + expansions directory instead of dead `done.inner`.
// Source 21: Section 6 (`links`) `TABLE_FORM` 2 includes Rust `.init_array` / `__mod_init_func`
// initializer statics.
// Source 22: `scope_record::VERSION` 10 and `expansion_records::RECORD_FORM` 3 (84-byte
// hygiene-bearing `TextMark`s in expansion `OriginColumn`s); invalidates pre-`083ffadb3`
// `CrateScope` records whose expansion directories point to form-2 expansion records.
const SOURCE_DOMAIN: &str = "blaze-cli crate scope source 22";
/// The out: the exports record, Section 2 (`NAMES_OUT_DOMAIN`), Section 3 (`ITEMS_OUT_DOMAIN`),
/// the crate's expansion record keys (`EXPANSIONS_OUT_DOMAIN`), AND the checkout files the crate
/// holds ([`crate_out`]). "1" was the names record alone, but a body's check reads its crate's
/// items record to find which crate owns its file (body_types.rs `prepare`): a module file
/// created gave a new record at an EQUAL out, so a reader handed the old record (settled
/// standing, then made again: the drive does not re-enter readers of an equal out) kept "no
/// crate's names record lists this file" while a fresh home did not (rule 21; main.rs
/// `edits_of_module_files_answer_as_a_fresh_home`). "3" adds each macro expansion call's content
/// record key so editing inside a macro-expanded item (such as D104's implicit `fn main`) moves
/// `CrateScope`'s `WHOLE` out too. "4" replaces the discarded `done.inner` serialization with
/// Section 2 (`names_record`) and Section 3 (`items_record`) digests.
const OUT_DOMAIN: &str = "blaze-cli crate scope out 4";
const EXPANSIONS_OUT_DOMAIN: &str = "blaze-cli crate scope expansions out 1";
const NAMES_OUT_DOMAIN: &str = "blaze-cli crate scope names out 1";
const ITEMS_OUT_DOMAIN: &str = "blaze-cli crate scope items out 1";
/// The rule named by resolver refusals from both check drivers.
pub(crate) const RULE: &str = "names.rs";

/// Policy governing `unsafe`, FFI/ABI escapes, and inline assembly in non-blessed crates.
///
/// Folded into `CrateScope`, `BodyCheck`, and `Lint` keys/options (Rule 21) so toggling
/// `--allow-unsafe` never reuses a cached verdict from the opposite policy.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) enum UnsafePolicy {
    /// Standard Rust semantics (global default for local workspaces and remote runs; isolation is
    /// enforced by the fail-closed OS/capability sandbox + SFI): every crate may use `unsafe`,
    /// FFI, and inline assembly.
    #[default]
    Allow,
    /// Opt-in strict policy: non-blessed crates may not use `unsafe`, `extern` blocks,
    /// `#[no_mangle]`, `#[export_name]`, `#[link_section]`, `static mut`, or `asm!`.
    ForbidNonBlessed,
}

impl UnsafePolicy {
    /// Whether non-blessed crates are forbidden from using `unsafe`, FFI/ABI escapes, and `asm!`.
    #[inline]
    pub(crate) const fn forbids_non_blessed(self) -> bool {
        matches!(self, UnsafePolicy::ForbidNonBlessed)
    }

    /// Single-byte key tag folded into task keys when policy enforcement is active.
    #[inline]
    pub(crate) const fn tag(self) -> u8 {
        match self {
            UnsafePolicy::Allow => 0,
            UnsafePolicy::ForbidNonBlessed => 1,
        }
    }
}

/// Platform crates blessed to contain `unsafe` even under [`UnsafePolicy::ForbidNonBlessed`],
/// ONLY when verified to come from the trusted toolchain/sysroot origin (never trusting an
/// arbitrary crates.io or remote checkout crate merely named `"core"` or `"std"`).
pub(crate) const BLESSED_PLATFORM_CRATES: &[&str] = &[
    "core",
    "alloc",
    "std",
    "proc_macro",
    "bstd",
    "blaze_own",
    "blaze_sys",
    "blaze_std",
];

/// Anti-spoofing check: returns `true` iff `crate_name` is a blessed platform crate AND its
/// origin is verified to be the trusted toolchain/sysroot (`Origin::Toolchain(_)` /
/// `CrateGraph::toolchain`).
#[inline]
pub(crate) fn is_blessed_platform_crate(crate_name: &str, is_trusted_origin: bool) -> bool {
    is_trusted_origin && BLESSED_PLATFORM_CRATES.contains(&crate_name)
}

/// A Stage-1 (crate-scope / FFI / ABI / `static mut`) violation of [`UnsafePolicy::ForbidNonBlessed`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Stage1UnsafeViolation {
    pub(crate) construct: &'static str,
    pub(crate) detail: String,
}

/// Token-scans `text` using `blaze_lex` for Stage-1 forbidden constructs:
/// `extern` blocks (`extern {` / `extern "..." {`), `#[no_mangle]`, `#[export_name]`,
/// `#[link_section]`, and `static mut`.
pub(crate) fn scan_stage1_unsafe_tokens(text: &str) -> Option<(&'static str, &'static str)> {
    use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};

    let mut offset = 0usize;
    let mut prev1: Option<(TokenKind, &str)> = None;
    let mut prev2: Option<(TokenKind, &str)> = None;
    let mut attr_depth: u32 = 0;

    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = bstd::int::idx(token.len);
        let slice = text.get(offset..offset + len).unwrap_or("");
        offset = offset.saturating_add(len);

        if matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. } | TokenKind::Frontmatter { .. }) {
            continue;
        }
        if token.kind == TokenKind::Eof { break; }

        // Track `# [ ... ]` / `# ! [ ... ]` attribute brackets.
        if token.kind == TokenKind::OpenBracket {
            let starts_attr = matches!(prev1, Some((TokenKind::Pound, _)))
                || (matches!(prev1, Some((TokenKind::Bang, _)))
                    && matches!(prev2, Some((TokenKind::Pound, _))));
            if starts_attr {
                attr_depth = attr_depth.saturating_add(1);
            } else if attr_depth > 0 {
                attr_depth = attr_depth.saturating_add(1);
            }
        } else if token.kind == TokenKind::CloseBracket && attr_depth > 0 {
            attr_depth -= 1;
        }

        if attr_depth > 0 && token.kind == TokenKind::Ident {
            match slice {
                "no_mangle" => return Some(("#[no_mangle]", "symbol export attribute `#[no_mangle]`")),
                "export_name" => return Some(("#[export_name]", "symbol export attribute `#[export_name]`")),
                "link_section" => return Some(("#[link_section]", "linker section attribute `#[link_section]`")),
                _ => {}
            }
        }

        // `static mut`
        if token.kind == TokenKind::Ident
            && slice == "mut"
            && matches!(prev1, Some((TokenKind::Ident, "static")))
        {
            return Some(("static mut", "mutable static item `static mut`"));
        }

        // `extern {` or `extern "<abi>" {`
        if token.kind == TokenKind::OpenBrace {
            let bare_extern = matches!(prev1, Some((TokenKind::Ident, "extern")));
            let abi_extern = matches!(
                prev1,
                Some((
                    TokenKind::Literal {
                        kind: LiteralKind::Str { .. } | LiteralKind::RawStr { .. },
                        ..
                    },
                    _,
                ))
            ) && matches!(prev2, Some((TokenKind::Ident, "extern")));
            if bare_extern || abi_extern {
                return Some(("extern block", "foreign `extern` block"));
            }
        }

        prev2 = prev1;
        prev1 = Some((token.kind, slice));
    }
    None
}

/// Stage-1 enforcement for [`UnsafePolicy::ForbidNonBlessed`] on a non-blessed crate's resolved
/// `CrateScope` payload and source files.
///
/// Checks both the compiled `links` + `items` sections (catching macro-expanded `extern` blocks,
/// `#[no_mangle]`, `#[export_name]`, and `#[link_section]` init statics) and the crate's source
/// files via [`scan_stage1_unsafe_tokens`] (catching every `#[link_section]` and `static mut`).
pub(crate) fn check_stage1_unsafe_policy(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    packs: crate::job_texts::Packs<'_>,
    crate_name: &str,
    payload: &[u8],
    _checkout_files: &[String],
    alloc: Alloc<'_>,
) -> Option<Stage1UnsafeViolation> {
    let make = |construct: &'static str, detail: String| Stage1UnsafeViolation { construct, detail };

    let secs = match sections::sections(payload) {
        Ok(secs) => secs,
        Err(err) => {
            return Some(make(
                "missing items section",
                std::format!(
                    "crate `{crate_name}` has an unreadable crate-scope payload ({err:?}); cannot verify stage1 unsafe policy without `items` section"
                ),
            ));
        }
    };

    // 1. Check Section 6 (`links`) for FFI decls, foreign symbols, exports, and init sections.
    if !secs.links.is_empty() {
        let links = match blaze_ladder::native_links::open_table(secs.links, alloc) {
            Ok(blaze_ladder::native_links::Table::Links(links)) => links,
            Ok(blaze_ladder::native_links::Table::Refused(why)) => {
                return Some(make("refused links", std::format!("crate `{crate_name}`: {why}")));
            }
            Err(why) => return Some(make("invalid links", std::format!("crate `{crate_name}`: {why:?}"))),
        };
        if let Some(decl) = links.decls.first() {
            return Some(make(
                "extern block",
                std::format!(
                    "crate `{crate_name}` links native library `{}` (`#[link]` / `extern` block), which is disallowed without `--allow-unsafe`",
                    decl.name
                ),
            ));
        }
        if let Some(foreign) = links.foreign.first() {
            return Some(make(
                "extern block",
                std::format!(
                    "crate `{crate_name}` declares foreign symbol `{foreign}` in an `extern` block, which is disallowed without `--allow-unsafe`"
                ),
            ));
        }
        if let Some(export) = links.exports.first() {
            return Some(make(
                "#[no_mangle] / #[export_name]",
                std::format!(
                    "crate `{crate_name}` exports unmangled symbol `{}` (`#[no_mangle]` / `#[export_name]`), which is disallowed without `--allow-unsafe`",
                    export.name
                ),
            ));
        }
        if let Some(init) = links.inits.first() {
            return Some(make(
                "#[link_section]",
                std::format!(
                    "crate `{crate_name}` places an item in linker section `{}` (`#[link_section]`), which is disallowed without `--allow-unsafe`",
                    init.section
                ),
            ));
        }
    }

    // 2. Section 3 (`items`) is mandatory for stage1 unsafe policy verification (Rule 3: no
    //    fallback disk re-scan).
    if secs.items.is_empty() {
        return Some(make(
            "missing items section",
            std::format!(
                "crate `{crate_name}` has an empty `items` section; cannot verify stage1 unsafe policy without `items` section"
            ),
        ));
    }
    let items = match blaze_scope::items_record::ItemsRecord::open(secs.items, alloc) {
        Ok(items) => items,
        Err(err) => {
            return Some(make(
                "invalid items section",
                std::format!(
                    "crate `{crate_name}` has an unreadable `items` section ({err:?}); cannot verify stage1 unsafe policy"
                ),
            ));
        }
    };

    for i in 0..items.items() {
        let Ok(Some(row)) = items.item_at(i) else { continue };
        if row.kind == blaze_surface::ItemKind::ExternBlock || row.foreign.is_some() {
            let sym = row.name.unwrap_or("<extern>");
            return Some(make(
                "extern block",
                std::format!(
                    "crate `{crate_name}` contains an `extern` block / foreign item `{sym}`, which is disallowed without `--allow-unsafe`"
                ),
            ));
        }
        if row.export_no_mangle {
            let sym = row.name.unwrap_or("<item>");
            return Some(make(
                "#[no_mangle]",
                std::format!(
                    "crate `{crate_name}` uses `#[no_mangle]` on `{sym}`, which is disallowed without `--allow-unsafe`"
                ),
            ));
        }
        if row.export_name {
            let sym = row.name.unwrap_or("<item>");
            return Some(make(
                "#[export_name]",
                std::format!(
                    "crate `{crate_name}` uses `#[export_name]` on `{sym}`, which is disallowed without `--allow-unsafe`"
                ),
            ));
        }
    }

    // 3. Token-scan every source file belonging to the crate (both `/0/` checkout files
    //    and `/<pack>/` fetched crate files) for `#[link_section]`, `static mut`,
    //    `#[no_mangle]`, `#[export_name]`, and `extern` blocks.
    let mut file_buf = Bytes::new_in(cx.frame(), "stage1 unsafe policy scan");
    for i in 0..items.files() {
        let Ok(at) = u32::try_from(i) else {
            return Some(make("too many files", std::format!("crate `{crate_name}`: file {i} exceeds the record index range")));
        };
        let Ok(Some(file)) = items.file_surface(at) else {
            return Some(make("invalid file", std::format!("crate `{crate_name}`: file {i} cannot be inspected")));
        };
        let path_str = file.path.as_str();
        let Some(rest) = path_str.strip_prefix('/') else { continue };
        let Some((tree_str, inner)) = rest.split_once('/') else { continue };
        let Ok(tree_id) = tree_str.parse::<usize>() else { continue };
        let text: Option<&str> = if tree_id == 0 {
            file_buf.clear();
            Path::new(inner)
                .ok()
                .and_then(|p| root.read_all(cx, &p, &mut file_buf).ok())
                .and_then(|_| core::str::from_utf8(file_buf.as_slice()).ok())
        } else {
            packs
                .tree(cx, cx.frame(), tree_id)
                .and_then(|pack| pack.read_str_slice(inner, cx.frame()).ok().flatten())
        };
        if let Some((construct, desc)) = text.and_then(scan_stage1_unsafe_tokens) {
            return Some(make(
                construct,
                std::format!(
                    "crate `{crate_name}` ({}) uses {desc}, which is disallowed without `--allow-unsafe`",
                    file.shown
                ),
            ));
        }
    }

    None
}


/// Why the names world of a command could not be made.
#[derive(Debug)]
pub enum NamesError {
    /// The unit graph record does not decode.
    Graph(blaze_unit_graph::record::RecordRefused),
    /// No lock was read this command.
    NoLock,
    /// `HOME` or `PWD` is not set: the toolchain's shelf is under the home, reached from the start.
    NoHome,
    /// The frame that holds the names step's files could not be reserved.
    Frame,
    /// The toolchain's shelf could not be reached.
    Shelf(crate::toolchain::ShelfError),
    /// The pinned toolchain could not be opened (its words).
    Toolchain(String),
    /// The fetched sources could not be opened (their words).
    Sources(String),
    /// The sources store's folder under the home could not be opened (fetch.rs `sources_dir`):
    /// its typed error, plain `Send` data (a `NamesError` crosses the names worker's thread).
    SourcesDir(crate::fetch::SourcesDirError),
    /// The world could not be laid out (its words).
    World(String),
    /// The workspace's members were not matched to the lock this command (its finding is on
    /// the root's units): no member's directory is known.
    NoMembers,
    /// Two members whose directory is one: neither's files can be told apart.
    SharedDirectory { first: String, second: String, dir: String },
    /// A path package the graph reaches that is no member of the workspace (a path dependency
    /// outside the workspace root): the names step reads members' directories only. `dependent`
    /// is the first unit that depends on it, `None` when none does.
    PathNotMember { package: String, dependent: Option<String> },
    /// The crate list (blaze-world crate_list.rs) was not written from the world, or does not
    /// open: a version 5 list of an old home is refused here, and the graph is made again (D160).
    List(blaze_world::crate_list::ListError),
    /// A row of the crate list whose planners' fact this crate cannot read (`what`): a script
    /// part of another kind than `Script`, a placement byte no `RanAs` has.
    ListFact { row: usize, what: &'static str },
    /// Under test only: the list just written answers otherwise than the world it was written
    /// from ([`Names::list_differences`], the oracle every test world's discovery runs).
    ListDiffers(ListDiffers),
}

/// What [`Names::differences_from`] found when the list and the world disagree: how many facts
/// differ, and the first as typed data (its crate's row and name, the fact, both values; rule
/// 19: a refusal names the first offender, not only a count). Small and plain `Send` data: it
/// rides in [`NamesError`] and [`WorldWhy`], so in every `Result<_, CliError>` (main.rs's size
/// assert); it held a 768-byte text until 2026-11-28.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ListDiffers {
    pub(crate) differences: usize,
    pub(crate) first: FirstDiffer,
}

/// The first fact the list answers otherwise than the world ([`ListDiffers`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct FirstDiffer {
    /// The world's crate the fact is of; `None` for a fact of the whole list.
    pub(crate) krate: Option<CrateAt>,
    pub(crate) fact: ListedFact,
    pub(crate) list: FactValue,
    pub(crate) world: FactValue,
}

/// A crate by its row in the world and its name's head ([`FirstDiffer::krate`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct CrateAt {
    pub(crate) row: usize,
    pub(crate) name: TextHead,
}

/// A name or a path in a [`FirstDiffer`], by its first 14 bytes (16 in all): the refusal owns
/// no text, whose owner (the world or the list) is gone by the time it is printed; a crate
/// name of 14 bytes or fewer is kept whole.
pub(crate) type TextHead = blaze_own::TextHead<14>;

/// Which fact differs ([`FirstDiffer::fact`]): one of blaze-world's (`each_difference`), or one
/// of the planners' facts this crate compares itself ([`Names::differences_from`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ListedFact {
    List(blaze_world::crate_list::Fact),
    ScopeRow,
    Label,
    ScriptPart,
    ScriptRoot,
    ScriptModule,
    Public,
    ScriptRuns,
    ScriptRun,
    MacroSubjects,
}

impl core::fmt::Display for ListedFact {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let words = match self {
            ListedFact::List(fact) => return write!(f, "{fact}"),
            ListedFact::ScopeRow => "the row of its scope subject",
            ListedFact::Label => "its label (name, macro side)",
            ListedFact::ScriptPart => "its build script's part name",
            ListedFact::ScriptRoot => "its build script's root",
            ListedFact::ScriptModule => "its build script's module (subject, placement)",
            ListedFact::Public => "its public word",
            ListedFact::ScriptRuns => "the script runs (subject, unit, side)",
            ListedFact::ScriptRun => "a script run's row (unit, side, name, version, producers)",
            ListedFact::MacroSubjects => "the proc-macro subjects",
        };
        f.write_str(words)
    }
}

/// One side's value of a differing fact ([`FirstDiffer`]), in a small form: a digest or a key by
/// its first 8 bytes (all the refusal ever showed of one), a text by its head.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FactValue {
    Text(TextHead),
    Flag(bool),
    /// A row or crate index.
    At(usize),
    /// A count of entries.
    Count(usize),
    /// A crate key, a pack name, a digest or a subject: its first 8 bytes.
    Id([u8; 8]),
    /// A build script's part name: its kind byte and its subject's first 8 bytes.
    Part { kind: u8, subject: [u8; 8] },
    /// A build script's module: its subject's first 8 bytes and its placement.
    Module { subject: [u8; 8], ran_as: crate::scripts::RanAs },
    /// A crate's label: its name's head and whether it is of the macro side.
    Label { name: TextHead, macro_side: bool },
    /// A row is there, another than the other side's.
    Other,
    /// The side holds no value (no row, no entry, no tree).
    None,
}

/// The first 8 bytes of `id`.
fn head8(id: &[u8]) -> [u8; 8] {
    let mut head = [0u8; 8];
    head.copy_from_slice(&id[..8]);
    head
}

impl FactValue {
    fn of_shown(shown: blaze_world::crate_list::Shown<'_>) -> FactValue {
        use blaze_world::crate_list::Shown;
        match shown {
            Shown::Text(text) => FactValue::Text(TextHead::of(text)),
            Shown::Flag(flag) => FactValue::Flag(flag),
            Shown::At(at) => FactValue::At(at),
            Shown::Count(count) => FactValue::Count(count),
            Shown::Id(id) => FactValue::Id(head8(&id)),
            Shown::None => FactValue::None,
        }
    }

    fn of_part(name: Option<[u8; 33]>) -> FactValue {
        name.map_or(FactValue::None, |name| FactValue::Part { kind: name[0], subject: head8(&name[1..]) })
    }

    fn of_module(module: Option<(ContentId, crate::scripts::RanAs)>) -> FactValue {
        module.map_or(FactValue::None, |(subject, ran_as)| FactValue::Module { subject: head8(&subject.0), ran_as })
    }
}

impl core::fmt::Display for FactValue {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            FactValue::Text(text) => write!(f, "`{text}`"),
            FactValue::Flag(flag) => write!(f, "{flag}"),
            FactValue::At(at) => write!(f, "{at}"),
            FactValue::Count(count) => write!(f, "{count} entries"),
            FactValue::Id(id) => write!(f, "{}", blaze_hex::Hex(id)),
            FactValue::Part { kind, subject } => write!(f, "part kind {kind}, subject {}", blaze_hex::Hex(subject)),
            FactValue::Module { subject, ran_as } => write!(f, "module {} placed {ran_as:?}", blaze_hex::Hex(subject)),
            FactValue::Label { name, macro_side } => write!(f, "`{name}` (macro side {macro_side})"),
            FactValue::Other => f.write_str("another row"),
            FactValue::None => f.write_str("none"),
        }
    }
}

impl core::fmt::Display for ListDiffers {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let first = &self.first;
        write!(f, "{} fact(s) differ; the first: ", self.differences)?;
        if let Some(krate) = &first.krate {
            write!(f, "crate `{}` (row {}): ", krate.name, krate.row)?;
        }
        write!(f, "{}: the list {}, the world {}", first.fact, first.list, first.world)
    }
}

/// Why a build-script module lookup's source could not be made ([`Names::script_module_source`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ScriptClosure {
    /// The request's setup kept no lock-closure digests (engine_check.rs, after `discover`).
    NotKept,
    /// The digests were kept twice in one request.
    KeptTwice,
    /// No digest was kept for the module of `subject`.
    Missing { subject: ContentId },
    /// The script's package (`package` `version`) has no entry in `Cargo.lock`, so its closure
    /// cannot be walked (units.rs `script_closure_digests`).
    NoLockEntry { package: &'static str, version: &'static str },
}

impl core::fmt::Display for ScriptClosure {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ScriptClosure::NotKept => f.write_str("no build-script module's lock-closure digest was kept this request (names.rs `keep_script_closures`), so no module lookup is keyed"),
            ScriptClosure::KeptTwice => f.write_str("the build-script modules' lock-closure digests were kept twice in one request (names.rs `keep_script_closures`)"),
            ScriptClosure::Missing { subject } => write!(f, "no lock-closure digest was kept for the build-script module {subject:?} (names.rs `script_module_source`)"),
            ScriptClosure::NoLockEntry { package, version } => {
                write!(f, "the build script of `{package}` {version} has no `Cargo.lock` entry, so the files its build dependencies hold cannot be keyed (units.rs `script_closure_digests`)")
            }
        }
    }
}

/// Which build-script module subject a world is made with, under test: as built (the graph's
/// facts alone), or THE CONTROL, the old key (script_modules.rs subject 4) that held the
/// script's files digest and its build dependencies' (`WithFiles`): a fact of checkout files
/// the graph's key does not cover, in the crate list (rule 21).
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SubjectPlant {
    Built,
    WithFiles,
}

#[cfg(test)]
thread_local! {
    pub(crate) static SUBJECT_PLANT: core::cell::Cell<SubjectPlant> = const { core::cell::Cell::new(SubjectPlant::Built) };
}

/// The differences [`Names::differences_from`] counts, the first said ([`ListDiffers`]).
struct Tally {
    differences: usize,
    first: Option<FirstDiffer>,
}

impl Tally {
    fn new() -> Tally {
        Tally { differences: 0, first: None }
    }

    /// One fact differs: of `krate` (its row and name; `None` for a fact of the whole list).
    fn note(&mut self, krate: Option<(usize, &str)>, fact: ListedFact, list: FactValue, world: FactValue) {
        if self.first.is_none() {
            let krate = krate.map(|(row, name)| CrateAt { row, name: TextHead::of(name) });
            self.first = Some(FirstDiffer { krate, fact, list, world });
        }
        self.differences += 1;
    }

    fn differs(self) -> Option<ListDiffers> {
        self.first.map(|first| ListDiffers { differences: self.differences, first })
    }
}

/// Why [`Names::of_list`] refused a crate list: the only two ways it can, so a caller matches
/// both and no third arm guesses at the rest.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ListRefused {
    /// The list does not open (blaze-world crate_list.rs).
    Open(blaze_world::crate_list::ListError),
    /// A row whose planners' fact this crate cannot read.
    Fact { row: usize, what: &'static str },
}

impl From<ListRefused> for NamesError {
    fn from(refused: ListRefused) -> NamesError {
        match refused {
            ListRefused::Open(why) => NamesError::List(why),
            ListRefused::Fact { row, what } => NamesError::ListFact { row, what },
        }
    }
}

impl core::fmt::Display for NamesError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NamesError::Graph(refused) => write!(f, "the unit graph record at byte {}: {}", refused.at, refused.why),
            NamesError::NoLock => f.write_str("no lock was read this command"),
            NamesError::NoHome => f.write_str("HOME or PWD is not set: the toolchain's shelf is under the home, reached from the start folder"),
            NamesError::Frame => write!(f, "the frame for the names step's files ({NAMES_FRAME} bytes reserved) could not be reserved"),
            NamesError::Shelf(error) => write!(f, "{error}"),
            NamesError::Toolchain(words) => write!(f, "the pinned toolchain: {words}"),
            NamesError::Sources(words) => write!(f, "the fetched sources: {words}"),
            NamesError::SourcesDir(error) => write!(f, "the fetched sources' folder (fetch.rs `sources_dir`): {error}"),
            NamesError::World(words) => write!(f, "the crates' inputs: {words}"),
            NamesError::NoMembers => f.write_str("the workspace's members were not matched to the lock this command: no member's directory is known"),
            NamesError::SharedDirectory { first, second, dir } => {
                write!(f, "the members `{first}` and `{second}` are both in the directory `{dir}`: one directory holds one package")
            }
            NamesError::PathNotMember { package, dependent: Some(dependent) } => write!(
                f,
                "the path package `{package}`, a dependency of `{dependent}`, is no member of the workspace (a path outside the workspace root): its directory is not known to the names step"
            ),
            NamesError::PathNotMember { package, dependent: None } => {
                write!(f, "the path package `{package}` is no member of the workspace (a path outside the workspace root): its directory is not known to the names step")
            }
            NamesError::List(error) => write!(f, "the crate list: {error}"),
            NamesError::ListFact { row, what } => write!(f, "the crate list's row {row}: {what} (names.rs `of_list`)"),
            NamesError::ListDiffers(differs) => {
                write!(f, "the crate list written answers otherwise than its own world (names.rs `differences_from`, the tests' oracle): {differs}")
            }
        }
    }
}

/// What a request's names world was made by need for ([`Names::made_or_make`]): each its own
/// span, so the profile says when the world was made and why (rule 15; end-state.md D157).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NeededBy {
    /// A `CrateScope` task entered (engine_names.rs).
    NamesTask,
    /// A `Script` job made (scripts.rs `job`).
    ScriptJob,
    /// A build script's module lookup made (engine_scripts.rs `prepare_lookup`).
    ModuleLookup,
    /// The proc-macro module plan needs to inspect consumers of built-in reflect patches.
    ReflectElision,
}

impl NeededBy {
    fn span(self) -> &'static str {
        match self {
            NeededBy::NamesTask => "names: make the world (needed by a names task)",
            NeededBy::ScriptJob => "names: make the world (needed by a script job)",
            NeededBy::ModuleLookup => "names: make the world (needed by a build script's module lookup)",
            NeededBy::ReflectElision => "names: make the world (needed by reflect patch planning)",
        }
    }
}

/// Why the world a request's crate list stands for was not made by need (rule 19): what needed
/// it, and why not.
#[derive(Debug)]
pub(crate) struct WorldRefused {
    pub(crate) needed_by: NeededBy,
    pub(crate) why: WorldWhy,
}

#[derive(Debug)]
pub(crate) enum WorldWhy {
    /// These names were made from a world, not read from a list: nothing to make from.
    NoMaker,
    /// The graph's record named by the list's maker was not read back again.
    Back(crate::engine_units::BackRefused),
    /// The world was not made from it.
    Make(NamesError),
    /// The world made holds another crate at `row` than the list (or another count): the list
    /// and the world under one graph key disagree (rule 21), refused, never mixed.
    ListMoved { row: usize, crates: usize, rows: usize },
    /// The world made answers facts otherwise than the list the request planned from
    /// ([`Names::list_differences`]; the count and the first said): under one graph key (rule
    /// 21), refused, never mixed.
    ListDiffers(ListDiffers),
}

impl core::fmt::Display for WorldRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the names world, needed by {:?}, was not made (names.rs `made_or_make`): ", self.needed_by)?;
        match &self.why {
            WorldWhy::NoMaker => f.write_str("these names hold no graph record to make it from"),
            WorldWhy::Back(why) => write!(f, "{why}"),
            WorldWhy::Make(why) => write!(f, "{why}"),
            WorldWhy::ListMoved { row, crates, rows } => {
                write!(f, "the world made holds another crate at row {row} than the crate list ({crates} crates, {rows} rows): the list and the world under one graph key disagree (rule 21)")
            }
            WorldWhy::ListDiffers(differs) => {
                write!(f, "the world made answers otherwise than the crate list the request planned from: the list and the world under one graph key disagree (rule 21): {differs}")
            }
        }
    }
}

/// The reserve of the frame that holds what the names step read for the command: the
/// toolchain's records, the fetched sources' records and the checkout's files.
const NAMES_FRAME: usize = 4 << 30;

/// What the names step reads, through the command's own files (rule 75: the IO is the one
/// `main` was given, so a simulated command reads its simulated files): each file read whole
/// into the names frame and held to the end of the command.
struct Reader {
    cx: Cx,
    /// The checkout, read-only.
    root: Dir<ReadOnly>,
    frame: Frame,
}

/// Keeps the arena behind copied queue descriptors alive without exposing the reader.
pub(crate) struct QueueReader {
    first: std::rc::Rc<Reader>,
    additional: std::vec::Vec<std::rc::Rc<Reader>>,
}

impl Reader {
    /// The file at `path` under the checkout, held to the end of the command; `None` when
    /// there is none (or it could not be read: the reader that asked says what it lacked).
    fn read(&self, path: &str) -> Option<&[u8]> {
        if path.split('/').any(|part| part == ".." || part == ".") {
            return None;
        }
        let at = Path::new(path).ok()?;
        let mut bytes = Bytes::new_in(&self.frame, "the names step's files");
        if crate::sweep::read_active_tree(self.root.name(), path, &mut bytes).ok()?.is_none() {
            self.root.read_all(&self.cx, &at, &mut bytes).ok()?;
        }
        // Held to the end of the command, in the names frame: the bytes and their header both
        // (the header was a box of the global heap until 2026-11-21).
        let held = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(bytes, &self.frame));
        Some(held.as_slice())
    }
}

/// The checkout's files, as the names library asks for them.
struct ReadTree(&'static Reader);

impl Tree for ReadTree {
    fn file(&self, path: &str) -> Option<&[u8]> {
        self.0.read(path)
    }
}

/// The fetched sources' records: `<hex of the key>` in the machine's sources store
/// (`<home>/.blaze/sources`, fetch.rs `SOURCES`), never the checkout, for any key the graph
/// pins: each MAPPED read-only in place, never read whole into a frame (it was until
/// 2026-11-20: every command copied every fetched package's record, about 920 on tempo, into
/// the names frame). A record there is written once and only ever renamed into place
/// (fetch.rs `write_record`), so `Dir::map_read`'s contract holds, as for the unit graph's
/// mapping of the same records (fetch.rs `Lockfile::map_source`).
///
/// THE ONE PROOF A FETCHED SOURCE IS STILL THERE (rule 74): this map. Every package the world
/// places is mapped here once a command; one that is gone (removed by hand, or by a cleanup
/// that ignored the answer's roots) is no mapping, so its package is not placed, the world is
/// not made, and the units stage discovers in full (engine_units.rs `UnitsCause::World`), where
/// the fetch's own stat (`fetch_stands`) finds it gone and fetches it again. No other stat of
/// the sources store is made on a read back.
struct Folder<'m> {
    cx: &'static Cx,
    store: Dir<ReadOnly>,
    /// Where each mapping is held to the end of the command.
    heap: Alloc<'static>,
    opened: &'static Opened,
    /// Fetched source records already mapped during unit-graph discovery, sorted by key,
    /// reused in place without a second `open` + `fstat` + `mmap`.
    pre_mapped: &'m [(ContentId, &'static [u8])],
}

/// What making this world did, for the profile's `plan:` line (engine_units.rs `PlanRows`): each
/// counted where it is done ([`world`]). One `Opened` a world; a world is made at most once a
/// command on the units path, so these are the command's counts there.
#[derive(Default)]
pub(crate) struct Opened {
    /// The graph record decoded ([`world`]: one; floor 0 once the world is read in place).
    pub(crate) graph_decodes: core::cell::Cell<u32>,
    /// The fetched records mapped in place ([`Folder`]), and their bytes.
    pub(crate) records_mapped: core::cell::Cell<u32>,
    pub(crate) mapped_bytes: core::cell::Cell<u64>,
}

impl<'m> Folder<'m> {
    /// The sources store opened read only, with `checkout`'s context and any already-mapped
    /// source records from unit-graph discovery.
    fn of(checkout: &'static Reader, env: &FetchEnv<'_>, opened: &'static Opened, pre_mapped: &'m [(ContentId, &'static [u8])]) -> Result<Folder<'m>, NamesError> {
        let sources = crate::fetch::sources_dir(&checkout.cx, env).map_err(NamesError::SourcesDir)?;
        Ok(Folder { cx: &checkout.cx, store: sources.read_only(), heap: env.heap.alloc(), opened, pre_mapped })
    }
}

impl Records<'static> for Folder<'_> {
    fn record(&mut self, source: &SourceId<'_>) -> Option<&'static [u8]> {
        let key = source.key();
        if let Ok(at) = self.pre_mapped.binary_search_by(|(held, _)| held.cmp(&key)) {
            let &(_, bytes) = self.pre_mapped.get(at)?;
            self.opened.records_mapped.set(self.opened.records_mapped.get().saturating_add(1));
            self.opened.mapped_bytes.set(self.opened.mapped_bytes.get().saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX)));
            return Some(bytes);
        }
        let hex = crate::fetch::key_hex(&key);
        let path = Path::new(core::str::from_utf8(&hex).ok()?).ok()?;
        // None is the package's `NotFetched` (blaze-unit-graph `SourceError`), named by its
        // package and key: no world is made, and the units stage says why (engine_units.rs).
        let mapping = self.store.map_read(self.cx, &path).ok()?;
        // Held to the end of the command: the world and every reader of its packs borrow it.
        let bytes = crate::fetch::hold_mapping(mapping, self.heap);
        self.opened.records_mapped.set(self.opened.records_mapped.get().saturating_add(1));
        self.opened.mapped_bytes.set(self.opened.mapped_bytes.get().saturating_add(bytes.len().widen_to::<u64>()));
        Some(bytes)
    }
}

/// One crate made this command: its payload, out, and the checkout files its resolution read.
pub(crate) struct Resolved {
    /// The record's payload ([`sections::write`]).
    payload: blaze_own::Vec<u8, Global>,
    /// The digest both check drivers publish for this resolution.
    pub(crate) out: ContentId,
    /// Each checkout file read, checkout-relative, sorted and without repeats.
    files: std::vec::Vec<String, Global>,
    /// Each checkout file looked for and not found (a `mod x;` whose file is missing, a
    /// module's other place): read as its `Surface`, absent, so creating it reruns the crate.
    absent: std::vec::Vec<String, Global>,
    /// Each checkout file read as DATA (`include_str!`, `include_bytes!`), with the slot of the
    /// file whose call read it (the home whose outline lists it as a data part), sorted and
    /// without repeats: read as the file's own `FileItems` record, whose out is its bytes' id
    /// (data_include.rs), never as a `Surface`.
    data: std::vec::Vec<(String, String), Global>,
    /// Each unresolved path of the crate's own code with its rule ([`rule_of`]).
    findings: PathFindings,
    /// Each include of the crate's own code read outside its package, inside the workspace
    /// (D111): its record's warning finding ([`include_outside::findings`]).
    left_package: std::vec::Vec<Unresolved>,
    /// The crate's failure, filed as the record's [`crate::work::TASK_FAILED`] error: its
    /// names could not be resolved or a section written (the out is then
    /// [`crate::work::failed_out`]), or its tests section is empty though it is a test unit.
    failed: Option<std::string::String>,
    /// Each failed macro call of the crate's own code, as its record's error finding
    /// ([`failed_call::findings`]).
    failed_calls: std::vec::Vec<Unresolved>,
    /// Each `mod` of the crate's own code whose file the walk did not find, as its record's
    /// error finding at the `mod` item ([`module_missing::findings`], E0583).
    module_missing: std::vec::Vec<module_missing::ModuleMissing, blaze_own::SharedAlloc<'static>>,
    /// What the tests record says about single functions of the crate's own code, each with
    /// its rule ([`test_marks::findings`]).
    test_marks: std::vec::Vec<(u16, Unresolved)>,
    /// The crate's expansion records, which its payload's directory names: put after its
    /// record ([`crate::work::Record::extras`]).
    expansions: crate::work::Extras,
    /// For workspace member crates whose solve succeeded, sorted deduplicated foreign crate
    /// prefixes (`[u8; 8]`) semantically resolved during `CrateScope` (persisted as `BSD1`).
    used_dep_prefixes: Option<std::vec::Vec<[u8; 8]>>,
}

impl Resolved {
    /// The engine worker takes its store key and wire length from these exact bytes.
    pub(crate) fn payload(&self) -> &[u8] {
        &self.payload
    }

    /// Checkout inputs for the engine worker's surface, absent-surface and data reads.
    pub(crate) fn checkout_reads(&self) -> (&[String], &[String], &[(String, String)]) {
        (&self.files, &self.absent, &self.data)
    }

    /// The crate's expansion records named by Section 5 (`expansions` directory).
    pub(crate) fn expansions(&self) -> &crate::work::Extras {
        &self.expansions
    }

    /// Semantically referenced foreign crate prefixes from `CrateScope` (`Some` for workspace members).
    pub(crate) fn used_dep_prefixes(&self) -> Option<&[[u8; 8]]> {
        self.used_dep_prefixes.as_deref()
    }
}

/// Constructs a clean [`Resolved`] for a host toolchain crate reused from
/// `crate::native_sysroot` (zero checkout reads, zero workspace-member findings).
pub(crate) fn resolved_from_host_sysroot(
    payload: blaze_own::Box<[u8], Global>,
    out: ContentId,
    expansions: crate::work::Extras,
    kept: blaze_own::SharedAlloc<'static>,
) -> Resolved {
    Resolved {
        payload: blaze_own::Box::into_vec(payload),
        out,
        files: std::vec::Vec::new(),
        absent: std::vec::Vec::new(),
        data: std::vec::Vec::new(),
        findings: PathFindings::new_in(kept),
        left_package: std::vec::Vec::new(),
        failed: None,
        failed_calls: std::vec::Vec::new(),
        module_missing: std::vec::Vec::new_in(kept),
        test_marks: std::vec::Vec::new(),
        expansions,
        used_dep_prefixes: None,
    }
}

/// A resolved crate's payload ([`sections::write`]) with its unresolved paths as findings.
struct ScopeRecord {
    payload: blaze_own::Vec<u8, Global>,
    findings: PathFindings,
    unresolved: u32,
    /// Why the tests section is empty though the unit is a test unit.
    tests_refused: Option<std::string::String>,
    /// What the tests record says about single functions ([`test_marks::findings`]).
    test_marks: std::vec::Vec<(u16, Unresolved)>,
    /// Each distinct expansion record the payload's directory names, copied out of the task's
    /// frame into `Global` with the payload.
    expansions: crate::work::Extras,
    /// Position-independent digest of `(call, record_key)` over the expansions directory, folded
    /// into `CrateScope`'s `out` (`OUT_DOMAIN` 4) so expansion body edits move `WHOLE` (rule 21).
    expansions_out: ContentId,
    /// Digest of Section 2 (`names_record`), folded into `CrateScope`'s `out` (`OUT_DOMAIN` 4).
    names_out: ContentId,
    /// Digest of Section 3 (`items_record`), folded into `CrateScope`'s `out` (`OUT_DOMAIN` 4).
    items_out: ContentId,
}

type KeptBytes = blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>;

fn append_section<A: core::alloc::Allocator>(
    payload: &mut blaze_own::Vec<u8, A>,
    places: &mut [(usize, usize); sections::SECTIONS],
    idx: usize,
    bytes: &[u8],
) {
    let at = sections::next_section(payload);
    payload.resize(at, 0);
    payload.extend_from_slice(bytes);
    if let Some(slot) = places.get_mut(idx) {
        *slot = (at, bytes.len());
    }
}

fn section_slice<'p>(payload: &'p [u8], places: &[(usize, usize); sections::SECTIONS], idx: usize) -> Option<&'p [u8]> {
    let &(at, len) = places.get(idx)?;
    payload.get(at..at.checked_add(len)?)
}

/// Outlier threshold above which a parallel section or zstd-chunk scratch frame trims excess
/// committed pages back to [`SECTION_SCRATCH_KEEP`] before dropping; normal crates stay below
/// this and return their hot 2 MiB chunk(s) warm to the chunk cache on drop with zero `madvise`
/// syscalls.
const SECTION_SCRATCH_TRIM_AT: usize = 16 << 20;
const SECTION_SCRATCH_KEEP: usize = 4 << 20;

enum KeptSection {
    Raw(KeptBytes),
    Surface(VerifiedOwned<KeptBytes>),
}

impl KeptSection {
    fn new(section: Section, bytes: KeptBytes, has_surface: bool) -> Self {
        if has_surface {
            Self::Surface(VerifiedOwned::compute(section, bytes))
        } else {
            Self::Raw(bytes)
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::Raw(bytes) => bytes.as_slice(),
            Self::Surface(proof) => proof.as_bytes(),
        }
    }

    fn append(self, dst: &mut VerifiedAppend<'_, Global>) -> Result<((usize, usize), Option<VerifiedSlot>), blaze_scope::names_cells::CellsError> {
        match self {
            Self::Raw(bytes) => Ok((dst.push_aligned(sections::ALIGN, &bytes)?, None)),
            Self::Surface(proof) => {
                let (start, len, slot) = dst.push_verified(sections::ALIGN, proof)?;
                Ok(((start, len), Some(slot)))
            }
        }
    }
}

fn encode_expansions_section<'a>(
    has_surface: bool,
    cx: &Cx,
    workers: core::num::NonZeroU32,
    names: &blaze_scope::resolve::CrateNames<'a>,
    crate_name: &str,
    metered: &metered::Metered<'_>,
    kept: blaze_own::SharedAlloc<'static>,
) -> Result<(KeptSection, crate::work::Extras, ContentId), Unwritten> {
    metered.with_scratch(|scratch| {
        with alloc = scratch.alloc() {
            let (dir_kept, extras, digest) = encode_expansions_in(cx, workers, names, crate_name, kept)?;
            Ok((KeptSection::new(Section::Expansions, dir_kept, has_surface), extras, digest))
        }
    })
}

fn encode_expansions_in(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    names: &blaze_scope::resolve::CrateNames<'_>,
    crate_name: &str,
    kept: blaze_own::SharedAlloc<'static>,
) -> Result<(KeptBytes, crate::work::Extras, ContentId), Unwritten> using alloc: Alloc<'_> {
    let unwritten = |why: &str| Unwritten { crate_name: crate_name.into(), section: "expansions", why: why.into() };
    let g = Global;
    let prepared = blaze_scope::expansion_records::prepare(names, alloc)
        .map_err(|error| unwritten(blaze_own::text::format(alloc, core::format_args!("{error}")).as_str()))?;
    let unique = prepared.unique();
    let n_rec = unique.len();
    let compress_chunk = |chunk: &[(&str, &[u8])]| -> Result<blaze_own::Vec<(ContentId, blaze_own::Vec<u8, _>), _>, Unwritten> {
        let max_raw: usize = chunk.iter().map(|(text, col)| text.len().saturating_add(col.len())).max().unwrap_or(0);
        // ZstdEncoder state (~512 KiB) + 3 growing scratch buffers: tight 4 MiB floor instead
        // of 32 MiB per worker, scaling automatically for unusually large expansions.
        let reserve = (4usize << 20).max(max_raw.saturating_mul(8).saturating_add(2 << 20));
        let mut local = Frame::with_reserve(reserve, blaze_mem::Tag::Nameres)
            .map_err(|error| unwritten(blaze_own::text::format(g, core::format_args!("scratch frame: {error:?}")).as_str()))?;
        let result = {
            let erased = blaze_own::Erased::new(&local);
            let local_alloc = erased.bump().alloc();
            blaze_scope::expansion_records::compress_chunk(chunk, local_alloc, g)
                .map_err(|error| unwritten(blaze_own::text::format(local_alloc, core::format_args!("{error}")).as_str()))
        };
        local.reset();
        if local.committed() > SECTION_SCRATCH_TRIM_AT {
            local.trim(SECTION_SCRATCH_KEEP);
        }
        result
    };
    let mut flat = blaze_own::Vec::with_capacity_in(n_rec, g);
    let par_workers = usize::try_from(workers.get().min(cx.workers())).unwrap_or(1);
    if par_workers > 1 && n_rec >= 128 {
        let chunk_size = (1 + (n_rec - 1) / par_workers).max(32);
        let scope = cx.scope();
        scope.narrow_workers(workers, bstd::task::Class::Foreground);
        let mut first_err: Option<Unwritten> = None;
        {
            let chunks = unique.chunks(chunk_size);
            let mut jobs = blaze_own::cap::Vec::with_capacity(chunks.len());
            // drop_with_fn drains in reverse, so spawn in reverse to merge in input order.
            for chunk in chunks.rev() {
                let job = scope.may_overlap("names: compress expansion chunk", 256 << 10, move |_| {
                    Ok::<_, core::convert::Infallible>(compress_chunk(chunk))
                });
                jobs.push(job);
            }
            jobs.drop_with_fn(alloc, |job| {
                match job.join(cx) {
                    Ok(Ok(part)) => flat.extend(part),
                    Ok(Err(err)) => { first_err.get_or_insert(err); }
                    Err(why) => { first_err.get_or_insert(unwritten(blaze_own::text::format(alloc, core::format_args!("{why}")).as_str())); }
                }
            });
        }
        if let Err(why) = scope.join(cx) {
            first_err.get_or_insert(unwritten(blaze_own::text::format(alloc, core::format_args!("{why}")).as_str()));
        }
        if let Some(err) = first_err {
            return Err(err);
        }
    } else {
        flat = compress_chunk(unique)?;
    }
    let mut stored_keys = crate::guarded::Scratch::with_capacity(n_rec);
    stored_keys.extend_from_iter(flat.iter().map(|(key, _)| *key));
    let (dir_bytes, order) = prepared
        .finish_directory(&stored_keys, alloc)
        .map_err(|error| unwritten(blaze_own::text::format(alloc, core::format_args!("{error}")).as_str()))?;
    let mut records = blaze_own::Vec::with_capacity_in(n_rec, g);
    for &u in order.iter() {
        if let Some(slot) = flat.get_mut(u) {
            let (key, bytes) = core::mem::replace(slot, (ContentId::default(), blaze_own::Vec::new_in(g)));
            records.push((key, bytes));
        }
    }
    drop(flat);
    let dir = blaze_scope::expansion_records::Directory::open(&dir_bytes[..])
        .map_err(|error| unwritten(blaze_own::text::format(alloc, core::format_args!("{error}")).as_str()))?;
    let calls = u32::try_from(dir.len())
        .map_err(|_| unwritten("more than a u32 of macro calls"))?;
    let mut expansions_hash = blaze_ids::Hasher::new(EXPANSIONS_OUT_DOMAIN);
    expansions_hash.update(&u64::from(calls).to_le_bytes());
    for i in 0..dir.len() {
        let entry = dir
            .entry_at(i)
            .map_err(|error| unwritten(blaze_own::text::format(alloc, core::format_args!("{error}")).as_str()))?;
        expansions_hash.id(&entry.call.0).id(&entry.record);
    }
    let expansions_out = expansions_hash.finish();
    let dir_kept = KeptBytes::from_slice_in(&dir_bytes[..], kept);
    let extras = crate::work::Extras { records, calls, released: None };
    Ok((dir_kept, extras, expansions_out))
}

struct TestsSection {
    bytes: KeptBytes,
    refused: Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>,
    marks: std::vec::Vec<(u16, Unresolved)>,
}

fn encode_tests_section<'a>(
    names: &blaze_scope::resolve::CrateNames<'a>,
    member: bool,
    crate_name: &str,
    scratch: Alloc<'_>,
    kept: blaze_own::SharedAlloc<'static>,
) -> TestsSection {
    let mut tests_refused = None;
    let tests_record = match blaze_scope::tests_record::encode(names, scratch) {
        Ok(section) => Some(section),
        Err(blaze_scope::tests_record::TestsRecordError::NotATestUnit { .. }) => None,
        Err(error) => {
            let why = blaze_own::text::format(kept, core::format_args!("{error}"));
            let msg = blaze_own::text::format(
                kept,
                core::format_args!(
                    "{}",
                    Unwritten { crate_name: crate_name.into(), section: "tests", why: why.as_str().into() }
                ),
            );
            tests_refused = Some(msg);
            None
        }
    };
    let test_marks = match (member, &tests_record) {
        (true, Some(section)) => test_marks::findings(names, section),
        (false, _) | (true, None) => std::vec::Vec::new(),
    };
    let bytes = tests_record.as_ref().map_or(&[][..], |section| &section.bytes[..]);
    TestsSection { bytes: KeptBytes::from_slice_in(bytes, kept), refused: tests_refused, marks: test_marks }
}

/// A section of a resolved crate's record that could not be written: the crate's failure.
#[derive(Debug)]
struct Unwritten {
    crate_name: std::string::String,
    section: &'static str,
    why: std::string::String,
}

impl core::fmt::Display for Unwritten {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "crate `{}`: its {} record could not be written: {}", self.crate_name, self.section, self.why)
    }
}

/// The record of the crate `crate_name` resolved as `done`; `alloc` is the allocator `done` was
/// made in (its task's frame), which the link table is written into before its copy into the
/// payload. `kept` holds findings that leave the worker with the crate's record.
/// `waits`: what in the crate waits on a failed dependency (names/scope.rs `resolve_metered`,
/// blaze-scope waits_on.rs); such a path is counted, not found (plan row A8).
fn scope_record<'a>(cx: &Cx, workers: core::num::NonZeroU32, done: &blaze_scope::crate_scope::CrateScope<'a>, crate_name: &str, member: bool, has_surface: bool, waits: &blaze_scope::waits_on::WaitsOn<'_, 'a>, metered: &metered::Metered<'_>, kept: blaze_own::SharedAlloc<'static>) -> Result<ScopeRecord, Unwritten> {
    scope_record_mode(cx, workers, done, crate_name, member, has_surface, waits, metered, kept, false)
}

#[expect(clippy::too_many_arguments, reason = "section encoder inputs, each named")]
fn scope_record_mode<'a>(cx: &Cx, workers: core::num::NonZeroU32, done: &blaze_scope::crate_scope::CrateScope<'a>, crate_name: &str, member: bool, has_surface: bool, waits: &blaze_scope::waits_on::WaitsOn<'_, 'a>, metered: &metered::Metered<'_>, kept: blaze_own::SharedAlloc<'static>, force_par: bool) -> Result<ScopeRecord, Unwritten> {
    // Match the serial path's `CALL_SCRATCH` ceiling (4 GiB): `Frame::with_reserve` only sets a
    // logical byte limit (zero VA/RSS committed until used; outlier frames past
    // `SECTION_SCRATCH_TRIM_AT` trim excess back to `SECTION_SCRATCH_KEEP` while normal crates
    // return warm chunks to the chunk cache on drop), so giant generated crates such as
    // `aws_sdk_ec2` never hit an artificial 256 MiB cap in parallel section workers.
    scope_record_with_scratch(cx, workers, done, crate_name, member, has_surface, waits, metered, kept, force_par, scope::CALL_SCRATCH)
}

/// Resolve a contiguous list of modules or outline entries. Each item id starts
/// a subtree. A chunk owns all descendants up to the next chunk's first id.
#[derive(Clone, Copy)]
pub(crate) struct NamesPool<'a>(pub(crate) Option<(&'a Cx, core::num::NonZeroU32)>);

impl<'a> NamesPool<'a> {
    pub(crate) fn new(cx: &'a Cx, workers: core::num::NonZeroU32) -> Self {
        let width = workers.get().min(cx.workers());
        Self(core::num::NonZeroU32::new(width).map(|count| (cx, count)))
    }

    pub(crate) fn map<T: Send>(
        self,
        len: usize,
        items: impl FnOnce() -> std::vec::Vec<ChunkItem>,
        resolve: impl Fn(core::ops::Range<usize>) -> T + Sync,
        mut merge: impl FnMut(T),
    ) -> Result<(), bstd::task::TaskError> {
        let Some((cx, workers)) = self.0.filter(|(_, workers)| len >= 128 && workers.get() > 1) else {
            merge(resolve(0..len));
            return Ok(());
        };
        let items = items();
        if items.len() < 2 {
            merge(resolve(0..len));
            return Ok(());
        }
        let lanes = workers.get().saturating_mul(4);
        let invalid = |why: &'static str| bstd::task::TaskError {
            scope: cx.name(),
            task: "names: resolve module items",
            why: bstd::task::TaskWhy::Failed(String::from(why)),
        };
        let weight = items.iter().try_fold(0u64, |sum, item| {
            item.byte_start.checked_add(item.byte_len).ok_or_else(|| invalid("names chunk span overflow"))?;
            sum.checked_add(item.weight).ok_or_else(|| invalid("combined item weight overflow"))
        })?;
        let width = u64::from(lanes);
        let target = weight / width + u64::from(weight % width != 0);
        let rows = u32::try_from(items.len()).map_err(|_| invalid("too many names rows"))?;
        let limit = (1 + (rows - 1) / lanes).max(8);
        let chunks = split_top_level_chunks(&items, target, limit, Global);
        let mut slots = std::vec::Vec::with_capacity(chunks.len());
        for chunk in chunks {
            let first = bstd::int::idx(chunk.first_item_idx);
            let start = items.get(first).ok_or_else(|| invalid("invalid names chunk start"))?.item_id.widen_to::<usize>();
            let next = first.checked_add(bstd::int::idx(chunk.item_count)).filter(|&n| n <= items.len())
                .ok_or_else(|| invalid("invalid names chunk length"))?;
            let end = items.get(next).map_or(len, |item| bstd::int::idx(item.item_id));
            slots.push((start..end, None));
        }
        drop(items);
        crate::par_split::for_each_mut::<_, bstd::task::TaskError, _>(
            cx, workers, &mut slots, 1, "names: resolve module items", 64 << 10,
            |_, _, part| {
                for (range, result) in part {
                    *result = Some(resolve(range.clone()));
                }
                Ok(())
            },
        )?;
        for (_, result) in slots {
            merge(result.ok_or_else(|| invalid("missing names chunk after join"))?);
        }
        Ok(())
    }
}

struct ItemsWorkers<'a> {
    cx: &'a Cx,
    workers: core::num::NonZeroU32,
}

// ItemsPar requires every slot to be prepared before it returns. A stopped pool must
// unwind through the encoder so it cannot consume a partially prepared table.
struct ItemsStopped(bstd::task::TaskError);

impl blaze_scope::items_record::ItemsPar for ItemsWorkers<'_> {
    fn for_each<T: Send>(&self, tasks: &mut [T], run: impl Fn(&mut T) + Sync) {
        let grain = crate::par_split::balanced_grain(tasks.len(), self.workers, 1);
        let result = crate::par_split::for_each_mut::<_, bstd::task::TaskError, _>(
            self.cx,
            self.workers,
            tasks,
            grain,
            "names: prepare item rows",
            64 << 10,
            |_, _, rows| {
                rows.iter_mut().for_each(&run);
                Ok(())
            },
        );
        if let Err(why) = result {
            std::panic::resume_unwind(std::boxed::Box::new(ItemsStopped(why)));
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "section encoder inputs, each named")]
fn scope_record_with_scratch<'a>(cx: &Cx, workers: core::num::NonZeroU32, done: &blaze_scope::crate_scope::CrateScope<'a>, crate_name: &str, member: bool, has_surface: bool, waits: &blaze_scope::waits_on::WaitsOn<'_, 'a>, metered: &metered::Metered<'_>, kept: blaze_own::SharedAlloc<'static>, force_par: bool, worker_scratch: usize) -> Result<ScopeRecord, Unwritten> {
    const PLACES: usize = 16;
    let unwritten = |section: &'static str, why: std::string::String| Unwritten { crate_name: crate_name.into(), section, why };
    let par_workers = usize::try_from(workers.get().min(cx.workers())).unwrap_or(1);
    let mut findings = PathFindings::new_in(kept);
    let mut places = [(0usize, 0usize); sections::SECTIONS];

    let (mut payload, unresolved, tests_refused, test_marks, extras, expansions_out, names_out, items_out, pending) = if force_par || par_workers > 1 {
        let names_ref = done.names.frozen();
        let scope = cx.scope();
        scope.narrow_workers(workers, bstd::task::Class::Foreground);

        // Only the names and items encoders may access the frozen view on workers.
        // Test findings and native links need the full crate and stay on its owner.
        let sec2_job = scope.may_overlap("names: encode section 2 (names)", 64 << 10, move |_| {
            let mut local = Frame::with_reserve(worker_scratch, blaze_mem::Tag::Nameres)
                .map_err(|error| Unwritten { crate_name: crate_name.into(), section: "names", why: blaze_own::text::format(kept, core::format_args!("scratch frame: {error:?}")).as_str().into() })?;
            let result = {
                let erased = blaze_own::Erased::new(&local);
                let bytes = names_ref.encode_names(erased.arena())
                    .map_err(|error| Unwritten { crate_name: crate_name.into(), section: "names", why: blaze_own::text::format(kept, core::format_args!("{error:?}")).as_str().into() })?;
                let digest = ContentId::of(NAMES_OUT_DOMAIN, &bytes);
                Ok::<_, Unwritten>((KeptSection::new(Section::Names, KeptBytes::from_slice_in(&bytes, kept), has_surface), digest))
            };
            local.reset();
            if local.committed() > SECTION_SCRATCH_TRIM_AT {
                local.trim(SECTION_SCRATCH_KEEP);
            }
            result
        });
        let sec3_job = scope.may_overlap("names: encode section 3 (items)", 64 << 10, move |cx| {
            let mut local = Frame::with_reserve(worker_scratch, blaze_mem::Tag::Nameres)
                .map_err(|error| Unwritten { crate_name: crate_name.into(), section: "items", why: blaze_own::text::format(kept, core::format_args!("scratch frame: {error:?}")).as_str().into() })?;
            let result = {
                let erased = blaze_own::Erased::new(&local);
                let par = ItemsWorkers { cx, workers };
                let encoded = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
                    names_ref.encode_items(has_surface, &par, erased.bump().alloc())
                }));
                let encoded = match encoded {
                    Ok(encoded) => encoded,
                    Err(panic) => match panic.downcast::<ItemsStopped>() {
                        Ok(stopped) => return Err(Unwritten { crate_name: crate_name.into(), section: "items", why: stopped.0.to_string() }),
                        Err(panic) => std::panic::resume_unwind(panic),
                    },
                };
                let bytes = encoded
                    .map_err(|error| Unwritten { crate_name: crate_name.into(), section: "items", why: blaze_own::text::format(kept, core::format_args!("{error:?}")).as_str().into() })?;
                let digest = ContentId::of(ITEMS_OUT_DOMAIN, &bytes);
                Ok::<_, Unwritten>((KeptSection::new(Section::Items, KeptBytes::from_slice_in(&bytes, kept), has_surface), digest))
            };
            local.reset();
            if local.committed() > SECTION_SCRATCH_TRIM_AT {
                local.trim(SECTION_SCRATCH_KEEP);
            }
            result
        });
        let sec4_res = crate::work::unwinding_msg(|| {
            let mut local = Frame::with_reserve(worker_scratch, blaze_mem::Tag::Nameres)
                .map_err(|error| Unwritten { crate_name: crate_name.into(), section: "tests", why: blaze_own::text::format(kept, core::format_args!("scratch frame: {error:?}")).as_str().into() })?;
            let result = {
                let erased = blaze_own::Erased::new(&local);
                Ok::<_, Unwritten>(encode_tests_section(done.names, member, crate_name, erased.bump().alloc(), kept))
            };
            local.reset();
            if local.committed() > SECTION_SCRATCH_TRIM_AT {
                local.trim(SECTION_SCRATCH_KEEP);
            }
            result
        }, kept);
        let sec6_res = crate::work::unwinding_msg(|| {
            let mut local = Frame::with_reserve(worker_scratch, blaze_mem::Tag::Nameres)
                .map_err(|error| Unwritten { crate_name: crate_name.into(), section: "link table", why: blaze_own::text::format(kept, core::format_args!("scratch frame: {error:?}")).as_str().into() })?;
            let result = {
                let erased = blaze_own::Erased::new(&local);
                let bump = erased.bump();
                let links = blaze_ladder::native_links::scope_table(done.names, bump)
                    .map_err(|error| Unwritten { crate_name: crate_name.into(), section: "link table", why: blaze_own::text::format(kept, core::format_args!("{error:?}")).as_str().into() })?;
                Ok::<_, Unwritten>(KeptBytes::from_slice_in(&links, kept))
            };
            local.reset();
            if local.committed() > SECTION_SCRATCH_TRIM_AT {
                local.trim(SECTION_SCRATCH_KEEP);
            }
            result
        }, kept);

        let unresolved_count = u32::try_from(done.names.notes.len())
            .unwrap_or(u32::MAX)
            .saturating_add(unresolved(done.names, member, waits, &mut findings));
        let sec5_res = encode_expansions_section(has_surface, cx, workers, done.names, crate_name, metered, kept);

        let sec2_res = sec2_job.join(cx);
        let sec3_res = sec3_job.join(cx);
        let scope_res = scope.join(cx);

        let (sec2, names_out) = sec2_res.map_err(|why| unwritten("names", blaze_own::text::format(kept, core::format_args!("{why}")).as_str().into()))?;
        let (sec3, items_out) = sec3_res.map_err(|why| unwritten("items", blaze_own::text::format(kept, core::format_args!("{why}")).as_str().into()))?;
        let TestsSection { bytes: sec4, refused: tests_refused, marks: test_marks } =
            sec4_res.map_err(|why| unwritten("tests", std::format!("panicked: {}", why.as_str())))??;
        let (sec5, extras, expansions_out) = sec5_res?;
        let sec6 = sec6_res.map_err(|why| unwritten("link table", std::format!("panicked: {}", why.as_str())))??;
        if let Err(why) = scope_res {
            return Err(unwritten("scope_record", blaze_own::text::format(kept, core::format_args!("{why}")).as_str().into()));
        }

        // Reserve through the aligned start of cells, initializing only the header.
        let lens = [done.record.len(), 0, sec2.bytes().len(), sec3.bytes().len(), sec4.len(), sec5.bytes().len(), sec6.len(), 0];
        places = blaze_cli_records::sections::layout(lens)
            .ok_or_else(|| unwritten("payload", "section lengths overflow".into()))?;
        let [_, _, _, _, _, _, _, (sec7_start, _)] = places;
        let mut total_len = sec7_start;
        if has_surface {
            let sec7_est = (sec2.bytes().len().saturating_add(sec3.bytes().len()) / 4).saturating_add(4096);
            total_len = total_len.checked_add(sec7_est).filter(|&end| end <= (usize::MAX >> 1))
                .ok_or_else(|| unwritten("payload", "cell table reservation overflow".into()))?;
        }
        let mut payload = blaze_own::Vec::with_capacity_in(total_len, Global);
        payload.resize(sections::HEAD, 0);
        let pending = Some((sec2, sec3, sec4, sec5, sec6));
        (payload, unresolved_count, tests_refused, test_marks, extras, expansions_out, names_out, items_out, pending)
    } else {
        let unresolved_count = u32::try_from(done.names.notes.len())
            .unwrap_or(u32::MAX)
            .saturating_add(unresolved(done.names, member, waits, &mut findings));
        // Serial streaming path: stream each section directly into `payload` from rolled-back
        // scratch scopes (rule 11), trimming scratch once after all sections finish.
        let initial_cap = done.record.len().checked_mul(4).and_then(|n| sections::HEAD.checked_add(n))
            .filter(|&end| end <= (usize::MAX >> 1))
            .ok_or_else(|| unwritten("payload", "initial section reservation overflow".into()))?;
        let mut payload = blaze_own::Vec::with_capacity_in(initial_cap, Global);
        payload.resize(sections::HEAD, 0);
        // Section 0: Exports. Section 1: Inner (omitted on disk).
        append_section(&mut payload, &mut places, 0, &done.record);
        append_section(&mut payload, &mut places, 1, &[]);
        // Section 2: Names.
        let names_out = metered.with_scratch(|scratch| {
            let bytes = blaze_scope::names_record::encode(blaze_own::Arena::of(scratch), done.names)
                .map_err(|error| unwritten("names", std::format!("{error:?}")))?;
            let digest = ContentId::of(NAMES_OUT_DOMAIN, &bytes);
            append_section(&mut payload, &mut places, 2, &bytes);
            Ok::<_, Unwritten>(digest)
        })?;
        // Section 3: Items.
        let items_out = metered.with_scratch(|scratch| {
            let bytes = blaze_scope::items_record::encode_for(done.names, has_surface, scratch.alloc())
                .map_err(|error| unwritten("items", std::format!("{error:?}")))?;
            let digest = ContentId::of(ITEMS_OUT_DOMAIN, &bytes);
            append_section(&mut payload, &mut places, 3, &bytes);
            Ok::<_, Unwritten>(digest)
        })?;
        // Section 4: Tests.
        let (tests_refused, test_marks) = metered.with_scratch(|scratch| {
            let TestsSection { bytes, refused, marks } = encode_tests_section(done.names, member, crate_name, scratch.alloc(), kept);
            append_section(&mut payload, &mut places, 4, bytes.as_slice());
            (refused, marks)
        });
        // Section 5: Expansions. As with names and items, hash the final payload
        // slice below, so the serial encoder needs no owned proof.
        let (dir_bytes, extras, expansions_out) = encode_expansions_section(false, cx, workers, done.names, crate_name, metered, kept)?;
        append_section(&mut payload, &mut places, 5, dir_bytes.bytes());
        drop(dir_bytes);
        // Section 6: Link table.
        metered.with_scratch(|scratch| {
            let links = blaze_ladder::native_links::scope_table(done.names, scratch)
                .map_err(|error| unwritten("link table", std::format!("{error:?}")))?;
            append_section(&mut payload, &mut places, 6, &links);
            Ok(())
        })?;
        (payload, unresolved_count, tests_refused, test_marks, extras, expansions_out, names_out, items_out, None)
    };
    metered.with_scratch(|scratch| {
        let bytes = {
            let cell_error = |error| unwritten("cell table", blaze_own::text::format(scratch.alloc(), core::format_args!("{error:?}")).as_str().into());
            let invalid = || unwritten("payload", "invalid section layout".into());
            let proofs = if let Some((sec2, sec3, sec4, sec5, sec6)) = pending {
                let mut dst = VerifiedAppend::new(&mut payload);
                let p0 = dst.push_aligned(sections::ALIGN, &done.record).map_err(cell_error)?;
                let p1 = dst.push_aligned(sections::ALIGN, &[]).map_err(cell_error)?;
                let (p2, names) = sec2.append(&mut dst).map_err(cell_error)?;
                let (p3, items) = sec3.append(&mut dst).map_err(cell_error)?;
                let p4 = dst.push_aligned(sections::ALIGN, &sec4).map_err(cell_error)?;
                drop(sec4);
                let (p5, expansions) = sec5.append(&mut dst).map_err(cell_error)?;
                let p6 = dst.push_aligned(sections::ALIGN, &sec6).map_err(cell_error)?;
                drop(sec6);
                let p7 = dst.push_aligned(sections::ALIGN, &[]).map_err(cell_error)?;
                if places != [p0, p1, p2, p3, p4, p5, p6, p7] {
                    return Err(invalid());
                }
                let verified = dst.finish();
                (names.and_then(|s| verified.get(s)), items.and_then(|s| verified.get(s)), expansions.and_then(|s| verified.get(s)))
            } else if has_surface {
                (
                    Some(VerifiedWhole::compute(Section::Names, section_slice(&payload, &places, 2).ok_or_else(invalid)?)),
                    Some(VerifiedWhole::compute(Section::Items, section_slice(&payload, &places, 3).ok_or_else(invalid)?)),
                    Some(VerifiedWhole::compute(Section::Expansions, section_slice(&payload, &places, 5).ok_or_else(invalid)?)),
                )
            } else {
                (None, None, None)
            };
            if has_surface {
                let (Some(names), Some(items), Some(expansions)) = proofs else {
                    return Err(unwritten("cell table", "missing verified sections".into()));
                };
                Some(blaze_scope::names_cells::crate_table_with_wholes(done.names, names, items, Some(expansions), scratch)
                    .map_err(cell_error)?)
            } else {
                None
            }
        };
        if let Some(bytes) = bytes {
            let at = sections::next_section(&payload);
            let final_len = at.checked_add(bytes.len()).filter(|&end| end <= (usize::MAX >> 1))
                .ok_or_else(|| unwritten("payload", "cell table length overflow".into()))?;
            if final_len > payload.capacity() {
                payload.reserve_exact(final_len - payload.len());
            }
            append_section(&mut payload, &mut places, 7, &bytes);
        } else {
            append_section(&mut payload, &mut places, 7, &[]);
        }
        Ok::<(), Unwritten>(())
    })?;
    metered.trim_scratch();
    if let Some(head) = payload.get_mut(..sections::HEAD) {
        if let Some(dst) = head.get_mut(0..4) {
            dst.copy_from_slice(&sections::MAGIC);
        }
        if let Some(dst) = head.get_mut(4..8) {
            dst.copy_from_slice(&sections::FORM.to_le_bytes());
        }
        if let Some(dst) = head.get_mut(8..12) {
            dst.copy_from_slice(&unresolved.to_le_bytes());
        }
        if let Some(dst) = head.get_mut(12..PLACES) {
            dst.fill(0);
        }
        for (i, &(at, len)) in places.iter().enumerate() {
            let off = PLACES + i * 16;
            if let Some(dst) = head.get_mut(off..off + 8) {
                dst.copy_from_slice(&u64::try_from(at).unwrap_or(u64::MAX).to_le_bytes());
            }
            if let Some(dst) = head.get_mut(off + 8..off + 16) {
                dst.copy_from_slice(&u64::try_from(len).unwrap_or(u64::MAX).to_le_bytes());
            }
        }
    }
    #[cfg(test)]
    sections::watch_tests(crate_name, &payload, section_slice(&payload, &places, 4)
        .ok_or_else(|| unwritten("payload", "invalid tests section".into()))?);
    Ok(ScopeRecord { payload, findings, unresolved, tests_refused: tests_refused.map(|s| s.as_str().into()), test_marks, expansions: extras, expansions_out, names_out, items_out })
}

/// No binding was found for this segment of a `use` or macro path.
pub(crate) const UNRESOLVED: u16 = 14;
pub(crate) const UNRESOLVED_PRIVATE: u16 = 28;
pub(crate) const UNRESOLVED_AMBIGUOUS: u16 = 29;
pub(crate) const UNRESOLVED_NOT_A_MODULE: u16 = 30;
pub(crate) const UNRESOLVED_SUPER_ABOVE_ROOT: u16 = 31;
pub(crate) const UNRESOLVED_DOLLAR_CRATE: u16 = 32;
pub(crate) const UNRESOLVED_WRONG_MACRO_KIND: u16 = 33;
pub(crate) const UNRESOLVED_DERIVE_AFTER_ATTRIBUTE: u16 = 34;

fn rule_of(why: blaze_surface::Unresolved) -> u16 {
    use blaze_surface::Unresolved as Reason;
    match why {
        Reason::NotFound => UNRESOLVED,
        Reason::Private => UNRESOLVED_PRIVATE,
        Reason::Ambiguous(_) => UNRESOLVED_AMBIGUOUS,
        Reason::NotAModule => UNRESOLVED_NOT_A_MODULE,
        Reason::NoParent => UNRESOLVED_SUPER_ABOVE_ROOT,
        Reason::NoCrate => UNRESOLVED_DOLLAR_CRATE,
        Reason::WrongMacroKind => UNRESOLVED_WRONG_MACRO_KIND,
        Reason::DeriveAfterAttrMacro => UNRESOLVED_DERIVE_AFTER_ATTRIBUTE,
    }
}

/// Whether a finding of `rule` (blaze-cli's area) is placed by [`place_pieces`]: its message
/// starts with the file, the item chain and the edition. The one list of them.
pub(crate) fn placed(rule: u16) -> bool {
    matches!(rule,
        UNRESOLVED | UNRESOLVED_PRIVATE | UNRESOLVED_AMBIGUOUS | UNRESOLVED_NOT_A_MODULE |
        UNRESOLVED_SUPER_ABOVE_ROOT | UNRESOLVED_DOLLAR_CRATE | UNRESOLVED_WRONG_MACRO_KIND |
        UNRESOLVED_DERIVE_AFTER_ATTRIBUTE | include_outside::INCLUDE_OUTSIDE_PACKAGE |
        failed_call::FAILED_CALL | test_marks::TEST_REFUSED | test_marks::TEST_DUPLICATED |
        blaze_drive::task::MODULE_FILE_AMBIGUOUS_RULE | blaze_drive::task::MODULE_FILE_MISSING_RULE |
        blaze_drive::task::PATH_FILE_MISSING_RULE | module_missing::CFG_VER_GATE_RULE
    )
}

/// Whether a names finding of `rule` (blaze-cli's area) is a warning: drawn after the answer,
/// never an error (main.rs `every_rule`, print.rs). The one list of them.
pub(crate) fn warning(rule: u16) -> bool {
    matches!(rule, include_outside::INCLUDE_OUTSIDE_PACKAGE | test_marks::TEST_DUPLICATED)
}

/// A placed include, failed call or test mark. Its message starts with [`place_pieces`].
struct Unresolved {
    at: (u32, u32),
    message: std::vec::Vec<u8>,
}

/// Each path's report rule and its item-relative finding, kept until the crate's record is written.
type PathFindings = std::vec::Vec<(u16, PathFinding), blaze_own::SharedAlloc<'static>>;

/// The failing segment's range from the item's start. The message holds the file, item chain,
/// edition and [`unresolved_args`], separated by 0x1F for [`place_pieces`].
struct PathFinding {
    at: (u32, u32),
    message: std::vec::Vec<u8, blaze_own::SharedAlloc<'static>>,
}

/// The pieces before the arguments in a [`placed`] finding's message.
const PLACE_PIECES: usize = 3;

/// The byte range of `word` in `text` at or after `from`, as a whole identifier.
fn find_word(text: &str, word: &str, from: usize) -> Option<(u32, u32)> {
    let ident = |b: u8| b == b'_' || b.is_ascii_alphanumeric();
    let bytes = text.as_bytes();
    let mut at = from;
    while let Some(found) = text.get(at..).and_then(|rest| rest.find(word)) {
        let start = at + found;
        let end = start + word.len();
        let before = start.checked_sub(1).and_then(|b| bytes.get(b)).map_or(false, |&b| ident(b));
        let after = bytes.get(end).map_or(false, |b| ident(*b));
        if !before && !after && !word.is_empty() {
            return Some((u32::try_from(start).ok()?, u32::try_from(end).ok()?));
        }
        at = start + word.len().max(1);
    }
    None
}

/// Every `use` and macro path of crate `c` that the resolver refused. The project's own (a
/// checkout file, `/0/`) are findings in `own`, sorted; the number of the others (a fetched or
/// toolchain crate's: not the project's to fix) is returned, counted in one note. A path that
/// waits on a failed dependency (`waits`: written into it, or failing in a scope a glob or
/// import into it left unknown) is counted too, never a finding: that crate's failure is
/// reported once, at it (plan row A8, rule 19).
fn unresolved<'a>(c: &blaze_scope::resolve::CrateNames<'a>, member: bool, waits: &blaze_scope::waits_on::WaitsOn<'_, 'a>, own: &mut PathFindings) -> u32 {
    use blaze_surface::ScopeError;
    let project = member && c.files.iter().any(|file| file.path.starts_with("/0/"));
    let mut elsewhere = 0u32;
    for r in c.done.values() {
        for error in r.scope.as_ref().errors.iter() {
            let (loc, path, segment, why) = match error {
                ScopeError::Import { site, path, segment, why } => {
                    let fragment = site.expansion.unwrap_or(r.scope.as_ref().module);
                    (c.tables.use_locs.get(&fragment).and_then(|locs| locs.get(bstd::int::idx(site.index)).copied()), path, bstd::int::idx(*segment), *why)
                }
                ScopeError::Macro { call, path, segment, why } => (c.tables.calls.get(call).map(|src| src.loc), path, bstd::int::idx(*segment), *why),
                ScopeError::ExternCrate { .. } | ScopeError::RestrictedNotAncestor { .. }
                | ScopeError::Duplicate { .. } | ScopeError::WiderReexport { .. }
                | ScopeError::Ambiguous { .. } | ScopeError::Inconsistent { .. }
                | ScopeError::RecursionLimit { .. } | ScopeError::Refused { .. } => continue,
            };
            let into_failed = waits.waits_on(r.scope.as_ref().module, error).is_some();
            if !project || into_failed {
                elsewhere += 1;
                continue;
            }
            let mut message = std::vec::Vec::new_in(*own.allocator());
            let mut at = (0u32, 0u32);
            let file = loc.and_then(|loc| c.files.get(bstd::int::idx(loc.file)).map(|file| (loc, *file)));
            match file.and_then(|(loc, file)| Some((loc, file, crate::work::item_holding(&file.outline, loc.offset)?))) {
                Some((_, file, item)) => {
                    let text = file.text;
                    let entry = item.range.of(text);
                    // The failing segment: the path's segments found in order in the item's text.
                    let mut from = 0usize;
                    let mut found = None;
                    for seg in path.segments.iter().take(segment + 1) {
                        found = find_word(entry, seg, from);
                        from = found.map_or(from, |(_, end)| bstd::int::idx(end));
                    }
                    at = found.unwrap_or((0, 0));
                    message.extend_from_slice(file.path.trim_start_matches("/0/").as_bytes());
                    message.push(0x1F);
                    let chain = crate::work::item_chain(&file.outline, item, text);
                    message.extend_from_slice(&blaze_hex::encode_u64(chain));
                }
                None => message.push(0x1F),
            }
            message.push(0x1F);
            message.push(b'0' + c.edition.byte());
            message.push(0x1F);
            unresolved_args(&mut message, why, path.kind, &path.segments, segment);
            own.push((rule_of(why), PathFinding { at, message }));
        }
    }
    // The scopes are a map: its order reaches the record only sorted (rule 25).
    own.sort_unstable_by(|(ra, a), (rb, b)| (ra, &a.message[..], a.at).cmp(&(rb, &b.message[..], b.at)));
    elsewhere
}

/// Append the arguments of the reason's wording row, separated by the record's 0x1F.
fn unresolved_args(message: &mut std::vec::Vec<u8, impl core::alloc::Allocator>, why: blaze_surface::Unresolved, kind: blaze_surface::PathKind, segments: &[&str], segment: usize) {
    use blaze_surface::{PathKind, Unresolved as Reason};
    let through = &segments[..segment.saturating_add(1).min(segments.len())];
    match why {
        Reason::NotFound => {
            message.push(b'`');
            message.extend_from_slice(segments.get(segment).copied().unwrap_or("").as_bytes());
            message.extend_from_slice(b"`\x1F");
            // The missing-name wording omits the hygiene root and spells any super prefix once.
            let scope_kind = match kind {
                PathKind::DollarCrate(_) => PathKind::Plain,
                PathKind::Super(_) => PathKind::Super(1),
                other => other,
            };
            let before = &segments[..segment.min(segments.len())];
            if scope_kind == PathKind::Plain && before.is_empty() {
                message.extend_from_slice(b"this scope");
            } else {
                message.push(b'`');
                path_arg(message, scope_kind, before);
                message.push(b'`');
            }
        }
        Reason::Private | Reason::NotAModule => path_arg(message, kind, through),
        Reason::Ambiguous(ambiguity) => {
            path_arg(message, kind, through);
            message.push(0x1F);
            message.extend_from_slice(ambiguity.name().as_bytes());
        }
        Reason::NoParent | Reason::NoCrate | Reason::WrongMacroKind | Reason::DeriveAfterAttrMacro => path_arg(message, kind, segments),
    }
}

fn path_arg(message: &mut std::vec::Vec<u8, impl core::alloc::Allocator>, kind: blaze_surface::PathKind, segments: &[&str]) {
    use blaze_surface::PathKind;
    let (root, count) = match kind {
        PathKind::Plain => ("", 0),
        PathKind::Abs => {
            message.extend_from_slice(b"::");
            ("", 0)
        }
        PathKind::Crate => ("crate", 1),
        PathKind::SelfMod => ("self", 1),
        PathKind::Super(depth) => ("super", usize::from(depth)),
        PathKind::DollarCrate(_) => ("$crate", 1),
    };
    for (i, name) in core::iter::repeat(root).take(count).chain(segments.iter().copied()).enumerate() {
        if i > 0 {
            message.extend_from_slice(b"::");
        }
        message.extend_from_slice(name.as_bytes());
    }
}

/// Where a finding recognized by [`placed`] is to be drawn, read from its message alone (no file is
/// read here): its file, its item's chain and the edition the chain was made in, and the
/// words. `None` for one with no file: drawn at its crate's name. The item's start in the file
/// as it is today is found where the file is read, once for all its findings (print.rs
/// `list`: one whose item is no longer there is drawn at its crate's name too).
pub(crate) fn place_pieces(message: &[u8]) -> Result<(Option<(&str, u64, blaze_surface::Edition)>, &[u8]), CliError> {
    let mut pieces = message.splitn(PLACE_PIECES + 1, |b| *b == 0x1F);
    let (Some(path), Some(chain), Some(edition), Some(words)) = (pieces.next(), pieces.next(), pieces.next(), pieces.next()) else {
        return Err(CliError::Text { what: "an unresolved path's finding holds no place pieces" });
    };
    if path.is_empty() || chain.len() != 16 {
        return Ok((None, words));
    }
    let path = core::str::from_utf8(path).map_err(|_| CliError::Text { what: "a path is not UTF-8" })?;
    let chain = blaze_hex::decode_u64(chain).ok().ok_or_else(|| CliError::Text { what: "an unresolved path's item digest is not hex" })?;
    let edition = edition.first().and_then(|b| b.checked_sub(b'0')).and_then(blaze_surface::Edition::from_byte).ok_or_else(|| CliError::Text { what: "an unresolved path's finding holds no edition" })?;
    Ok((Some((path, chain, edition)), words))
}

/// The names step's state for a command (end-state.md D157): the crate list it plans from, read
/// in place (blaze-world crate_list.rs version 6), each crate by subject, what the tasks made (a
/// task that asks for its files' `Surface`s answers from here when entered again), and the world
/// the list stands for, made only when a task needs it ([`Names::made_or_make`]). Every planner
/// answers from the list, so a request whose names, scripts and proc macros all stand makes no
/// world and decodes no graph; the list's rows are in the world's order, so a row is the made
/// world's crate index.
pub struct Names<'f> {
    /// The list, its bytes held to the command's end (the command's heap).
    list: CrateList<'static>,
    /// Its bytes: what the graph's record is sealed with (engine_units.rs `discover`).
    list_bytes: &'static [u8],
    /// (subject, crate index), sorted.
    by_subject: blaze_scope::GuardedVec<'static, (ContentId, usize)>,
    made: std::vec::Vec<(ContentId, Resolved), Global>,
    /// The subjects of the crates whose records may hold nothing of a project (bottom.md
    /// section 10, namespaces): the toolchain's, and a registry archive's known by its lock checksum
    /// (the list's `PUBLIC` flag); then each run of such a crate placed on the wasm path.
    /// Whether a record is public also needs every name it reads public: the store's check.
    public: blaze_scope::GuardedVec<'static, ContentId>,
    /// (crate index, the `Script` name of its side's run), sorted, for each crate that reads
    /// one ([`blaze_world::Script::Read`]): its task Needs it (decision D115 (B), ruling (2)).
    scripts: blaze_scope::GuardedVec<'static, (usize, Name)>,
    /// Reverse of `scripts`, ordered by run and then by reader row.
    readers: blaze_scope::GuardedVec<'static, (Name, usize)>,
    /// How each run of `scripts` is placed, in its order (D112's choice point): in the run's key.
    script_placed: blaze_scope::GuardedVec<'static, crate::scripts::RanAs>,
    /// Each crate's build-script module lookup, sorted by subject, then crate: one entry a crate
    /// with a build script, so two crates of one module are two entries.
    modules: blaze_scope::GuardedVec<'static, ModuleAt>,
    /// First module in list order for each crate, or no module.
    module_by_row: blaze_scope::GuardedVec<'static, Option<usize>>,
    /// Module indices ordered by package, version and original list position.
    modules_by_package: blaze_scope::GuardedVec<'static, usize>,
    /// Each build-script module's lock-closure files digest (module subject, digest), sorted by
    /// subject: the checkout path packages its script's package reaches in `Cargo.lock`, itself
    /// left out (units.rs `script_closure_digests`), read as stamped post-graph rows after the
    /// graph stood or was made. Set once by the request's setup ([`Names::keep_script_closures`])
    /// and folded into each lookup's source ([`Names::script_module_source`]), never into the
    /// crate list: the list holds only what the graph's key covers (rule 21).
    script_closures: core::cell::OnceCell<blaze_run::guarded::GuardedVec<'static, (ContentId, ContentId)>>,
    /// The world, once a task needed it ([`Names::made_or_make`]); made with the list when the
    /// graph was made this request ([`world`]).
    world: core::cell::OnceCell<NamesWorld<'f>>,
    sealed_memory: Option<((u64, u64, u64), (u64, u64))>,
    /// What the world is made from by need: `None` for names made from a world.
    maker: Option<Maker<'f>>,
    /// The command's proc-macro runner, made by the first `CrateScope` task after the world
    /// (names/scope.rs `prepare`) and lent to every names and body job.
    procs: core::cell::Cell<Option<&'static crate::proc_runner::ProcRunner<'static>>>,
    /// Crates whose names were resolved this command, and the unresolved paths among them.
    pub resolved: u32,
    pub unresolved: u64,
    /// Policy governing `unsafe`, FFI/ABI escapes, and `asm!` in non-blessed crates (Rule 21:
    /// folded into non-blessed `CrateScope` source keys by [`parts`]).
    unsafe_policy: UnsafePolicy,
    /// Command-scoped lease keeping the unified host-sysroot bridge alive across overlapping
    /// `Stage::Scripts` and `Stage::Names` tasks (reclaimed on drop at command end, Rules 51 & 70).
    host_sysroot_lease: crate::native_sysroot::HostSysrootLease,
}

/// A crate's build-script module lookup as the list holds it: its subject (script_modules.rs
/// `subject`), the crate whose package's script it is, and the run's placement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ModuleAt {
    pub(crate) subject: ContentId,
    pub(crate) crate_at: usize,
    pub(crate) ran_as: crate::scripts::RanAs,
}

/// What a list-read [`Names`] makes its world from when a task needs it: the graph's record by
/// its key and out (the one the list was read from), the lock and the checkout path packages'
/// directories.
pub(crate) struct Maker<'f> {
    record: blaze_drive::Key,
    out: ContentId,
    lock: &'f Lock<'static>,
    members: &'f [blaze_world::CheckoutPath<'f>],
}

impl<'f> Maker<'f> {
    /// The maker of the graph record at `record` (out `out`), `members` copied into `frame`.
    pub(crate) fn new(record: blaze_drive::Key, out: ContentId, lock: &'f Lock<'static>, members: &[crate::graph::CheckoutDir], frame: &'f Frame) -> Maker<'f> {
        let members = frame.alloc_slice_from_iter(members.iter().map(|entry| blaze_world::CheckoutPath {
            id: entry.id,
            dir: crate::work::held_str(entry.dir.as_str(), frame),
            kind: entry.kind,
        }));
        Maker { record, out, lock, members }
    }
}

/// The names world (blaze-world): every crate's input, made from the graph's record, the lock,
/// the toolchain's shelf and the fetched sources ([`world`], [`Names::made_or_make`]), with what
/// a task reads of it beyond the list: the decoded graph, where each package was placed, each
/// module lookup's package, version and features.
pub(crate) struct NamesWorld<'f> {
    world: World<'f>,
    /// Each crate's word for `public`, in world order (the crate list's `PUBLIC` flag).
    crate_public: crate::guarded::Scratch<'static, bool>,
    /// The command's heap (`FetchEnv::heap`): what the crate list's facts are worked out in
    /// ([`blaze_world::crate_list::ListFacts`]).
    heap: Alloc<'static>,
    /// As [`Names`]'s, from the world.
    scripts: std::vec::Vec<(usize, Name), Global>,
    /// (crate index, its build script's root file, package-relative), sorted: the file a
    /// failed script is named by (not_checked.rs).
    script_roots: std::vec::Vec<(usize, &'static str), Global>,
    /// Each crate's build-script module lookup (script_modules.rs), sorted by subject, then
    /// crate: one entry a crate reading a script, so two crates of one module are two entries.
    script_modules: std::vec::Vec<crate::script_modules::ScriptModule<'static>, Global>,
    /// The unit graph the world was made from: a proc-macro crate's unit, whose
    /// module identity the runner keys it by (proc_runner.rs).
    graph: &'static blaze_unit_graph::UnitGraph<'static>,
    /// Where the world placed each locked package (proc_callers.rs): populated on the eager
    /// discovery path (`make_world`), empty on the lazy standing-list path (`make_world_from_list`).
    placed: blaze_run::guarded::GuardedVec<'static, (LockId, blaze_world::Place<'static>)>,
    /// On-demand pack opener when the world was made lazily from a standing `CrateList`
    /// (`make_world_from_list`); `None` when packs were opened eagerly into `world.texts.packs()`.
    lazy_trees: Option<&'static crate::body_types::SyncLazyTrees<'static>>,
    /// What making the world did ([`Opened`]): the profile's `plan:` line.
    opened: &'static Opened,
    // Drop the arena after the world and its columns.
    reader: std::rc::Rc<Reader>,
}

impl<'f> NamesWorld<'f> {
    /// The world: its crates in index order (the list's rows), their texts (body_types.rs).
    pub(crate) fn world(&self) -> &World<'_> {
        &self.world
    }

    /// The mixed queue can lend the immutable columns while the coordinator mutates Names.
    ///
    /// # Safety
    /// Keep the lease through worker joins and destruction of all column, job and export
    /// views. Only descriptors backed by the reader or command may outlive this borrow.
    #[expect(unsafe_code, reason = "the queue must retain its reader lease until all workers join")]
    pub(crate) unsafe fn world_for_queue(&self, lease: &mut Option<QueueReader>) -> &World<'f> {
        let held = lease.get_or_insert_with(|| QueueReader {
            first: std::rc::Rc::clone(&self.reader),
            additional: std::vec::Vec::new(),
        });
        // A queue borrowing another world must retain both arenas until its workers join.
        if !std::rc::Rc::ptr_eq(&held.first, &self.reader)
            && !held.additional.iter().any(|reader| std::rc::Rc::ptr_eq(reader, &self.reader))
        {
            held.additional.push(std::rc::Rc::clone(&self.reader));
        }
        &self.world
    }

    /// Whether `self.world.texts.packs()` holds all opened packs (true for eager discovery, false
    /// when packs are opened lazily via [`Self::lazy_trees`]).
    pub(crate) fn has_open_packs(&self) -> bool {
        self.lazy_trees.is_none()
    }

    /// On-demand pack opener when this world was built lazily from a standing `CrateList`.
    pub(crate) fn lazy_trees(&self) -> Option<&'static crate::body_types::SyncLazyTrees<'static>> {
        self.lazy_trees
    }

    /// Thread-safe packs view for names workers (`SyncLazy` when built lazily, `Open` when eager).
    pub(crate) fn packs<'a>(&'a self, fs: &'a bstd::fs::Fs) -> crate::job_texts::SyncPacks<'a> {
        match self.lazy_trees {
            Some(lazy) => crate::job_texts::SyncPacks::SyncLazy(lazy, fs),
            None => crate::job_texts::SyncPacks::Open(self.world.texts.packs()),
        }
    }

    /// The unit graph the world was made from.
    pub(crate) fn graph(&self) -> &blaze_unit_graph::UnitGraph<'_> {
        self.graph
    }

    /// What making the world did: its graph decodes, fetched records mapped and packages placed.
    pub(crate) fn opened(&self) -> &Opened {
        self.opened
    }

    /// Where the world placed each locked package (proc_callers.rs).
    #[cfg(feature = "sandbox")]
    pub(crate) fn proc_places(&self, heap: blaze_own::SharedAlloc<'static>) -> impl ExactSizeIterator<Item = (LockId, blaze_world::Place<'static>)> + '_ {
        use blaze_world::Place;
        let keep = move |dir: &str| &*blaze_own::Box::leak_static(blaze_own::String::from_str_in(dir, heap).into_boxed_str());
        self.placed.iter().map(move |&(id, place)| {
            // Pack views borrow the command's mapped source records. Only their directory and
            // the checkout/path directories can point into the Names frame.
            let place = match place {
                Place::Checkout { dir } => Place::Checkout { dir: keep(dir) },
                Place::Path { dir } => Place::Path { dir: keep(dir) },
                Place::Pack { view, dir } => Place::Pack { view, dir: keep(dir) },
            };
            (id, place)
        })
    }

    /// Each build-script run the world's crates read — plus every transitive `links_closure`
    /// producer run on the reader's `Side` (Issue #2894): (its `Script` subject, as the world
    /// named it, its build-script unit, the side of the crates that read it), sorted by subject,
    /// each once. The runs a `Script` part can name (scripts.rs `Scripts::open`), no unit of the
    /// graph walked beyond them; the list's runs table is written from it.
    pub(crate) fn script_runs<'s>(&self, alloc: Alloc<'s>) -> crate::guarded::Scratch<'s, (ContentId, blaze_unit_graph::UnitId, blaze_world::Side)> {
        collect_script_runs_with_links(
            self.graph,
            self.scripts.iter().filter_map(|(at, name)| {
                let krate = self.world.crates.get(*at)?;
                let blaze_world::Origin::Unit(unit) = krate.origin else { return None };
                let script = self.graph.units.get(unit.index()).and_then(|unit| unit.build_script)?;
                Some((name.subject, script, krate.side))
            }),
            self.heap,
            alloc,
        )
    }

    /// The build-script module lookup of `subject` whole (its package, version and features:
    /// what the lookup's job asks), if it is one.
    pub(crate) fn script_module(&self, subject: ContentId) -> Option<&crate::script_modules::ScriptModule<'_>> {
        let at = self.script_modules.partition_point(|module| module.subject < subject);
        self.script_modules.get(at).filter(|module| module.subject == subject)
    }

    fn script_module_of(&self, at: usize) -> Option<&crate::script_modules::ScriptModule<'_>> {
        self.script_modules.iter().find(|module| module.crate_at == at)
    }

    fn script_root(&self, at: usize) -> Option<&str> {
        self.script_roots.binary_search_by_key(&at, |(krate, _)| *krate).ok().map(|i| self.script_roots[i].1)
    }

    fn script_name_of(&self, at: usize) -> Option<[u8; 33]> {
        let (_, name) = self.scripts.iter().find(|(of, _)| *of == at)?;
        let mut bytes = [0; 33];
        bytes[0] = name.kind.wire_byte();
        bytes[1..].copy_from_slice(&name.subject.0);
        Some(bytes)
    }
}

impl<'f> Names<'f> {
    /// The names read from the crate list `list` (its bytes held to the command's end), the
    /// world made by need from `maker`'s record ([`Names::made_or_make`]). No world is made and
    /// no graph decoded here: O(crates), the list's rows read in place (end-state.md D157).
    pub(crate) fn of_list(list_bytes: &'static [u8], maker: Option<Maker<'f>>, heap: Alloc<'static>) -> Result<Names<'f>, ListRefused> {
        let list = CrateList::open(list_bytes).map_err(ListRefused::Open)?;
        // Fail-fast by cost order (Rule 88): validate every pure `RunIds` crate-graph invariant
        // (< 1 ms, zero IO) right after loading `CrateList`, BEFORE spawning `Names`/`Heads`/`Bodies`.
        if let Err(err) = crate::engine_start::validate_crate_list_invariants(&list, heap) {
            #[derive(Clone, Copy)]
            enum PreflightIgnore {
                NonGraphRunIdsDetail,
            }
            impl bstd::error::Why for PreflightIgnore {
                fn id(self) -> &'static str {
                    match self {
                        PreflightIgnore::NonGraphRunIdsDetail => {
                            "preflight-non-graph-run-ids: validate_crate_list_invariants returns only graph variants; mapped to ListRefused::Fact"
                        }
                    }
                }
            }
            let (row, what) = match err {
                crate::run_ids::RunIdsError::Unplaced { krate, why } => (
                    (0..list.len()).find(|&r| CrateGraph::name(&list, r) == krate).unwrap_or(0),
                    why,
                ),
                crate::run_ids::RunIdsError::PrefixClash { first, .. } => (
                    (0..list.len()).find(|&r| CrateGraph::name(&list, r) == first).unwrap_or(0),
                    "two crates share an 8-byte `CrateItemKey` prefix (`RunIds` invariant)",
                ),
                crate::run_ids::RunIdsError::Cycle { krate } => (
                    (0..list.len()).find(|&r| CrateGraph::name(&list, r) == krate).unwrap_or(0),
                    "crate dependency graph contains a cycle (`RunIds` invariant)",
                ),
                crate::run_ids::RunIdsError::NoRow { krate, .. } => (
                    (0..list.len()).find(|&r| CrateGraph::name(&list, r) == krate).unwrap_or(0),
                    "crate depends on an out-of-bounds row (`RunIds` invariant)",
                ),
                crate::run_ids::RunIdsError::UnitRootOutside { krate, .. } => (
                    (0..list.len()).find(|&r| CrateGraph::name(&list, r) == krate).unwrap_or(0),
                    "member crate root is outside checkout `/0/` (`RunIds` invariant)",
                ),
                other => {
                    bstd::error::ignored(other, PreflightIgnore::NonGraphRunIdsDetail);
                    (0, "crate graph failed millisecond-0 `RunIds` invariant validation")
                }
            };
            return Err(ListRefused::Fact { row, what });
        }
        let n = list.len();
        let mut by_subject = blaze_scope::GuardedVec::from_iter_in(
            (0..n).map(|r| (blaze_drive::key::crate_scope_name(&list.key(r)).subject, r)), heap,
        );
        by_subject.sort_unstable();
        let mut scripts = blaze_scope::GuardedVec::new_in(heap);
        for r in 0..n {
            if let Some(name) = list.script(r) {
                if name[0] != Kind::Script.wire_byte() {
                    return Err(ListRefused::Fact { row: r, what: "a script part of another kind than `Script`" });
                }
                let mut subject = [0u8; 32];
                subject.copy_from_slice(&name[1..]);
                scripts.push((r, Name::new(Kind::Script, ContentId(subject))));
            }
        }
        let mut readers = blaze_scope::GuardedVec::from_iter_in(scripts.iter().map(|&(row, name)| (name, row)), heap);
        readers.sort_unstable();
        let mut modules = blaze_scope::GuardedVec::new_in(heap);
        modules.reserve(list.modules().count());
        let mut module_by_row = blaze_scope::GuardedVec::from_iter_in(core::iter::repeat(None).take(n), heap);
        for module in list.modules() {
            let ran_as = match module.ran_as {
                2 => crate::scripts::RanAs::Native,
                _ => return Err(ListRefused::Fact { row: module.row, what: "a module's placement byte that no `RanAs` has" }),
            };
            module_by_row.get_mut(module.row).ok_or(ListRefused::Fact {
                row: module.row, what: "a module outside the crate list",
            })?.get_or_insert(modules.len());
            modules.push(ModuleAt { subject: ContentId(module.subject), crate_at: module.row, ran_as });
        }
        let mut modules_by_package = blaze_scope::GuardedVec::from_iter_in(0..modules.len(), heap);
        modules_by_package.sort_unstable_by_key(|&index| {
            let row = modules[index].crate_at;
            (list.package(row), list.version(row), index)
        });
        // The list holds them sorted by (subject, row) (crate_list.rs `open` checks it).
        let mut script_placed = blaze_scope::GuardedVec::new_in(heap);
        script_placed.reserve(scripts.len());
        for (at, _) in scripts.iter() {
            let module = module_by_row.get(*at).copied().flatten().and_then(|index| modules.get(index))
                .ok_or(ListRefused::Fact { row: *at, what: "a crate that reads a build script's run with no module lookup (ruling D115 (3))" })?;
            script_placed.push(module.ran_as);
        }
        // The public crates, in the list's order, then their runs placed on the wasm path (as
        // [`world`] tells them: ruling D115 sharing (i)). Both `CrateScope` and `ImplBucket`
        // subjects are added so closed public crates' impl tables are shareable and publishable.
        let mut public = blaze_scope::GuardedVec::new_in(heap);
        for r in (0..n).filter(|r| list.public(*r)) {
            let key = list.key(r);
            public.push(blaze_drive::key::crate_scope_name(&key).subject);
            public.push(blaze_ladder::front2::buckets::impl_tables_name(key).subject);
        }
        for ((at, name), ran_as) in scripts.iter().zip(script_placed.iter()) {
            if crate::scripts::run_is_public(list.public(*at), *ran_as) {
                public.push(name.subject);
            }
        }
        let host_sysroot_lease = crate::native_sysroot::acquire_command_lease();
        crate::native_sysroot::register_host_toolchain_keys(
            &host_sysroot_lease,
            (0..n).filter(|&r| CrateGraph::toolchain(&list, r)).map(|r| list.key(r)),
        );
        Ok(Names {
            list,
            list_bytes,
            by_subject,
            made: std::vec::Vec::new(),
            public,
            scripts,
            readers,
            script_placed,
            modules,
            module_by_row,
            modules_by_package,
            script_closures: core::cell::OnceCell::new(),
            world: core::cell::OnceCell::new(),
            sealed_memory: None,
            maker,
            procs: core::cell::Cell::new(None),
            resolved: 0,
            unresolved: 0,
            unsafe_policy: UnsafePolicy::Allow,
            host_sysroot_lease,
        })
    }

    /// Configures `<store>/native-sysroot-v1/<dir>/` on the command's unified host-sysroot bridge
    /// right at command start so `Stage::Names` (`core` included) hits disk-cached sysroot records
    /// from `t = 0.0 s` without waiting for `native_module_compile`.
    pub(crate) fn configure_host_sysroot_disk_dir(
        &self,
        store: &std::path::Path,
        host_triple: &str,
        tc_id: blaze_toolchain::ToolchainId,
        producers: &blaze_ids::producer::Producers,
    ) {
        crate::native_sysroot::configure_command_bridge_disk_dir(
            &self.host_sysroot_lease,
            store,
            host_triple,
            tc_id,
            producers,
        );
    }

    /// The active unsafe policy for this command.
    pub(crate) fn unsafe_policy(&self) -> UnsafePolicy {
        self.unsafe_policy
    }

    /// Sets the active unsafe policy before `CrateScope` keys are planned by [`parts`] (Rule 21).
    pub(crate) fn set_unsafe_policy(&mut self, policy: UnsafePolicy) {
        self.unsafe_policy = policy;
    }

    /// The crate list these names plan from.
    pub(crate) fn list(&self) -> &CrateList<'static> {
        &self.list
    }

    /// The list's bytes, as written or read back.
    pub(crate) fn list_bytes(&self) -> &'static [u8] {
        self.list_bytes
    }

    /// The world, when it was made (with the list, or by need).
    pub(crate) fn made(&self) -> Option<&NamesWorld<'f>> {
        self.world.get()
    }

    /// The world, made now if no task made it yet: the graph's record read again by the key the
    /// list was read from, the world made from it under the span naming `needed_by`, and every
    /// row of the list checked to be the made world's crate at that index (a world that differs
    /// is refused, never mixed with the list's answers). Made once a request: the cell is the
    /// request's, dropped with it; nothing is kept between requests (rule 70). `Err` for the
    /// store's own failure; `Ok(Err)` names why the world was not made.
    pub(crate) fn made_or_make(
        &self,
        cx: &Cx,
        root: &Dir<ReadWrite>,
        store: &mut dyn Store<'_>,
        env: &FetchEnv<'_>,
        needed_by: NeededBy,
    ) -> Result<Result<&NamesWorld<'f>, WorldRefused>, CliError> {
        if let Some(made) = self.world.get() {
            return Ok(Ok(made));
        }
        let refused = |why| Ok(Err(WorldRefused { needed_by, why }));
        let Some(maker) = self.maker.as_ref() else { return refused(WorldWhy::NoMaker) };
        let cx = cx.span(needed_by.span());
        let (view, sections) = match crate::engine_units::stored_graph_at(&cx, store, maker.record)? {
            Ok(found) => found,
            Err(why) => return refused(WorldWhy::Back(why)),
        };
        if view.out != maker.out {
            return refused(WorldWhy::Back(crate::engine_units::BackRefused::Out { key: maker.record }));
        }
        let made = match make_world(&cx, root, sections.graph, maker.lock, maker.members, &[], &[], env, Some(self.list)) {
            Ok(made) => made,
            Err(why) => return refused(WorldWhy::Make(why)),
        };
        let (crates, rows) = (made.world.crates.len(), self.list.len());
        if let Some(row) = (0..crates.max(rows)).find(|r| *r >= crates || *r >= rows || self.list.key(*r) != made.world.crates[*r].input.key) {
            return refused(WorldWhy::ListMoved { row, crates, rows });
        }
        // Every answer the planners took from the list, against the world's (rule 21: two values
        // under one key are refused, never mixed): a fact of the list whose input the graph's key
        // missed (a lock entry moved under one key, say) stops the request here, by name.
        let differs = {
            let _cx = cx.span("names: the crate list checked against the world made");
            self.differences_from(&made)
        };
        if let Some(differs) = differs {
            return refused(WorldWhy::ListDiffers(differs));
        }
        // The cell was empty above, and nothing between filled it (one request, one thread).
        Ok(Ok(self.world.get_or_init(|| made)))
    }

    /// The command's proc-macro runner, once made.
    pub(crate) fn procs(&self) -> Option<&'static crate::proc_runner::ProcRunner<'static>> {
        self.procs.get()
    }

    /// Sets the runner, once a command.
    pub(crate) fn set_procs(&self, procs: &'static crate::proc_runner::ProcRunner<'static>) {
        self.procs.set(Some(procs));
    }
}

impl Names<'_> {
    /// File one worker's result in subject order for both check drivers.
    pub(crate) fn keep_resolution(&mut self, name: Name, resolved: Resolved, ok: bool, unresolved: u32) -> Result<(), TaskFailure> {
        match self.made.binary_search_by_key(&name.subject, |row| row.0) {
            Ok(_) => Err(TaskFailure { name, why: Why::Refused { what: "a second resolution of the same crate", rule: RULE } }),
            Err(at) => {
                self.made.insert(at, (name.subject, resolved));
                self.resolved += u32::from(ok);
                self.unresolved += u64::from(unresolved);
                Ok(())
            }
        }
    }

    /// What this world keeps of the crates resolved this command, to the command's end, for the
    /// profile's memory lines (engine_memory.rs): how many crates, the bytes of their read lists
    /// and findings (a later step reads the lists), and the payload bytes
    /// not yet handed to a record (an answered crate hands its payload over, names/scope.rs
    /// `hand_payload`, so this is 0 once every crate resolved was answered). A walk made once,
    /// when the profile is written: profile-only, never in a record (rule 25).
    pub(crate) fn held(&self) -> (u64, u64, u64) {
        self.sealed_memory.map_or_else(|| self.held_by_crates(), |(held, _)| held)
    }

    /// The names step's own frame ([`NAMES_FRAME`]): its bytes in use and committed now. It
    /// takes the world's reads (the shelf, the members' places, whatever is read through the
    /// world's checkout reader; the fetched records are mapped, [`Folder`], not read into it),
    /// held to the command's end. `(0, 0)` while no world was made (none was reserved).
    pub(crate) fn frame_held(&self) -> (u64, u64) {
        self.sealed_memory.map_or_else(
            || self.world.get().map_or((0, 0), |made| (made.reader.frame.used().widen_to::<u64>(), made.reader.frame.committed().widen_to::<u64>())),
            |(_, frame)| frame,
        )
    }

    pub(crate) fn release_construction(&mut self) {
        if self.sealed_memory.is_none() {
            self.sealed_memory = Some((self.held(), self.frame_held()));
            drop(self.world.take());
            self.maker = None;
            drop(core::mem::take(&mut self.made));
        }
    }

    fn held_by_crates(&self) -> (u64, u64, u64) {
        let mut lists = 0usize;
        let mut payloads = 0usize;
        for (_, resolved) in self.made.iter() {
            let paths: usize = resolved.files.iter().chain(resolved.absent.iter()).map(|path| path.capacity()).sum();
            let data: usize = resolved.data.iter().map(|(path, from)| path.capacity() + from.capacity()).sum();
            let slots = (resolved.files.capacity() + resolved.absent.capacity()) * core::mem::size_of::<String>() + resolved.data.capacity() * core::mem::size_of::<(String, String)>();
            let placed_bytes: usize = resolved.left_package.iter()
                .chain(resolved.failed_calls.iter())
                .map(|one| core::mem::size_of::<Unresolved>() + one.message.len())
                .sum();
            let path_bytes: usize = resolved.findings.iter().map(|entry| core::mem::size_of_val(entry) + entry.1.message.len()).sum();
            let mark_bytes: usize = resolved.test_marks.iter().map(|entry| core::mem::size_of_val(entry) + entry.1.message.len()).sum();
            let failed = resolved.failed.as_ref().map_or(0, |words| words.capacity());
            lists += paths + data + slots + placed_bytes + path_bytes + mark_bytes + failed;
            payloads += resolved.payload.len();
        }
        (self.made.len().widen_to::<u64>(), lists.widen_to::<u64>(), payloads.widen_to::<u64>())
    }

    /// The `Script` name the crate at world index `at` reads, if its package has a build script.
    pub(crate) fn script_of(&self, at: usize) -> Option<Name> {
        self.scripts.binary_search_by_key(&at, |(krate, _)| *krate).ok().map(|i| self.scripts[i].1)
    }

    /// The world index of the crate whose `CrateScope` subject is `subject`.
    pub(crate) fn crate_at(&self, subject: ContentId) -> Option<usize> {
        self.by_subject.binary_search_by_key(&subject, |(subject, _)| *subject).ok().map(|i| self.by_subject[i].1)
    }

    /// The crate at world index `at` as it is printed: its crate name, and whether it is the
    /// macro side's copy.
    pub(crate) fn crate_label(&self, at: usize) -> (&str, bool) {
        (CrateGraph::name(&self.list, at), CrateGraph::side(&self.list, at) == blaze_world::Side::Macro)
    }

    /// Each build-script run the world's crates read: (its `Script` subject, as the world named
    /// it, its build-script unit, the side of the crates that read it), sorted by subject, each
    /// once: the list's runs table ([`NamesWorld::script_runs`] wrote it). The runs a `Script`
    /// part can name (scripts.rs `Scripts::open`), no unit of the graph walked beyond them.
    pub(crate) fn script_runs<'s>(&self, alloc: Alloc<'s>) -> crate::guarded::Scratch<'s, (ContentId, blaze_unit_graph::UnitId, blaze_world::Side)> {
        with alloc = alloc {
            let mut runs = crate::guarded::Scratch::new();
            runs.extend_from_iter(self.list.runs().map(|run| (ContentId(run.subject), blaze_unit_graph::UnitId(run.unit), run.side)));
            runs
        }
    }

    /// The run of `subject` as the list holds it: its unit, side, package name and version, and
    /// the `Script` runs its `links` closure reads (engine_scripts.rs `plan`).
    pub(crate) fn script_run(&self, subject: ContentId) -> Option<blaze_world::crate_list::RunRow<'static>> {
        self.list.run(subject.0)
    }

    /// The world indices of the crates that read the `Script` run `script`, in index order.
    pub(crate) fn script_readers(&self, script: Name) -> impl Iterator<Item = usize> + '_ {
        let start = self.readers.partition_point(|(name, _)| *name < script);
        self.readers[start..].iter().take_while(move |(name, _)| *name == script).map(|(_, at)| *at)
    }

    /// The build-script file (package-relative) of the crate at world index `at`.
    pub(crate) fn script_root(&self, at: usize) -> Option<&str> {
        self.list.module_of(at).map(|module| module.root)
    }

    /// Each `Script` run's (subject, the reading crate's world key, its placement): its part
    /// source's inputs (scripts.rs `parts`). Includes any transitive `links_closure` producer run
    /// recorded in the crate list's runs table that has no direct crate row on that side
    /// (Issue #2894), so the scripts stage plans every `links` producer before its readers.
    pub(crate) fn script_keys(&self) -> impl Iterator<Item = (ContentId, ContentId, crate::scripts::RanAs)> + '_ {
        let direct = self
            .scripts
            .iter()
            .zip(self.script_placed.iter())
            .map(|((at, name), ran_as)| (name.subject, self.list.key(*at).0, *ran_as));
        let extra = self.list.runs().filter_map(move |run| {
            let subject = ContentId(run.subject);
            if self.script_readers(Name::new(Kind::Script, subject)).next().is_some() {
                return None;
            }
            Some((subject, links_producer_run_key(&run), crate::scripts::RanAs::Native))
        });
        direct.chain(extra)
    }

    /// Whether any build script in `self` whose reading crate satisfies `allow(crate_at)` is placed
    /// on [`crate::scripts::RanAs::Native`]. Used to defer recursive Linux host sysroot hashing
    /// until a command actually selects a native build script.
    pub(crate) fn has_native_script(&self, mut allow: impl FnMut(usize) -> bool) -> bool {
        self.scripts
            .iter()
            .zip(self.script_placed.iter())
            .any(|((at, _), ran_as)| *ran_as == crate::scripts::RanAs::Native && allow(*at))
    }

    /// The module lookup needed by `script`, whether read directly by a crate row in `world.crates`
    /// or reached as a transitive `links_closure` producer on another side (Issue #2894).
    pub(crate) fn script_module_for_run(&self, script: Name) -> Option<ModuleAt> {
        if let Some(module) = self.script_readers(script).next().and_then(|at| self.script_module_of(at)) {
            return Some(module);
        }
        let run = self.script_run(script.subject)?;
        let package = |index: usize| {
            let row = self.modules[index].crate_at;
            (self.list.package(row), self.list.version(row))
        };
        let key = (run.name, run.version);
        let at = self.modules_by_package.partition_point(|&index| package(index) < key);
        let &index = self.modules_by_package.get(at)?;
        (package(index) == key).then(|| self.modules[index])
    }

    /// The `Script` part's name (kind byte, subject) of the crate at world index `at`, when its
    /// build script's run is a task: the crate list's script column (graph_payload.rs).
    pub(crate) fn script_name_of(&self, at: usize) -> Option<[u8; 33]> {
        self.list.script(at)
    }

    /// Every build-script module lookup's subject, sorted (repeats adjacent: one a crate).
    pub(crate) fn script_module_subjects(&self) -> impl Iterator<Item = ContentId> + '_ {
        self.modules.iter().map(|module| module.subject)
    }

    /// Each build-script module's (subject, package, version), sorted by subject, one a
    /// subject: the roots of the lock walks [`Names::keep_script_closures`] is given the digests
    /// of (the package of the module's first crate, which every crate of one module shares).
    pub(crate) fn script_module_packages(&self) -> impl Iterator<Item = (ContentId, &'static str, &'static str)> + '_ {
        let mut last = None;
        self.modules.iter().filter(move |module| last.replace(module.subject) != Some(module.subject)).map(move |module| (module.subject, self.list.package(module.crate_at), self.list.version(module.crate_at)))
    }

    /// Keeps the lock-closure digests of the build-script modules (`(subject, digest)`, sorted
    /// by subject), once a request: a second keep is a typed refusal, never a replace.
    pub(crate) fn keep_script_closures(&self, digests: blaze_run::guarded::GuardedVec<'static, (ContentId, ContentId)>) -> Result<(), ScriptClosure> {
        self.script_closures.set(digests).map_err(|_| ScriptClosure::KeptTwice)
    }

    /// The source of the module lookup of `subject` (script_modules.rs `part_source`): the
    /// graph's source, the subject and its lock closure's files digest. Refused, typed, when no
    /// digest was kept this request or none is of `subject` (the setup did not run, or walked
    /// another set of modules): never a lookup keyed without its closure (rule 21).
    pub(crate) fn script_module_source(&self, graph_source: ContentId, subject: ContentId) -> Result<ContentId, ScriptClosure> {
        let digests = self.script_closures.get().ok_or(ScriptClosure::NotKept)?;
        let at = digests.binary_search_by_key(&subject, |(one, _)| *one).map_err(|_| ScriptClosure::Missing { subject })?;
        Ok(crate::script_modules::part_source(graph_source, subject, digests[at].1))
    }

    /// The module lookup the script read by the crate at world index `at` Needs.
    pub(crate) fn script_module_of(&self, at: usize) -> Option<ModuleAt> {
        self.module_by_row.get(at).copied().flatten().and_then(|index| self.modules.get(index).copied())
    }

    /// The build-script module lookup of `subject`, if it is one (else a proc-macro crate's):
    /// its first crate. Its package, version and features are the world's
    /// ([`NamesWorld::script_module`]).
    pub(crate) fn script_module(&self, subject: ContentId) -> Option<ModuleAt> {
        let at = self.modules.partition_point(|module| module.subject < subject);
        self.modules.get(at).filter(|module| module.subject == subject).copied()
    }

    /// How many of the answers these names give from the list differ from the made world's,
    /// crate by crate (0 when they agree; `None` while no world was made): each crate's key,
    /// subject, label, script part, module (subject, placement, root) and public word; the runs
    /// (subject, unit, side, name, version and the `links` producers the graph's closure names);
    /// the proc-macro subjects. The planners' seam's oracle: run on every world made by need
    /// ([`Names::made_or_make`]) and, under test, on every world discovered ([`world`]); its
    /// controls in tests/engine_ready_edit_tests.rs.
    pub(crate) fn list_differences(&self) -> Option<Option<ListDiffers>> {
        self.world.get().map(|made| self.differences_from(made))
    }

    /// [`Names::list_differences`] against `made`, before it is kept: `None` when they agree,
    /// else the count and the first fact that differs, said (its crate, the fact, both values).
    fn differences_from(&self, made: &NamesWorld<'_>) -> Option<ListDiffers> {
        let world = &made.world;
        let mut tally = Tally::new();
        let packs = if made.has_open_packs() { blaze_world::crate_list::Packs::Compared } else { blaze_world::crate_list::Packs::Skipped };
        blaze_world::crate_list::each_difference(world, &self.list, packs, &mut |differs| {
            let krate = differs.at.and_then(|at| world.crates.get(at).map(|krate| (at, krate.input.name)));
            tally.note(krate, ListedFact::List(differs.fact), FactValue::of_shown(differs.list), FactValue::of_shown(differs.world));
        });
        for (at, krate) in world.crates.iter().enumerate() {
            if at >= self.list.len() {
                break;
            }
            let here = Some((at, krate.input.name));
            let subject = blaze_drive::key::crate_scope_name(&krate.input.key).subject;
            let listed_at = self.crate_at(subject);
            if listed_at != Some(at) {
                tally.note(here, ListedFact::ScopeRow, listed_at.map_or(FactValue::None, FactValue::At), FactValue::At(at));
            }
            let label = (krate.input.name, krate.side == blaze_world::Side::Macro);
            if self.crate_label(at) != label {
                let shown = |(name, macro_side): (&str, bool)| FactValue::Label { name: TextHead::of(name), macro_side };
                tally.note(here, ListedFact::Label, shown(self.crate_label(at)), shown(label));
            }
            if self.script_name_of(at) != made.script_name_of(at) {
                tally.note(here, ListedFact::ScriptPart, FactValue::of_part(self.script_name_of(at)), FactValue::of_part(made.script_name_of(at)));
            }
            if self.script_root(at) != made.script_root(at) {
                let shown = |root: Option<&str>| root.map_or(FactValue::None, |root| FactValue::Text(TextHead::of(root)));
                tally.note(here, ListedFact::ScriptRoot, shown(self.script_root(at)), shown(made.script_root(at)));
            }
            let module = made.script_module_of(at).map(|module| (module.subject, module.ran_as));
            let listed_module = self.script_module_of(at).map(|module| (module.subject, module.ran_as));
            if listed_module != module {
                tally.note(here, ListedFact::ScriptModule, FactValue::of_module(listed_module), FactValue::of_module(module));
            }
            if self.list.public(at) != made.crate_public[at] {
                tally.note(here, ListedFact::Public, FactValue::Flag(self.list.public(at)), FactValue::Flag(made.crate_public[at]));
            }
        }
        let runs = made.script_runs(made.heap);
        let listed_runs = self.script_runs(made.heap);
        if listed_runs.as_slice() != runs.as_slice() {
            tally.note(None, ListedFact::ScriptRuns, FactValue::Count(listed_runs.len()), FactValue::Count(runs.len()));
        }
        let mut each = |run: blaze_world::crate_list::Run<'_>| {
            let listed = self.script_run(ContentId(run.subject));
            let same = listed.map_or(false, |listed| {
                listed.unit == run.unit && listed.side == run.side && listed.name == run.name && listed.version == run.version && listed.producers().eq(run.producers.iter().copied())
            });
            if !same {
                tally.note(None, ListedFact::ScriptRun, listed.map_or(FactValue::None, |_| FactValue::Other), FactValue::Id(head8(&run.subject)));
            }
        };
        blaze_world::crate_list::ListFacts::runs(made, &mut each);
        let mut macros = with alloc = made.heap { crate::guarded::Scratch::new() };
        blaze_world::crate_list::ListFacts::macros(made, &mut |subject| {
            with alloc = made.heap { macros.push(subject); }
        });
        if !self.list.macros().eq(macros.iter().copied()) {
            tally.note(None, ListedFact::MacroSubjects, FactValue::Count(self.list.macros().count()), FactValue::Count(macros.len()));
        }
        tally.differs()
    }
}

/// The crate list's planners' facts (blaze-world crate_list.rs version 6), answered from the
/// world and the graph it was made from, by the one maker of the list ([`world`]): what the
/// names, scripts and units stages then plan from with no world made and no graph decoded
/// (end-state.md D157). [`Names::list_differences`] holds the list's answers equal to these.
impl blaze_world::crate_list::ListFacts for NamesWorld<'_> {
    fn script(&self, at: usize) -> Option<[u8; 33]> {
        self.script_name_of(at)
    }

    fn public(&self, at: usize) -> bool {
        self.crate_public[at]
    }

    fn module(&self, at: usize) -> Option<blaze_world::crate_list::Module<'_>> {
        let module = self.script_module_of(at)?;
        let root = self.script_root(at)?;
        Some(blaze_world::crate_list::Module { ran_as: module.ran_as.wire_byte(), subject: module.subject.0, root })
    }

    fn runs(&self, each: &mut dyn FnMut(blaze_world::crate_list::Run<'_>)) {
        let runs = self.script_runs(self.heap);
        let mut producers = with alloc = self.heap { crate::guarded::Scratch::new() };
        for (subject, script, side) in runs.iter() {
            producers.clear();
            // The plan's reads of the run (engine_scripts.rs `plan`): each `Script` run its
            // `links` closure reads, by the subject its side names.
            for (input, _, _) in blaze_proc_macro::script_unit::links_closure(self.graph, *script).iter() {
                if let Some(producer) = crate::scripts::name_of(self.graph, *input, *side, self.heap) {
                    with alloc = self.heap { producers.push(producer.subject.0); }
                }
            }
            let unit = &self.graph.units[script.index()];
            each(blaze_world::crate_list::Run { subject: subject.0, unit: script.0, side: *side, name: unit.name.as_str(), version: unit.version.as_str(), producers: &producers });
        }
    }

    fn macros(&self, each: &mut dyn FnMut([u8; 32])) {
        let mut subjects = with alloc = self.heap {
            let mut subjects = crate::guarded::Scratch::new();
            subjects.extend_from_iter(crate::macros::macro_subjects(self.graph).map(|subject| subject.0));
            subjects
        };
        subjects.sort_unstable();
        crate::guarded::dedup_sorted(&mut subjects);
        for subject in subjects.iter() {
            each(*subject);
        }
    }
}

/// Each checkout path package's lock entry, directory (anchor-relative), and kind, from the
/// layout the command read: the graph job's when it was made, else the members matched to the
/// lock; `None` when the members were not matched to a lock this command.
pub(crate) fn member_dirs<'l>(laid: Option<&'l crate::units::Laid<'_>>) -> Option<&'l [crate::graph::CheckoutDir]> {
    let laid = laid?;
    match (&laid.graph, &laid.parts) {
        (Some(graph), _) => Some(graph.member_dirs()),
        (None, Some(parts)) => Some(parts.member_dirs()),
        (None, None) => None,
    }
}

/// The names world of a command, made from the graph record `graph_record`; `members` is each
/// checkout path package's lock entry, directory (anchor-relative), and kind ([`member_dirs`]).
/// The world is made with its crate list (blaze-world crate_list.rs version 8, written from it:
/// [`Names::list`]), which the graph's record is sealed with (engine_units.rs `discover`).
pub(crate) fn world<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    graph_record: &[u8],
    lock: Option<&'f Lock<'static>>,
    members: Option<&[crate::graph::CheckoutDir]>,
    env: &FetchEnv<'_>,
) -> Result<Names<'f>, NamesError> {
    world_with_mapped(cx, root, graph_record, lock, members, &[], &[], env)
}

/// As [`world`], reusing fetched source records already mapped during unit-graph discovery
/// (`pre_mapped`, sorted by key) and pre-located git package directories (`pre_dirs`) so no
/// source pack is mapped or laid out a second time.
#[expect(clippy::too_many_arguments, reason = "world builder taking pre-mapped sources and git dirs from discovery")]
pub(crate) fn world_with_mapped<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    graph_record: &[u8],
    lock: Option<&'f Lock<'static>>,
    members: Option<&[crate::graph::CheckoutDir]>,
    pre_mapped: &[(ContentId, &'static [u8])],
    pre_dirs: &[(LockId, &str)],
    env: &FetchEnv<'_>,
) -> Result<Names<'f>, NamesError> {
    let lock = lock.ok_or(NamesError::NoLock)?;
    let members = members.ok_or(NamesError::NoMembers)?;
    let heap: Alloc<'static> = env.heap.alloc();
    let dirs = with alloc = heap {
        let mut dirs = crate::guarded::Scratch::with_capacity(members.len());
        dirs.extend_from_iter(members.iter().map(|entry| blaze_world::CheckoutPath { id: entry.id, dir: entry.dir.as_str(), kind: entry.kind }));
        dirs
    };
    let made = make_world(cx, root, graph_record, lock, &dirs, pre_mapped, pre_dirs, env, None)?;
    let list: &'static [u8] = {
        let _cx = cx.span("names: the crate list written");
        let list = blaze_world::crate_list::encode_with(&made.world, &made, heap).map_err(NamesError::List)?;
        // Keep the owner alongside the encoded bytes borrowed by Names, without copying the list.
        blaze_own::Box::leak_static(blaze_own::Box::new_in(list, heap)).as_slice()
    };
    let names = Names::of_list(list, None, heap)?;
    // THE ORACLE, under test (names.rs `differences_from`): every answer the planners take from
    // the list equals the world's, crate by crate, on every test world discovered. In a build it
    // is the by-need make that checks it ([`Names::made_or_make`]): the list just written from
    // this world is not checked against it again (rule 77).
    #[cfg(test)]
    {
        if let Some(differs) = names.differences_from(&made) {
            return Err(NamesError::ListDiffers(differs));
        }
    }
    names.world.get_or_init(|| made);
    Ok(names)
}

/// Places only checkout path packages from `paths`, without touching any fetched source record.
struct CheckoutOnly<'l, 'w> {
    paths: &'w [blaze_world::CheckoutPath<'w>],
    lock: &'l Lock<'w>,
    alloc: blaze_own::Bump<'w>,
}

impl<'w> blaze_world::Packages<'w> for CheckoutOnly<'_, 'w> {
    fn place(&mut self, package: LockId) -> Result<blaze_world::Place<'w>, WorldError<'w>> {
        match self.paths.iter().find(|entry| entry.id == package) {
            Some(blaze_world::CheckoutPath { dir, kind: blaze_world::PathKind::Member, .. }) => Ok(blaze_world::Place::Checkout { dir }),
            Some(blaze_world::CheckoutPath { dir, kind: blaze_world::PathKind::External, .. }) => Ok(blaze_world::Place::Path { dir }),
            None => Err(WorldError::PathNotPlaced { package: self.alloc.alloc_str(&self.lock.package(package).name) }),
        }
    }
}

#[derive(Clone, Copy)]
enum ScriptDigestIgnore {
    KeptAsWords,
}

impl bstd::error::Why for ScriptDigestIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::KeptAsWords => "kept-as-words: the digest error is formatted into NamesError::World and returned",
        }
    }
}

/// The names world made from the graph record `graph_record`, the lock and the checkout path
/// packages' directories, anchor-relative ([`world`], [`Names::made_or_make`]). When `stored_list`
/// is `Some`, builds lazily via `open_list_light` + `world_from_list` + `SyncLazyTrees` without
/// opening any toolchain or fetched package pack up front.
#[expect(clippy::too_many_arguments, reason = "world builder taking pre-mapped sources, git dirs, and optional lazy list")]
fn make_world<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    graph_record: &[u8],
    lock_whole: &'f Lock<'static>,
    members: &[blaze_world::CheckoutPath<'_>],
    pre_mapped: &[(ContentId, &'static [u8])],
    pre_dirs: &[(LockId, &str)],
    env: &FetchEnv<'_>,
    stored_list: Option<CrateList<'static>>,
) -> Result<NamesWorld<'f>, NamesError> {
    let lock: &'f Lock<'f> = lock_whole;
    let heap: Alloc<'static> = env.heap.alloc();
    let Some(home_root) = env.home_root() else { return Err(NamesError::NoHome) };
    let reader_owner = std::rc::Rc::new(Reader {
        cx: cx.until(cx.deadline()),
        root: root.read_only(),
        frame: Frame::with_reserve(NAMES_FRAME, bstd::mem::Tag::Other).map_err(|_| NamesError::Frame)?,
    });
    // SAFETY: moving the Rc never moves its allocation. No owner mutates the reader
    // or resets its frame. On error, later locals drop first and errors own their
    // diagnostics. On success the Rc drops last in NamesWorld. The erased lifetime
    // stays private: safe views reborrow self, proc directories and script inputs
    // are copied, and world_for_queue retains another strong owner for copied views.
    #[expect(unsafe_code, reason = "the world owns the pinned reader and bounds the lifetime of its views")]
    let reader: &'static Reader = unsafe { &*std::rc::Rc::as_ptr(&reader_owner) };
    let frame = &reader.frame;
    let frame_alloc: Alloc<'static> = frame.alloc(blaze_own::Erased::new(frame)).handle();
    let opened: &'static Opened = frame.alloc(Opened::default());
    let decoded = {
        let _cx = cx.span("names: the unit graph decoded");
        opened.graph_decodes.set(opened.graph_decodes.get().saturating_add(1));
        blaze_unit_graph::record::decode(graph_record, frame_alloc).map_err(NamesError::Graph)?
    };
    let decoded: &'static blaze_unit_graph::record::Decoded<'static> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(decoded, frame));
    let graph = &decoded.graph;
    let cx = &reader.cx;
    let mut shelf = {
        let _cx = cx.span("names: the toolchain's shelf opened");
        crate::toolchain::HomeShelf::open_ensured(cx, env, home_root, frame).map_err(NamesError::Shelf)?
    };
    let mut by_dir = blaze_run::guarded::GuardedVec::with_capacity_in(members.len(), heap);
    for entry in members.iter() {
        let package = lock.packages.get(entry.id.index()).ok_or_else(|| NamesError::World(
            std::format!("member package {} is outside the lockfile", entry.id.index())
        ))?;
        by_dir.push((entry.dir, package.name.as_str()));
    }
    by_dir.sort_unstable();
    if let Some(pair) = by_dir.windows(2).find(|pair| pair[0].0 == pair[1].0) {
        return Err(NamesError::SharedDirectory { first: String::from(pair[0].1), second: String::from(pair[1].1), dir: String::from(pair[0].0) });
    }
    drop(by_dir);
    // Keep lock order and the first directory for each id. Both joins are
    // dense by lock id, including when many units share the same package.
    let mut packages = blaze_scope::GuardedVec::from_iter_in(core::iter::repeat((false, None)).take(lock.packages.len()), frame_alloc);
    for unit in graph.units.iter() {
        let slot = packages.get_mut(unit.package.index()).ok_or_else(|| NamesError::World(
            std::format!("unit {} has package {} outside the lockfile", unit.name.as_str(), unit.package.index())
        ))?;
        slot.0 = true;
    }
    for entry in members.iter() {
        packages.get_mut(entry.id.index()).ok_or_else(|| NamesError::World(
            std::format!("member package {} is outside the lockfile", entry.id.index())
        ))?.1.get_or_insert(entry);
    }
    let mut paths = std::vec::Vec::with_capacity_in(members.len(), frame);
    for (at, (package, &(active, member))) in lock.packages.iter().zip(packages.iter()).enumerate() {
        let id = LockId(u32::try_from(at).map_err(|_| NamesError::World(
            std::format!("lockfile package index {at} exceeds u32")
        ))?);
        if !active || !matches!(package.source, LockSource::Path) {
            continue;
        }
        let Some(entry) = member else {
            let dependent = graph
                .units
                .iter()
                .find(|unit| unit.deps.iter().any(|dep| graph.units.get(dep.unit.index()).map_or(false, |unit| unit.package == id)))
                .map(|unit| String::from(unit.name.as_str()));
            return Err(NamesError::PathNotMember { package: String::from(package.name.as_str()), dependent });
        };
        let held: &'static str = frame.alloc_str(entry.dir);
        paths.push(blaze_world::CheckoutPath { id, dir: held, kind: entry.kind });
    }
    let paths: &'f [blaze_world::CheckoutPath<'static>] = paths.leak();
    let checkout: &'f ReadTree = frame.alloc(ReadTree(reader));
    let bump: blaze_own::Bump<'static> = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let world_err = |e: WorldError<'_>| -> NamesError {
        let words = blaze_own::text::format(frame, core::format_args!("{e}"));
        match e {
            WorldError::Toolchain(_) => NamesError::Toolchain(String::from(words.as_str())),
            WorldError::Source(_) | WorldError::PathNotPlaced { .. } | WorldError::BlazeEditionBuildScript { .. }
            | WorldError::BlazeEditionProcMacro { .. } | WorldError::Units(_) | WorldError::ToolchainCrateNotOpened { .. }
            | WorldError::ToolchainRoot { .. } | WorldError::Cycle { .. } | WorldError::NoTarget { .. }
            | WorldError::NoStdScriptCfg { .. } | WorldError::NoToolchainCrate { .. } | WorldError::ToolchainEdition { .. }
            | WorldError::ToolchainDependencyNotKept { .. } | WorldError::ToolchainCycle { .. } | WorldError::Pack { .. }
            | WorldError::SourceRecord { .. } | WorldError::Correction { .. } | WorldError::MemberDir { .. }
            | WorldError::RepoDir { .. } | WorldError::Env(_) | WorldError::ScriptClash { .. } => NamesError::World(String::from(words.as_str())),
        }
    };
    let (world, placed, lazy_trees) = if let Some(stored) = stored_list {
        let mut packages = CheckoutOnly { paths, lock: lock_whole, alloc: bump };
        let listed = {
            let _cx = cx.span("names: the crate list and toolchain manifest opened (lazy)");
            blaze_world::open_list_light(&mut shelf, env.toolchain, env.target.as_str(), graph, lock, &mut packages, bump).map_err(&world_err)?
        };
        let listed: &'f Listed<'f, crate::toolchain::Held<'static>> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(listed, frame));
        let world = {
            let _cx = cx.span("names: the world built from crate list (lazy)");
            blaze_world::world_from_list(graph, lock, listed, &stored, &mut packages, checkout, bump).map_err(&world_err)?
        };
        let lazy_trees = crate::body_types::SyncLazyTrees::new_in_heap(Some(home_root), env.heap, stored).map_err(|why| NamesError::World(String::from(why)))?;
        (world, blaze_run::guarded::GuardedVec::new_in(heap), Some(lazy_trees))
    } else {
        let mut sources = {
            let _cx = cx.span("names: the lock's fetch plan and the sources store opened");
            StoreSources::new(lock_whole, Folder::of(reader, env, opened, pre_mapped)?, PackView::open_source_put, frame_alloc)
                .map_err(|e| NamesError::Sources(std::format!("{e}")))?
        };
        for &(id, dir) in pre_dirs {
            sources.seed_dir(id, dir);
        }
        let mut fetched = Fetched { store: &mut sources, paths, lock: lock_whole, alloc: bump };
        let mut packages = blaze_cli_core::proc_callers::Placing::new(&mut fetched, heap);
        let listed = {
            let _cx = cx.span("names: the crate list and the toolchain's packs opened");
            blaze_world::open_list(&mut shelf, env.toolchain, env.target.as_str(), graph, lock, &mut packages, bump).map_err(&world_err)?
        };
        let listed: &'f Listed<'f, crate::toolchain::Held<'static>> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(listed, frame));
        let world = {
            let _cx = cx.span("names: the packages placed and the world made");
            blaze_world::world(graph, lock, listed, &mut packages, checkout, bump).map_err(&world_err)?
        };
        (world, packages.finish().into_places(), None)
    };
    let span_cx = cx.span("names: the world's public crates and scripts");
    let crate_public = with alloc = heap {
        let mut flags = crate::guarded::Scratch::with_capacity(world.crates.len());
        for (row, krate) in world.crates.iter().enumerate() {
            let public = match krate.origin {
                blaze_world::Origin::Toolchain(_) => true,
                blaze_world::Origin::Unit(id) => {
                    let unit = graph.units.get(id.index()).ok_or(NamesError::ListFact { row, what: "unit id out of range" })?;
                    let package = lock.packages.get(unit.package.index()).ok_or(NamesError::ListFact { row, what: "lock package id out of range" })?;
                    matches!(package.source, LockSource::Registry { .. })
                        && matches!(package.checksum, blaze_manifest::lock::Checksum::Sha256(_))
                }
            };
            flags.push(public);
        }
        flags
    };
    let mut scripts = std::vec::Vec::new_in(Global);
    for (at, krate) in world.crates.iter().enumerate() {
        if let blaze_world::Script::Read { subject } = krate.script {
            scripts.push((at, Name::new(Kind::Script, subject)));
        }
    }
    let mut script_roots = std::vec::Vec::new_in(Global);
    let mut script_modules = std::vec::Vec::new_in(Global);
    let mut placements = std::vec::Vec::new_in(Global);
    let script_scratch = Frame::new(bstd::mem::Tag::Other).map_err(|_| NamesError::Frame)?;
    let mut io_scratch = Frame::new(bstd::mem::Tag::Other).map_err(|_| NamesError::Frame)?;
    let script_alloc = blaze_own::Erased::new(&script_scratch);
    let mut pkg_files_cache = blaze_scope::GuardedVec::from_iter_in(core::iter::repeat(None).take(lock.packages.len()), script_alloc.handle());
    collect_dedup_script_units(
        script_units(world.crates.iter().map(|krate| krate.origin), |unit| {
            graph.units.get(unit.index()).and_then(|u| u.build_script)
        }),
        graph.units.len(),
        &script_scratch,
        |script_id| -> Result<ComputedScript, NamesError> {
            let ran_as = crate::scripts::placement(Some(home_root), graph, script_id, heap);
            let Some(script) = graph.units.get(script_id.index()) else {
                return Err(NamesError::ListFact { row: script_id.index(), what: "build-script unit id out of range" });
            };
            let features: &'static [&'static str] = {
                let io_alloc = blaze_own::Erased::new(&io_scratch);
                let feat_buf = blaze_scope::GuardedVec::from_iter_in(script.features.iter().map(|feature| feature.as_str()), io_alloc.handle());
                frame.alloc_slice_copy(feat_buf.as_slice())
            };
            io_scratch.reset();
            let files = match paths.iter().find(|p| p.id == script.package) {
                Some(p) => match crate::macro_files::script_files_digest_in_dir(
                    &span_cx,
                    &reader.root,
                    p.dir,
                    script.root.as_str(),
                    frame,
                    &io_scratch,
                ) {
                    Ok(digest) => Some(digest),
                    Err(error) => {
                        let msg = std::format!("reading build script files of {}: {error}", script.name.as_str());
                        bstd::error::ignored(error, ScriptDigestIgnore::KeptAsWords);
                        return Err(NamesError::World(msg));
                    }
                },
                None => match crate::native_module_compile::fetched_script_digest(lock, script) {
                    Ok(pin) => Some(&*frame.alloc_str(pin.as_str())),
                    Err(error) => {
                        let msg = std::format!("pinning build script of {}: {error}", script.name.as_str());
                        bstd::error::ignored(error, ScriptDigestIgnore::KeptAsWords);
                        return Err(NamesError::World(msg));
                    }
                },
            };
            io_scratch.reset();
            let deps = match blaze_proc_macro::script_unit::script_deps_digest_with(
                graph,
                None,
                lock,
                script_id,
                |dep_pkg| {
                    let slot = pkg_files_cache.get_mut(dep_pkg.index())
                        .ok_or_else(|| CliError::Text { what: "build dependency outside the lock" })?;
                    if let Some(hex) = *slot {
                        return Ok(hex);
                    }
                    let member = members.iter().find(|p| p.id == dep_pkg)
                        .ok_or_else(|| CliError::Text { what: "no checkout directory for path build dependency" })?;
                    let digest = crate::macro_files::package_files_digest_in_dir(&span_cx, &reader.root, member.dir, &script_scratch, &io_scratch)?;
                    io_scratch.reset();
                    *slot = Some(digest);
                    Ok::<_, CliError>(digest)
                },
                &script_scratch,
            ) {
                Ok(opt) => opt.map(|hex| &*frame.alloc_str(hex.as_str())),
                Err(error) => {
                    let msg = std::format!("build dependencies of {}: {error}", script.name.as_str());
                    bstd::error::ignored(error, ScriptDigestIgnore::KeptAsWords);
                    return Err(NamesError::World(msg));
                }
            };
            // The subject is the graph's facts alone (it is in the crate list, under the graph's
            // key); `files` and `deps` are the lookup's own, keyed by its source (rule 21,
            // script_modules.rs `subject`, `part_source`).
            let subject = crate::script_modules::subject(ran_as, script.name.as_str(), script.version.as_str(), features);
            // THE CONTROL (rule 23): the subject as it was before subject 5, holding the files
            // digests (tests/engine_ready_edit_tests.rs `a_build_dependency_edit_*`).
            #[cfg(test)]
            let subject = match SUBJECT_PLANT.with(core::cell::Cell::get) {
                SubjectPlant::Built => subject,
                SubjectPlant::WithFiles => {
                    let mut hasher = blaze_ids::Hasher::new("blaze-cli test: the build-script module subject 4, planted");
                    hasher.update(&subject.0);
                    for digest in [files, deps] {
                        hasher.update(&[u8::from(digest.is_some())]);
                        hasher.update(digest.unwrap_or_default().as_bytes());
                    }
                    hasher.finish()
                }
            };
            Ok(ComputedScript {
                ran_as,
                subject,
                root: script.root.as_str(),
                package: script.name.as_str(),
                version: script.version.as_str(),
                features,
                files,
                deps,
            })
        },
        |at, script_id, computed| {
            placements.push((at, computed.ran_as));
            script_roots.push((at, computed.root));
            script_modules.push(crate::script_modules::ScriptModule {
                subject: computed.subject,
                crate_at: at,
                script_unit: script_id,
                ran_as: computed.ran_as,
                package: computed.package,
                version: computed.version,
                features: computed.features,
                files: computed.files,
                deps: computed.deps,
            });
        },
    )?;
    script_modules.sort_unstable_by_key(|module| (module.subject, module.crate_at));
    for (at, _) in scripts.iter() {
        if placements.binary_search_by_key(at, |(krate, _)| *krate).is_err() {
            return Err(NamesError::World(std::format!(
                "the crate `{}` reads a build script's run, and no unit of it has a build script (ruling D115 (3))",
                world.crates[*at].input.name
            )));
        }
    }
    // Decommit any over-committed span tail pages past the cursor in `NAMES_FRAME` while keeping
    // all live world allocations intact for the remainder of the command.
    frame.trim_tail();
    Ok(NamesWorld { world, crate_public, heap, scripts, script_roots, script_modules, graph, placed, lazy_trees, opened, reader: reader_owner })
}

#[derive(Clone, Copy)]
struct ComputedScript {
    ran_as: crate::scripts::RanAs,
    subject: ContentId,
    root: &'static str,
    package: &'static str,
    version: &'static str,
    features: &'static [&'static str],
    files: Option<&'static str>,
    deps: Option<&'static str>,
}

/// Collects `(subject, build_script_unit, side)` for every directly-read script run plus every
/// transitive `links_closure` producer script on the reader's `Side` (Issue #2894), sorted by
/// `(subject, script)` and deduplicated by `subject`.
fn collect_script_runs_with_links<'s>(
    graph: &blaze_unit_graph::UnitGraph<'_>,
    initial: impl IntoIterator<Item = (ContentId, blaze_unit_graph::UnitId, blaze_world::Side)>,
    heap: Alloc<'_>,
    alloc: Alloc<'s>,
) -> crate::guarded::Scratch<'s, (ContentId, blaze_unit_graph::UnitId, blaze_world::Side)> {
    with alloc = alloc {
        let mut runs = crate::guarded::Scratch::new();
        for (subject, script, side) in initial {
            runs.push((subject, script, side));
            for (input, _, _) in blaze_proc_macro::script_unit::links_closure(graph, script).iter() {
                if let Some(producer) = crate::scripts::name_of(graph, *input, side, heap) {
                    runs.push((producer.subject, *input, side));
                }
            }
        }
        runs.sort_unstable_by_key(|(subject, script, _)| (*subject, *script));
        crate::guarded::dedup_sorted_by_key(&mut runs, |(subject, _, _)| *subject);
        runs
    }
}

/// Deterministic crate-key surrogate for a transitive `links_closure` producer `RunRow` that has
/// no direct crate row in `world.crates` on its `Side` (Rule 21, Issue #2894).
fn links_producer_run_key(run: &blaze_world::crate_list::RunRow<'_>) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new("blaze-cli links producer script key 1");
    hasher.update(&run.subject);
    hasher.update(&run.unit.to_le_bytes());
    hasher.update(&[match run.side {
        blaze_world::Side::Target => 0,
        blaze_world::Side::Macro => 1,
    }]);
    for field in [run.name, run.version] {
        hasher.update(&(field.len().widen_to::<u64>()).to_le_bytes());
        hasher.update(field.as_bytes());
    }
    for producer in run.producers() {
        hasher.update(&producer);
    }
    hasher.finish()
}

/// Evaluates `compute(script_id)` at most once per unique `script_id` across all crate targets
/// (`lib`, `bin`, `tests/*`, `benches/*`) that share that build-script unit, delivering each
/// `(crate_at, script_id, computed)` to `emit`.
fn collect_dedup_script_units<T: Copy, E>(
    entries: impl IntoIterator<Item = (usize, blaze_unit_graph::UnitId)>,
    unit_count: usize,
    scratch: &Frame,
    mut compute: impl FnMut(blaze_unit_graph::UnitId) -> Result<T, E>,
    mut emit: impl FnMut(usize, blaze_unit_graph::UnitId, T),
) -> Result<(), E> {
    let erased = blaze_own::Erased::new(scratch);
    let mut cache = blaze_scope::GuardedVec::from_iter_in(core::iter::repeat(None).take(unit_count), erased.handle());
    for (at, script_id) in entries {
        let value = match cache.get_mut(script_id.index()) {
            Some(slot) => match *slot {
                Some(cached) => cached,
                None => {
                    let computed = compute(script_id)?;
                    *slot = Some(computed);
                    computed
                }
            },
            None => compute(script_id)?,
        };
        emit(at, script_id, value);
    }
    Ok(())
}

/// Each crate (by world index, in order) made from a unit with a build script, with that
/// build-script unit: `origins` is each crate's [`blaze_world::Origin`] in world order and
/// `build_script` a unit's build-script unit.
///
/// Taken from the crates, never from `World::crate_of_unit`: that map holds only the target
/// side, so a macro-side copy (a member proc macro's dependency, ruling D115 (2)) that reads
/// its side's run had no placement and the world was refused as "no unit of it has a build
/// script" (tempo, 2026-11-16: `icu_properties_data`, reached from a member proc macro).
pub(crate) fn script_units<'a>(
    origins: impl Iterator<Item = blaze_world::Origin> + 'a,
    build_script: impl Fn(blaze_unit_graph::UnitId) -> Option<blaze_unit_graph::UnitId> + 'a,
) -> impl Iterator<Item = (usize, blaze_unit_graph::UnitId)> + 'a {
    origins.enumerate().filter_map(move |(at, origin)| match origin {
        blaze_world::Origin::Unit(unit) => build_script(unit).map(|script| (at, script)),
        blaze_world::Origin::Toolchain(_) => None,
    })
}

/// Tells `store` the world's public crates (the toolchain's and checksummed registry
/// archives'), whose records hold nothing of a project when every name they read is public
/// too: they go to the machine store (remote-read.md, "One chain of stores"). Called wherever
/// a world is made.
pub(crate) fn tell_public(store: &mut dyn Store<'_>, names: &Names<'_>) {
    store.public_crates(&names.public);
    // The toolchain's of them: their records (`CrateScope` and `ImplBucket`) are kept under the
    // toolchain's root (the list's `TOOLCHAIN` flag).
    let list = &names.list;
    let mut toolchain = std::vec::Vec::with_capacity_in(list.len().saturating_mul(2), Global);
    for r in (0..list.len()).filter(|r| CrateGraph::toolchain(list, *r)) {
        let key = list.key(r);
        toolchain.push(blaze_drive::key::crate_scope_name(&key).subject);
        toolchain.push(blaze_ladder::front2::buckets::impl_tables_name(key).subject);
    }
    store.toolchain_crates(&toolchain);
}

/// The `CrateScope` task source for crate `key`: mixes a proc-macro tag byte under `SOURCE_DOMAIN`
/// so proc-macro crates automatically inherit every future `SOURCE_DOMAIN` bump while invalidating
/// pre-fix cached proc-macro `CrateScope` records computed before `JobTexts::proc_exports` was wired
/// (without churning non-proc-macro crates).
pub(crate) fn crate_scope_source(key: blaze_id::CrateItemKey, proc_macro: bool) -> ContentId {
    if proc_macro {
        let mut tagged = [0u8; 33];
        tagged[..32].copy_from_slice(&key.0.0);
        tagged[32] = 1;
        ContentId::of(SOURCE_DOMAIN, &tagged)
    } else {
        ContentId::of(SOURCE_DOMAIN, &key.0.0)
    }
}

/// Rule 21: folds [`UnsafePolicy`] into the `CrateScope` source key for non-blessed crates so
/// toggling `--allow-unsafe` never reuses a cached scope verdict from the opposite policy, while
/// leaving blessed platform crates and `UnsafePolicy::Allow` byte-identical to [`crate_scope_source`].
pub(crate) fn crate_scope_source_with_policy(
    key: blaze_id::CrateItemKey,
    proc_macro: bool,
    policy: UnsafePolicy,
    is_blessed: bool,
) -> ContentId {
    if policy.forbids_non_blessed() && !is_blessed {
        let mut tagged = [0u8; 34];
        tagged[..32].copy_from_slice(&key.0.0);
        tagged[32] = u8::from(proc_macro);
        tagged[33] = policy.tag();
        ContentId::of(SOURCE_DOMAIN, &tagged)
    } else {
        crate_scope_source(key, proc_macro)
    }
}

/// The `CrateScope` parts the graph's record names: one per crate of the world, by subject,
/// its source the same key's digest. Owed (drive.md): every part runs, so a
/// `#![no_core]` workspace still resolves all 15 toolchain crates cold; a `Need` locates its
/// name among its home's parts, so a toolchain crate cannot simply be left out here: the
/// drive needs a part that is located but run only when wanted.
pub(crate) fn parts(names: &Names<'_>) -> std::vec::Vec<(Name, ContentId), Global> {
    let list = &names.list;
    let policy = names.unsafe_policy;
    let mut parts = std::vec::Vec::with_capacity(list.len());
    for r in 0..list.len() {
        let key = list.key(r);
        let is_blessed = is_blessed_platform_crate(CrateGraph::name(list, r), CrateGraph::toolchain(list, r));
        let source = crate_scope_source_with_policy(key, CrateGraph::proc_macro(list, r), policy, is_blessed);
        parts.push((blaze_drive::key::crate_scope_name(&key), source));
    }
    parts.sort_unstable_by_key(|(name, _)| name.subject);
    parts.dedup_by_key(|(name, _)| name.subject);
    parts
}

/// The surface name of a checkout file.
/// The name a file the resolver read is listed by: the slot `a/x.rs` for `a/x/mod.rs` found
/// through `mod x;`, else the path itself. A `mod.rs` file is a slot's exactly when the
/// resolve also looked at that slot (`probed`): `mod x;` looks at `a/x.rs` before
/// `a/x/mod.rs`, while a crate root (`[lib] path = "mod.rs"`) and a `#[path]` naming a `mod.rs`
/// file are opened by their own path and listed by it (units.rs, work.rs `module_file`).
/// (Before 2026-11-16 every `mod.rs` was mapped: `hir-ty-codegen`'s root, `crates/
/// hir-ty-codegen/mod.rs`, was asked for as `crates/hir-ty-codegen.rs`, which nothing lists.)
/// Owed: the texts interface saying how it reached a file, so this is told, not inferred; a
/// resolver that looked at `x/mod.rs` first would end in `Unlisted`, by name, never quietly.
fn slot_of(path: String, probed: impl Fn(&str) -> bool) -> String {
    match crate::sweep::module_slot_stem(&path) {
        Some(stem) => {
            let mut slot = String::with_capacity(stem.len() + 3);
            slot.push_str(stem);
            slot.push_str(".rs");
            if probed(&slot) { slot } else { path }
        }
        None => path,
    }
}

#[cfg(test)]
mod script_units_tests;

#[test]
fn names_reader_respects_virtual_files_and_absence() {
    use crate::source_tree::{ActiveSourceTreeGuard, SourceTree};
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use std::sync::Arc;

    let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
    let root = io.need_fs().unwrap_or_else(|e| panic!("fs: {e:?}")).root();
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap_or_else(|e| panic!("context: {e:?}"));
    let at = Path::new("lib.rs").unwrap_or_else(|e| panic!("path: {e:?}"));
    root.publish(&cx, &at, Content::bytes(b"disk"), Durable::No).unwrap_or_else(|e| panic!("disk file: {e:?}"));
    let reader = Reader { cx, root: root.read_only(), frame: Frame::new(bstd::mem::Tag::Nameres).unwrap_or_else(|e| panic!("frame: {e:?}")) };
    assert_eq!(reader.read("lib.rs"), Some(b"disk".as_slice()));
    let tree = Arc::new(SourceTree::new_virtual(blaze_own::testing::heap()));
    let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));
    assert_eq!(reader.read("lib.rs"), None);
    tree.apply_workspace_edit("lib.rs", b"fn live() {}", None).unwrap_or_else(|e| panic!("virtual file: {e:?}"));
    assert_eq!(reader.read("lib.rs"), Some(b"fn live() {}".as_slice()));
    assert_eq!(reader.read("./lib.rs"), None);
}

#[cfg(test)]
mod unresolved_tests {
    use blaze_report::frame::words::{Area, say, wording};
    use blaze_surface::{AmbiguityKind, PathKind, Unresolved};

    fn expect(why: Unresolved, kind: PathKind, segments: &[&str], segment: usize, expected_code: &str, expected: &str) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut message = std::vec::Vec::new_in(alloc);
        super::unresolved_args(&mut message, why, kind, segments, segment);
        let args: std::vec::Vec<_> = core::str::from_utf8(&message).unwrap_or_else(|e| panic!("diagnostic text: {e:?}")).split('\x1f').collect();
        let mut headline = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
        let mut label = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
        let code = with alloc = alloc {
            say(Area::Cli, super::rule_of(why), &args, &mut headline.0, &mut label.0)
        }.unwrap_or_else(|e| panic!("unresolved wording: {e:?}"));
        assert_eq!(code, expected_code);
        assert_eq!(headline.as_str(), expected);
    }

    #[test]
    fn missing_binding() {
        expect(Unresolved::NotFound, PathKind::Plain, &["gone"], 0, "unresolved", "no `gone` in this scope");
        expect(Unresolved::NotFound, PathKind::Crate, &["m", "gone"], 1, "unresolved", "no `gone` in `crate::m`");
    }

    #[test]
    fn private_binding() {
        expect(Unresolved::Private, PathKind::Crate, &["hidden", "f"], 0, "unresolved-private", "`crate::hidden` is private in this scope");
    }

    #[test]
    fn non_module_segment() {
        expect(Unresolved::NotAModule, PathKind::Plain, &["m", "f", "item"], 1, "unresolved-not-a-module", "`m::f` is neither a module nor an enum");
    }

    #[test]
    fn super_above_root() {
        expect(Unresolved::NoParent, PathKind::Super(2), &["f"], 0, "unresolved-super-above-root", "`super` goes above the crate root in `super::super::f`");
    }

    #[test]
    fn dollar_crate_without_dependency() {
        let kind = PathKind::DollarCrate(blaze_id::CrateItemKey(super::ContentId([1; 32])));
        expect(Unresolved::NoCrate, kind, &["f"], 0, "unresolved-dollar-crate", "the crate named by `$crate` in `$crate::f` is not a dependency");
    }

    #[test]
    fn ambiguous_binding() {
        expect(Unresolved::Ambiguous(AmbiguityKind::GlobVsGlob), PathKind::SelfMod, &["f"], 0, "unresolved-ambiguous", "`self::f` is ambiguous (glob vs glob)");
    }

    #[test]
    fn wrong_macro_kind() {
        expect(Unresolved::WrongMacroKind, PathKind::Abs, &["macros", "make"], 1, "unresolved-wrong-macro-kind", "`::macros::make` names a different kind of macro than this call requires");
    }

    #[test]
    fn derive_after_attribute_macro() {
        expect(
            Unresolved::DeriveAfterAttrMacro,
            PathKind::Plain,
            &["reth_codecs", "add_arbitrary_tests"],
            1,
            "unresolved-derive-after-attribute",
            "attribute macro `reth_codecs::add_arbitrary_tests` was refused because a `#[derive]` is written after it on the same item",
        );
    }

    #[test]
    fn each_reason_has_a_distinct_rule_with_its_argument_count() {
        // A new variant breaks the exhaustive match in rule_of. Add its case here with its rule.
        const REASONS: [Unresolved; 8] = [
            Unresolved::NotFound,
            Unresolved::Private,
            Unresolved::Ambiguous(AmbiguityKind::GlobVsGlob),
            Unresolved::NotAModule,
            Unresolved::NoParent,
            Unresolved::NoCrate,
            Unresolved::WrongMacroKind,
            Unresolved::DeriveAfterAttrMacro,
        ];
        let rules = REASONS.map(super::rule_of);
        let mut message = std::vec::Vec::new_in(blaze_own::testing::heap().alloc());
        for (i, why) in REASONS.into_iter().enumerate() {
            let rule = rules[i];
            assert!(!rules[..i].contains(&rule), "{why:?} repeats rule {rule}");
            assert!(super::placed(rule), "{why:?} must be placed at its item");
            let row = wording(Area::Cli, rule).unwrap_or_else(|| panic!("each unresolved reason has a wording row"));
            message.clear();
            super::unresolved_args(&mut message, why, PathKind::Plain, &["f"], 0);
            assert_eq!(message.split(|b| *b == 0x1F).count(), usize::from(row.args), "{why:?}");
        }
    }
    #[test]
    fn parallel_scope_record_is_byte_identical_to_serial() {
        use blaze_id::CrateItemKey;
        use blaze_mem::{Frame, Root, RootOpts, Tag};
        use blaze_own::{Erased, SharedAlloc};
        use blaze_scope::crate_scope::resolve_crate_verified_with;
        use blaze_scope::graph::Sysroot;
        use blaze_scope::prepares::Prepares;
        use blaze_scope::resolve::{CrateInput, ResolveOpts, SourceTexts};
        use blaze_scope::task::Serial;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct MapSources<'a>(&'a [(&'a str, &'a str)]);

        impl<'a> SourceTexts<'a> for MapSources<'a> {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                self.0.iter().find(|(p, _)| *p == path).map(|(_, t)| *t)
            }
        }

        let files: &[(&str, &str)] = &[
            (
                "/pkg/src/lib.rs",
                "#![no_core]\npub mod alpha;\npub mod beta;\nmacro_rules! make_ty { ($n:ident) => { pub struct $n(pub u32); }; }\nmake_ty!(GenA);\nmake_ty!(GenB);\nmake_ty!(GenC);\nmake_ty!(GenD);\n#[test] fn unit_check() {}\npub fn root_fn() -> alpha::Alpha { alpha::Alpha }\n",
            ),
            ("/pkg/src/alpha.rs", "pub struct Alpha;\npub enum Choice { One, Two }\n"),
            ("/pkg/src/beta.rs", "use crate::alpha::Alpha;\npub fn use_alpha(_: Alpha) {}\n"),
        ];
        let sources = MapSources(files);
        let input = CrateInput {
            name: "par_scope_record_demo",
            key: CrateItemKey(super::ContentId::of("scope_record par test", b"demo")),
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/pkg/src/lib.rs",
            shown_from: "/pkg",
            features: &[],
            deps: &[],
            cfg: &[("test", None)],
            script: None,
        };
        let kept_static = blaze_own::testing::heap().shared();

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(73, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).unwrap_or_else(|e| panic!("root context: {e:?}"));
        let solve_frame = Frame::new(Tag::Nameres).unwrap_or_else(|e| panic!("solve frame: {e:?}"));
        let erased = Erased::new(&solve_frame);
        let bump = erased.bump();
        let prepares = Prepares::new_in(bump);
        let done = resolve_crate_verified_with(
            &input,
            &[],
            Sysroot::default(),
            &sources,
            0,
            &Serial,
            prepares,
            ResolveOpts { write_inner: false, ..ResolveOpts::default() },
            bump,
        )
        .unwrap_or_else(|e| panic!("resolve crate: {e:?}"));
        let waits = blaze_scope::waits_on::WaitsOn::of(done.names, &[], bump.alloc());

        let run_once = |w: u32, force_par: bool| {
            let scratch = Frame::with_reserve(64 << 20, Tag::Expand).unwrap_or_else(|e| panic!("scratch: {e:?}"));
            let solve_scratch = Frame::with_reserve(64 << 20, Tag::Nameres).unwrap_or_else(|e| panic!("solve scratch: {e:?}"));
            let metered = super::metered::Metered::new(&solve_frame, scratch, solve_scratch, super::metered::CallScratch::Reset);
            super::scope_record_mode(
                &cx,
                core::num::NonZeroU32::new(w).unwrap_or_else(|| panic!("non-zero workers")),
                &done,
                input.name,
                true,
                true,
                &waits,
                &metered,
                kept_static,
                force_par,
            )
            .unwrap_or_else(|e| panic!("scope_record: {e:?}"))
        };

        let serial = run_once(1, false);
        let parallel = run_once(4, true);

        assert_eq!(parallel.payload.as_slice(), serial.payload.as_slice(), "parallel scope_record payload must be byte-identical to serial");
        assert_eq!(parallel.names_out, serial.names_out, "names_out digest must match");
        assert_eq!(parallel.items_out, serial.items_out, "items_out digest must match");
        assert_eq!(parallel.expansions_out, serial.expansions_out, "expansions_out digest must match");
        assert_eq!(parallel.unresolved, serial.unresolved, "unresolved count must match");
        assert_eq!(parallel.tests_refused, serial.tests_refused, "tests_refused must match");
        assert_eq!(parallel.findings.len(), serial.findings.len(), "findings count must match");
        assert_eq!(parallel.test_marks.len(), serial.test_marks.len(), "test_marks count must match");
        assert_eq!(parallel.expansions.calls, serial.expansions.calls, "expansion call count must match");
        assert_eq!(parallel.expansions.records.len(), serial.expansions.records.len(), "expansion record count must match");
        for ((pk, pb), (sk, sb)) in parallel.expansions.records.iter().zip(serial.expansions.records.iter()) {
            assert_eq!(pk, sk, "expansion record key order must match");
            assert_eq!(pb.as_slice(), sb.as_slice(), "expansion record bytes must match");
        }
    }

    #[test]
    fn large_crate_parallel_scope_record_matches_serial() {
        use core::fmt::Write as _;
        use blaze_id::CrateItemKey;
        use blaze_mem::{Frame, Tag};
        use blaze_own::Erased;
        use blaze_scope::crate_scope::resolve_crate_verified_with;
        use blaze_scope::graph::Sysroot;
        use blaze_scope::prepares::Prepares;
        use blaze_scope::resolve::{CrateInput, ResolveOpts, SourceTexts};
        use blaze_scope::task::Serial;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct OwnedSources<'a>(&'a [(&'a str, &'a str)]);

        impl<'a> SourceTexts<'a> for OwnedSources<'a> {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                self.0.iter().find(|(p, _)| *p == path).map(|(_, t)| *t)
            }
        }

        let mut lib = std::string::String::with_capacity(128 << 10);
        lib.push_str("#![no_core]\npub trait Builder { fn build(self) -> u32; }\n");
        for i in 0..200usize {
            let _ = writeln!(lib, "pub struct Op{i}(pub u32);");
            let _ = writeln!(lib, "impl Op{i} {{");
            for m in 0..8usize {
                let _ = writeln!(lib, "    pub fn set_{m}(self, v: u32) -> Self {{ Self(v) }}");
            }
            lib.push_str("}\n");
            let _ = writeln!(lib, "impl Builder for Op{i} {{ fn build(self) -> u32 {{ self.0 }} }}");
        }
        for e in 0..60usize {
            let _ = writeln!(lib, "pub enum Mode{e} {{ A, B, C, D }}");
        }
        let files = [("/pkg/src/lib.rs", lib.as_str())];
        let sources = OwnedSources(&files);
        let input = CrateInput {
            name: "large_par_scope_demo",
            key: CrateItemKey(super::ContentId::of("large scope_record par test", b"demo")),
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/pkg/src/lib.rs",
            shown_from: "/pkg",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let kept_static = blaze_own::testing::heap().shared();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(79, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).unwrap_or_else(|e| panic!("root context: {e:?}"));
        let solve_frame = Frame::new(Tag::Nameres).unwrap_or_else(|e| panic!("solve frame: {e:?}"));
        let erased = Erased::new(&solve_frame);
        let bump = erased.bump();
        let prepares = Prepares::new_in(bump);
        let done = resolve_crate_verified_with(
            &input,
            &[],
            Sysroot::default(),
            &sources,
            0,
            &Serial,
            prepares,
            ResolveOpts { write_inner: false, ..ResolveOpts::default() },
            bump,
        )
        .unwrap_or_else(|e| panic!("resolve large crate: {e:?}"));
        let waits = blaze_scope::waits_on::WaitsOn::of(done.names, &[], bump.alloc());

        // Causal control (rule 23): a tight worker scratch cap below this crate's Section 3
        // (`items`) bump need fails cleanly via `panics-fail-one-job` (reproducing the former cap
        // failure), while the raised `CALL_SCRATCH` cap succeeds and matches the serial path.
        let Ok(tight_err) = crate::work::unwinding(|| {
            let scratch = Frame::with_reserve(64 << 20, Tag::Expand).unwrap_or_else(|e| panic!("scratch: {e:?}"));
            let solve_scratch = Frame::with_reserve(64 << 20, Tag::Nameres).unwrap_or_else(|e| panic!("solve scratch: {e:?}"));
            let metered = super::metered::Metered::new(&solve_frame, scratch, solve_scratch, super::metered::CallScratch::Reset);
            super::scope_record_with_scratch(
                &cx,
                core::num::NonZeroU32::new(4).unwrap_or_else(|| panic!("non-zero workers")),
                &done,
                input.name,
                false,
                false,
                &waits,
                &metered,
                kept_static,
                true,
                256 << 10,
            )
        }) else {
            panic!("worker scratch refusal must fail only the worker job, not unwind the caller");
        };
        let err = tight_err.err().unwrap_or_else(|| panic!("256 KiB worker scratch must refuse this crate's large section encode"));
        assert!(
            err.section == "items" || err.section == "names",
            "expected items or names section refusal under tight worker scratch, got `{}`: {}",
            err.section,
            err.why
        );
        assert!(
            err.why.contains("refused") || err.why.contains("panicked"),
            "expected frame refusal diagnostic, got: {}",
            err.why
        );

        for has_surface in [false, true] {
            let run_once = |w: u32, force_par: bool| {
                let scratch = Frame::with_reserve(64 << 20, Tag::Expand).unwrap_or_else(|e| panic!("scratch: {e:?}"));
                let solve_scratch = Frame::with_reserve(64 << 20, Tag::Nameres).unwrap_or_else(|e| panic!("solve scratch: {e:?}"));
                let metered = super::metered::Metered::new(&solve_frame, scratch, solve_scratch, super::metered::CallScratch::Reset);
                super::scope_record_mode(
                    &cx,
                    core::num::NonZeroU32::new(w).unwrap_or_else(|| panic!("non-zero workers")),
                    &done,
                    input.name,
                    has_surface,
                    has_surface,
                    &waits,
                    &metered,
                    kept_static,
                    force_par,
                )
                .unwrap_or_else(|e| panic!("scope_record: {e:?}"))
            };
            let serial = run_once(1, false);
            let parallel = run_once(4, true);
            assert_eq!(parallel.payload.as_slice(), serial.payload.as_slice(), "has_surface={has_surface}: payload mismatch");
            assert_eq!(parallel.names_out, serial.names_out, "has_surface={has_surface}: names_out mismatch");
            assert_eq!(parallel.items_out, serial.items_out, "has_surface={has_surface}: items_out mismatch");
            assert_eq!(parallel.expansions_out, serial.expansions_out, "has_surface={has_surface}: expansions_out mismatch");
        }
    }

    #[test]
    fn collect_dedup_script_units_computes_each_script_id_once_across_shared_targets() {
        use blaze_unit_graph::UnitId;
        let scratch = bstd::mem::Frame::new(bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("scratch: {e:?}"));
        // Simulate 134 crate targets (lib + bins + tests + benches) sharing UnitId(2),
        // plus 3 targets sharing UnitId(5).
        let mut entries = std::vec::Vec::new();
        for at in 0..134usize {
            entries.push((at, UnitId(2)));
        }
        for at in 134..137usize {
            entries.push((at, UnitId(5)));
        }
        let mut compute_calls = std::vec::Vec::new();
        let mut emitted = std::vec::Vec::new();
        super::collect_dedup_script_units(
            entries,
            8,
            &scratch,
            |script_id| -> Result<u32, ()> {
                compute_calls.push(script_id);
                Ok(script_id.0 * 10)
            },
            |at, script_id, val| emitted.push((at, script_id, val)),
        )
        .unwrap_or_else(|e| panic!("ok: {e:?}"));
        assert_eq!(compute_calls, std::vec![UnitId(2), UnitId(5)], "must compute each unique script_id exactly once");
        assert_eq!(emitted.len(), 137, "every target must still receive its emitted row");
        assert!(emitted[..134].iter().all(|&(_, id, v)| id == UnitId(2) && v == 20));
        assert!(emitted[134..].iter().all(|&(_, id, v)| id == UnitId(5) && v == 50));
    }

    #[test]
    fn native_script_deps_digest_covers_host_only_path_build_dep() {
        use blaze_manifest::lock::{Lock, LockId};
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        let lock_txt = "version = 4\n\n\
            [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"unix_host_helper\"]\n\n\
            [[package]]\nname = \"unix_host_helper\"\nversion = \"0.1.0\"\n";
        let lock = Lock::read(lock_txt.as_bytes(), alloc).unwrap_or_else(|e| panic!("lock: {e:?}"));

        let mk_unit = |pkg: u32, name: &str, kind: UnitKind<'static>, deps: &[(&str, u32)]| {
            let mut d = blaze_unit_graph::scratch(alloc);
            for &(dn, du) in deps {
                d.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Target,
                edition: edition::PackageEdition::of_manifest("2021").unwrap_or_else(|e| panic!("2021: {e:?}")),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(root, alloc),
                features: blaze_unit_graph::scratch(alloc),
                cfg: blaze_unit_graph::scratch(alloc),
                deps: d,
                build_script: None,
                links: None,
            }
        };

        // Host graph has host-only path build-dep `unix_host_helper`.
        let mut host_units = blaze_unit_graph::scratch(alloc);
        host_units.push(mk_unit(0, "app", UnitKind::BuildScript, &[("unix_host_helper", 1)]));
        host_units.push(mk_unit(1, "unix_host_helper", UnitKind::Lib, &[]));
        let host_graph = UnitGraph { units: host_units, resolver: Resolver::V2, meta: blaze_unit_graph::scratch(alloc), left_out: blaze_unit_graph::scratch(alloc) };

        // Native placement walks `host_graph` directly, so editing the host-only path build-dep
        // invalidates `deps_digest` and the module subject.
        let d_v1 = blaze_proc_macro::script_unit::script_deps_digest(&host_graph, None, &lock, UnitId(0), |id| {
            (id == LockId(1)).then(|| std::string::String::from("helper-v1"))
        })
        .unwrap_or_else(|e| panic!("ok: {e:?}"));
        let d_v2 = blaze_proc_macro::script_unit::script_deps_digest(&host_graph, None, &lock, UnitId(0), |id| {
            (id == LockId(1)).then(|| std::string::String::from("helper-v2"))
        })
        .unwrap_or_else(|e| panic!("ok: {e:?}"));
        assert!(d_v1.is_some() && d_v2.is_some());
        // The module's subject is the graph's facts alone (script_modules.rs `subject`); the
        // deps digest is the lookup's own input (`ScriptModule::deps`), so it is the digest that
        // must move here.
        assert_ne!(d_v1, d_v2, "native script deps_digest must change when host-only path build-dep changes");
    }

    #[test]
    fn collect_script_runs_with_links_includes_transitive_links_producers_on_reader_side() {
        use blaze_manifest::lock::LockId;
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        let mk_unit = |pkg: u32,
                       name: &str,
                       kind: UnitKind<'static>,
                       deps: &[(&str, u32)],
                       build_script: Option<u32>,
                       links: Option<&str>| {
            let mut d = blaze_unit_graph::scratch(alloc);
            for &(dn, du) in deps {
                d.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").unwrap_or_else(|e| panic!("2021: {e:?}")),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(root, alloc),
                features: blaze_unit_graph::scratch(alloc),
                cfg: blaze_unit_graph::scratch(alloc),
                deps: d,
                build_script: build_script.map(UnitId),
                links: links.map(|l| Text::from_str_in(l, alloc)),
            }
        };

        // Issue #2894 shape:
        // 0: wit-bindgen-rust (lib, bs=1) -> prettyplease (2)
        // 1: wit-bindgen-rust build.rs
        // 2: prettyplease (lib, links="prettyplease02", bs=3) -> base (4)
        // 3: prettyplease build.rs
        // 4: base (lib, links="base01", bs=5)
        // 5: base build.rs
        let mut units = blaze_unit_graph::scratch(alloc);
        units.push(mk_unit(0, "wit-bindgen-rust", UnitKind::Lib, &[("prettyplease", 2)], Some(1), None));
        units.push(mk_unit(0, "wit-bindgen-rust", UnitKind::BuildScript, &[], None, None));
        units.push(mk_unit(1, "prettyplease", UnitKind::Lib, &[("base", 4)], Some(3), Some("prettyplease02")));
        units.push(mk_unit(1, "prettyplease", UnitKind::BuildScript, &[], None, None));
        units.push(mk_unit(2, "base", UnitKind::Lib, &[], Some(5), Some("base01")));
        units.push(mk_unit(2, "base", UnitKind::BuildScript, &[], None, None));
        let graph = UnitGraph { units, resolver: Resolver::V2, meta: blaze_unit_graph::scratch(alloc), left_out: blaze_unit_graph::scratch(alloc) };

        for side in [blaze_world::Side::Target, blaze_world::Side::Macro] {
            let reader_sub = crate::scripts::name_of(&graph, UnitId(1), side, alloc).unwrap_or_else(|| panic!("reader subject")).subject;
            let mid_sub = crate::scripts::name_of(&graph, UnitId(3), side, alloc).unwrap_or_else(|| panic!("prettyplease subject")).subject;
            let base_sub = crate::scripts::name_of(&graph, UnitId(5), side, alloc).unwrap_or_else(|| panic!("base subject")).subject;

            // Only `wit-bindgen-rust` is in the initial `world.crates` scripts list; both direct
            // (`prettyplease`) and transitive (`base`) `links_closure` producers must be included
            // on the reader's `Side`, sorted by subject and deduplicated.
            let runs = super::collect_script_runs_with_links(&graph, [(reader_sub, UnitId(1), side)], alloc, alloc);
            assert_eq!(runs.len(), 3, "must include reader + direct + transitive links producers on {side:?}");
            assert!(runs.contains(&(reader_sub, UnitId(1), side)));
            assert!(runs.contains(&(mid_sub, UnitId(3), side)));
            assert!(runs.contains(&(base_sub, UnitId(5), side)));
            assert!(runs.windows(2).all(|w| w[0].0 < w[1].0), "runs must be strictly sorted by subject");
        }
    }
}

/// Resolves one crate's names with a stage-wide [`SharedPrepares`], reusing any host toolchain
/// crate already resolved by `native_module_compile` (zero double-resolve) and publishing newly
/// resolved host toolchain crates back into the command-scoped host-sysroot bridge (Rule 30).
pub(crate) fn resolve_with_prepares(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    job: &ScopeJob<'_>,
    prepares: Option<&SharedPrepares>,
    frame: &Frame,
) -> (Resolution, metered::ScopeBytes) {
    let lead = match crate::native_sysroot::acquire_for_stage_names(
        cx,
        job,
        OUT_DOMAIN,
        NAMES_OUT_DOMAIN,
        ITEMS_OUT_DOMAIN,
        EXPANSIONS_OUT_DOMAIN,
    ) {
        crate::native_sysroot::StageNamesAcquire::Reused(reused) => {
            return (reused, metered::ScopeBytes::default());
        }
        crate::native_sysroot::StageNamesAcquire::Resolve(lead) => lead,
    };
    let (resolution, scope_bytes) = scope::resolve_with_prepares(cx, root, job, prepares, frame);
    if let Resolution::Made { ref resolved, ok: true, unresolved, .. } = resolution {
        crate::native_sysroot::publish_from_stage_names(
            job,
            resolved,
            unresolved,
            EXPANSIONS_OUT_DOMAIN,
            lead,
        );
    }
    (resolution, scope_bytes)
}

pub(crate) use scope::{DepExports, FindingText, Resolution, SCOPE_FRAME, SCOPE_JOBS, ScopeJob, SharedPrepares, hand_payload, resolve, sysroot_given};
