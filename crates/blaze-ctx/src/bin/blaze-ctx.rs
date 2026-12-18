//! Thin CLI driver for `blaze-ctx`, a bstd program: `main` names every capability it uses.
//!
//! All indexing, parsing, graph construction, hybrid retrieval, budget packing, and `blaze-tab`
//! rendering live in the `#![no_std]` sans-IO `blaze_ctx` library core. This program performs
//! only argument parsing, the walk of the repository, `.blaze/ctx-index.cbor` file IO, and
//! output.
//!
//! The repository is the `root` grant: the folder the command started in, or another with
//! `blaze-ctx --grant root=<dir> <subcommand> ..` (bstd has no current directory and no
//! absolute paths, so the old `--root <dir>` flag is that grant now).

#![feature(macro_attr)]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_ctx::{
    AreaOpts, CacheError, CrateSnapshot, CtxIndex, DEFAULT_BUDGET_TOKENS, FileSnapshot, FormatError, OutputFormat,
    QueryOpts, RepoSnapshot, SearchError, Text, area_report, area_to_value, collect_kb_anchor_paths, doc_outline,
    domain_map_to_value, index_stats_to_value, outline_to_value, render_value, search, search_result_to_value,
};
use blaze_own::Alloc;
use blaze_tool_rt::guarded::Scratch;
use bstd::{
    Cx, Stopped,
    args::Args,
    clock::Clock,
    entry::Error,
    fs::{Content, Dir, Durable, EntryKind, FsError, Meta, ReadWrite, WalkError, WalkLimits},
    mem::{Bytes, Frame, Heap, Mem},
    out::{Out, OutError},
    path::{Path, PathError, RelPath},
};

const INDEX_PATH: RelPath<'static> = RelPath::new(".blaze/ctx-index.cbor");
const INDEX_REL_PATH: &str = INDEX_PATH.as_str();
const DOCS_DIR: RelPath<'static> = RelPath::new("docs");
const KB_FACTS: RelPath<'static> = RelPath::new("agents/kb/facts.jsonl");
const KB_DEAD_ENDS: RelPath<'static> = RelPath::new("agents/kb/dead_ends.jsonl");
const KB_BASELINES: RelPath<'static> = RelPath::new("agents/kb/baselines.jsonl");
const CRATES_DIR: RelPath<'static> = RelPath::new("crates");
const CARGO_TOML: RelPath<'static> = RelPath::new("Cargo.toml");
const LIB_RS: RelPath<'static> = RelPath::new("src/lib.rs");
const MAIN_RS: RelPath<'static> = RelPath::new("src/main.rs");

/// The most bytes of the repository's files (and of the cache read back) one run holds at
/// once, in its own arena: every crate's manifest and entry file, every doc and agent note.
const REPO_BYTES: usize = match 1usize.checked_shl(32) {
    Some(bytes) => bytes,
    None => usize::MAX >> 1, // Largest addressable slice on narrower targets.
};

/// The bounds of one walk of `docs/`.
const WALK: WalkLimits = WalkLimits { folders: 1 << 16, entries: 1 << 22, depth: 64 };

#[bstd::main(root = dir("."))]
fn main(
    cx: &Cx,
    args: Args,
    out: Out,
    err: Out,
    clock: Clock,
    heap: Heap,
    mem: Mem,
    root: Dir<ReadWrite>,
) -> Result<(), Error> {
    let run = Run { cx, out: &out, err: &err, clock: &clock, mem: &mem, root: &root };
    with alloc = heap.alloc() {
        run.command(&args)?;
    }
    Ok(())
}

/// The capabilities shared by the subcommands.
struct Run<'w> {
    cx: &'w Cx,
    out: &'w Out,
    err: &'w Out,
    clock: &'w Clock,
    mem: &'w Mem,
    root: &'w Dir<ReadWrite>,
}

/// Why a command failed, naming what and where. `'r` is the command line's.
enum CtxError<'r> {
    UnknownCommand(&'r str),
    GrantAfterSubcommand,
    FlagWantsValue { flag: &'static str, wants: &'static str },
    UnknownFormat(&'r str),
    BadBudget(&'r str, core::num::ParseIntError),
    ZeroBudget,
    UnknownFlag(&'r str),
    /// `--root <dir>` is the `root` grant now.
    RootIsAGrant,
    ExtraArgument { command: &'static str, first: &'r str },
    MissingArgument { command: &'static str, example: &'static str },
    Fs(FsError),
    Walk(WalkError<PathError>),
    /// A crate's folder under `crates/` has a name no path holds.
    CrateName(PathError),
    AnchorPath(PathError),
    NotUtf8(Path, core::str::Utf8Error),
    Workspace(blaze_toml::Error),
    Cache { path: &'static str, error: CacheError<'static> },
    InvalidIndex(CacheError<'static>),
    NoIndex { path: &'static str },
    OutlineNotFound { path: &'r str },
    Search(SearchError<'static>),
    Format(FormatError<'static>),
    Out(OutError),
    Memory(Stopped),
    /// The monotonic clock read earlier than the index's start.
    ClockWentBack,
}

impl fmt::Display for CtxError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CtxError::UnknownCommand(other) => {
                write!(f, "unknown subcommand {other:?} (expected index|query|outline|area|map)")
            }
            CtxError::GrantAfterSubcommand => f.write_str(
                "--grant must appear before the subcommand: `blaze-ctx --grant root=<dir> <subcommand> ..`",
            ),
            CtxError::FlagWantsValue { flag, wants } => write!(f, "{flag} requires {wants}"),
            CtxError::UnknownFormat(val) => write!(f, "unsupported format {val:?} (expected 'tab' or 'json')"),
            CtxError::BadBudget(val, error) => write!(f, "invalid --budget {val:?}: expected positive integer ({error})"),
            CtxError::ZeroBudget => f.write_str("--budget must be > 0"),
            CtxError::UnknownFlag(flag) => write!(f, "unknown flag {flag:?}"),
            CtxError::RootIsAGrant => {
                f.write_str("--root is the `root` grant now: `blaze-ctx --grant root=<dir> <subcommand> ..`")
            }
            CtxError::ExtraArgument { command, first } => {
                write!(f, "unexpected positional argument for '{command}': {first:?}")
            }
            CtxError::MissingArgument { command, example } => write!(f, "{command} requires {example}"),
            CtxError::Fs(error) => write!(f, "{error}"),
            CtxError::Walk(error) => write!(f, "{error}"),
            CtxError::CrateName(error) => write!(f, "a folder under crates/ has a name no path holds: {error}"),
            CtxError::AnchorPath(error) => write!(f, "invalid KB anchor path: {error}"),
            CtxError::NotUtf8(path, error) => write!(f, "{:?} is not UTF-8: {error}", path.as_str()),
            CtxError::Workspace(error) => write!(f, "Cargo.toml: {error}"),
            CtxError::Cache { path, error } => {
                write!(f, "failed to load {path} ({error}); delete it and rebuild with `blaze-ctx index`")
            }
            CtxError::InvalidIndex(error) => write!(f, "cannot publish {INDEX_REL_PATH}: {error}"),
            CtxError::NoIndex { path } => write!(f, "no index at {path}; run `blaze-ctx index` first"),
            CtxError::OutlineNotFound { path } => {
                write!(f, "no document or crate entry indexed for {path:?}")
            }
            CtxError::Search(error) => write!(f, "{error}"),
            CtxError::Format(error) => write!(f, "{error}"),
            CtxError::Out(error) => write!(f, "{error}"),
            CtxError::Memory(error) => write!(f, "{error}"),
            CtxError::ClockWentBack => f.write_str("the monotonic clock read earlier than the index's start"),
        }
    }
}

impl fmt::Debug for CtxError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for CtxError<'_> {}

/// The flags every subcommand shares, and its positional arguments.
struct Flags<'r> {
    positional: Scratch<'static, &'r str>,
    format: OutputFormat,
    budget: usize,
    expand_hops: bool,
    include_stale: bool,
}

/// The repository's files one `index` reads, held in `'f`'s arena.
struct OwnedCrate<'f> {
    dir: Path,
    cargo_toml: Bytes<'f>,
    entry: Option<(Path, Bytes<'f>)>,
}

struct OwnedFile<'f> {
    path: Path,
    bytes: Bytes<'f>,
}

struct OwnedRepo<'f> {
    excluded: Scratch<'static, Text<'static>>,
    crates: Scratch<'static, OwnedCrate<'f>>,
    docs: Scratch<'static, OwnedFile<'f>>,
    kb_facts: Option<OwnedFile<'f>>,
    kb_dead_ends: Option<OwnedFile<'f>>,
    kb_baselines: Option<OwnedFile<'f>>,
    anchor_sha256: Scratch<'static, (Text<'static>, [u8; 32])>,
}

impl Run<'_> {
    /// The mux forwards `ctx` before the subcommand. Direct calls omit it.
    fn command_index(args: &Args) -> usize {
        if args.get(1) == Some("ctx") { 2 } else { 1 }
    }

    fn command<'r>(&self, args: &'r Args) -> Result<(), CtxError<'r>> using alloc: Alloc<'static> {
        let Some(cmd) = args.get(Self::command_index(args)) else {
            return self.print_usage();
        };
        match cmd {
            "--grant" => Err(CtxError::GrantAfterSubcommand),
            "-h" | "--help" | "help" => self.print_usage(),
            "index" => self.cmd_index(args),
            "query" => self.cmd_query(args),
            "outline" => self.cmd_outline(args),
            "area" => self.cmd_area(args),
            "map" => self.cmd_map(args),
            other => Err(CtxError::UnknownCommand(other)),
        }
    }

    fn print_usage(&self) -> Result<(), CtxError<'static>> {
        self.out
            .line(
                self.cx,
                "blaze-ctx — hierarchical repo context & hybrid search (blaze-tab)\n\n\
                 USAGE:\n\
                 \x20 blaze-ctx [--grant root=<dir>] index [--format tab|json]\n\
                 \x20 blaze-ctx [--grant root=<dir>] query <text> [--budget <tokens>] [--format tab|json] [--no-expand] [--include-stale]\n\
                 \x20 blaze-ctx [--grant root=<dir>] outline <doc-or-entry-path> [--format tab|json]\n\
                 \x20 blaze-ctx [--grant root=<dir>] area <crate-or-topic> [--format tab|json] [--include-stale]\n\
                 \x20 blaze-ctx [--grant root=<dir>] map [--format tab|json]\n\n\
                 Use -- before positional arguments that start with --.",
            )
            .map_err(CtxError::Out)
    }

    /// The flags and positional arguments after the subcommand.
    fn parse_flags<'r>(&self, args: &'r Args, allow_budget: bool, allow_stale: bool) -> Result<Flags<'r>, CtxError<'r>>
        using alloc: Alloc<'static>
    {
        let mut flags = Flags {
            positional: Scratch::new(),
            format: OutputFormat::Tab,
            budget: DEFAULT_BUDGET_TOKENS,
            expand_hops: true,
            include_stale: false,
        };
        let mut i = Self::command_index(args) + 1;
        while let Some(arg) = args.get(i) {
            match arg {
                "--" => {
                    i += 1;
                    while let Some(pos) = args.get(i) {
                        flags.positional.push(pos);
                        i += 1;
                    }
                    break;
                }
                "--root" => return Err(CtxError::RootIsAGrant),
                "--format" => {
                    let val = args
                        .get(i + 1)
                        .ok_or(CtxError::FlagWantsValue { flag: "--format", wants: "'tab' or 'json'" })?;
                    flags.format = OutputFormat::from_label(val).ok_or(CtxError::UnknownFormat(val))?;
                    i += 2;
                }
                "--budget" if allow_budget => {
                    let val = args
                        .get(i + 1)
                        .ok_or(CtxError::FlagWantsValue { flag: "--budget", wants: "a positive integer" })?;
                    flags.budget = val.parse::<usize>().map_err(|error| CtxError::BadBudget(val, error))?;
                    if flags.budget == 0 {
                        return Err(CtxError::ZeroBudget);
                    }
                    i += 2;
                }
                "--no-expand" if allow_budget => {
                    flags.expand_hops = false;
                    i += 1;
                }
                "--include-stale" if allow_stale => {
                    flags.include_stale = true;
                    i += 1;
                }
                flag if flag.starts_with("--") => return Err(CtxError::UnknownFlag(flag)),
                pos => {
                    flags.positional.push(pos);
                    i += 1;
                }
            }
        }
        Ok(flags)
    }

    fn write_stdout(&self, text: &str) -> Result<(), CtxError<'static>> {
        self.out.line(self.cx, text).map_err(CtxError::Out)
    }

    fn arena(&self) -> Result<bstd::mem::Arena, CtxError<'static>> {
        self.mem.arena("blaze-ctx repo", REPO_BYTES).map_err(CtxError::Memory)
    }

    // -----------------------------------------------------------------------------------------
    // Subcommands
    // -----------------------------------------------------------------------------------------

    fn cmd_index<'r>(&self, args: &'r Args) -> Result<(), CtxError<'r>> using alloc: Alloc<'static> {
        let flags = self.parse_flags(args, false, false)?;
        if let Some(&first) = flags.positional.first() {
            return Err(CtxError::ExtraArgument { command: "index", first });
        }

        let started = self.clock.now();
        let arena = self.arena()?;
        let frame = arena.alloc();
        let cache_path = Path::from_rel(INDEX_PATH);

        // Load the existing cache if present; report & rebuild cleanly on schema version
        // mismatch (Rule 26). Any other unreadable cache is an error naming it.
        let existing = match self.root.stat(self.cx, &cache_path).map_err(CtxError::Fs)? {
            None => None,
            Some(_) => {
                let bytes = self.read(frame, &cache_path)?;
                match CtxIndex::from_cbor(bytes.as_slice(), alloc) {
                    Ok(idx) => Some((idx, bytes.len())),
                    Err(CacheError::SchemaVersionMismatch { found, expected }) => {
                        self.err
                            .line(
                                self.cx,
                                format_args!(
                                    "blaze-ctx: cache {INDEX_REL_PATH} is schema v{found} (expected v{expected}); rebuilding cleanly"
                                ),
                            )
                            .map_err(CtxError::Out)?;
                        None
                    }
                    Err(error) => return Err(CtxError::Cache { path: INDEX_REL_PATH, error }),
                }
            }
        };

        let owned = self.collect_repo_files(frame)?;
        let mut excluded_refs: Scratch<'static, &str> = Scratch::new();
        for e in owned.excluded.iter() {
            excluded_refs.push(e.as_str());
        }
        let mut crate_snaps: Scratch<'static, CrateSnapshot<'_>> = Scratch::new();
        for c in owned.crates.iter() {
            crate_snaps.push(CrateSnapshot {
                dir: c.dir.as_str(),
                cargo_toml: c.cargo_toml.as_slice(),
                entry_path: c.entry.as_ref().map(|(path, _)| path.as_str()),
                entry_bytes: c.entry.as_ref().map(|(_, bytes)| bytes.as_slice()),
            });
        }
        let doc_snaps = self.file_snaps(owned.docs.as_slice());
        let kb_facts = owned
            .kb_facts
            .as_ref()
            .map(|f| FileSnapshot { path: f.path.as_str(), bytes: f.bytes.as_slice() });
        let kb_dead_ends = owned
            .kb_dead_ends
            .as_ref()
            .map(|f| FileSnapshot { path: f.path.as_str(), bytes: f.bytes.as_slice() });
        let kb_baselines = owned
            .kb_baselines
            .as_ref()
            .map(|f| FileSnapshot { path: f.path.as_str(), bytes: f.bytes.as_slice() });
        let mut anchor_refs: Scratch<'static, (&str, [u8; 32])> = Scratch::new();
        for (path, digest) in owned.anchor_sha256.iter() {
            anchor_refs.push((path.as_str(), *digest));
        }

        let snapshot = RepoSnapshot {
            excluded_paths: excluded_refs.as_slice(),
            crates: crate_snaps.as_slice(),
            docs: doc_snaps.as_slice(),
            kb_facts,
            kb_dead_ends,
            kb_baselines,
            anchor_sha256: anchor_refs.as_slice(),
        };

        let (index, stats) = CtxIndex::build_incremental(existing.as_ref().map(|(idx, _)| idx), &snapshot, alloc);

        let cache_bytes = match &existing {
            // Nothing changed: the cache read above is the index; its length is the file's.
            Some((_, len)) if stats.reindexed == 0 && stats.removed == 0 => *len,
            Some(_) | None => {
                let cbor = index.to_cache_cbor().map_err(CtxError::InvalidIndex)?;
                // Derived data: replaced all at once for a reader, made again after a crash.
                self.root
                    .publish(self.cx, &cache_path, Content::bytes(cbor.as_slice()), Durable::No)
                    .map_err(CtxError::Fs)?;
                cbor.len()
            }
        };

        let elapsed = self.clock.now().since(started).ok_or(CtxError::ClockWentBack)?;
        let elapsed_ms = elapsed.as_secs_f64() * 1000.0;
        let val = index_stats_to_value(stats, INDEX_REL_PATH, cache_bytes, elapsed_ms, alloc);
        let rendered = render_value(&val, flags.format, alloc).map_err(CtxError::Format)?;
        self.write_stdout(rendered.as_str())
    }

    fn file_snaps<'s>(&self, files: &'s [OwnedFile<'_>]) -> Scratch<'static, FileSnapshot<'s>>
        using alloc: Alloc<'static>
    {
        let mut snaps = Scratch::new();
        for f in files {
            snaps.push(FileSnapshot { path: f.path.as_str(), bytes: f.bytes.as_slice() });
        }
        snaps
    }

    fn load_index(&self, frame: &Frame) -> Result<CtxIndex<'static>, CtxError<'static>> using alloc: Alloc<'static> {
        let cache_path = Path::from_rel(INDEX_PATH);
        if self.root.stat(self.cx, &cache_path).map_err(CtxError::Fs)?.is_none() {
            return Err(CtxError::NoIndex { path: INDEX_REL_PATH });
        }
        let bytes = self.read(frame, &cache_path)?;
        CtxIndex::from_cbor(bytes.as_slice(), alloc).map_err(|error| CtxError::Cache { path: INDEX_REL_PATH, error })
    }

    fn cmd_query<'r>(&self, args: &'r Args) -> Result<(), CtxError<'r>> using alloc: Alloc<'static> {
        let flags = self.parse_flags(args, true, true)?;
        if flags.positional.is_empty() {
            return Err(CtxError::MissingArgument {
                command: "query",
                example: "search text, e.g. `blaze-ctx query \"refinement serialization\"`",
            });
        }
        let mut query_text = Text::new();
        for (at, word) in flags.positional.iter().enumerate() {
            if at > 0 {
                query_text.push_str(" ");
            }
            query_text.push_str(word);
        }
        let arena = self.arena()?;
        let index = self.load_index(arena.alloc())?;
        let mut opts = QueryOpts::new(query_text.as_str(), flags.budget);
        opts.expand_hops = flags.expand_hops;
        opts.include_stale = flags.include_stale;
        let res = search(&index, &opts, alloc).map_err(CtxError::Search)?;
        let val = search_result_to_value(&res, alloc);
        let rendered = render_value(&val, flags.format, alloc).map_err(CtxError::Format)?;
        self.write_stdout(rendered.as_str())
    }

    fn cmd_outline<'r>(&self, args: &'r Args) -> Result<(), CtxError<'r>> using alloc: Alloc<'static> {
        let flags = self.parse_flags(args, false, false)?;
        let Some(&doc_path) = flags.positional.first() else {
            return Err(CtxError::MissingArgument {
                command: "outline",
                example: "a document or crate entry path, e.g. `blaze-ctx outline docs/plan/design/ctx.md`",
            });
        };
        if let Some(&first) = flags.positional.as_slice().get(1) {
            return Err(CtxError::ExtraArgument { command: "outline", first });
        }
        let arena = self.arena()?;
        let index = self.load_index(arena.alloc())?;
        let report = doc_outline(&index, doc_path, alloc)
            .ok_or(CtxError::OutlineNotFound { path: doc_path })?;
        let val = outline_to_value(&report, alloc);
        let rendered = render_value(&val, flags.format, alloc).map_err(CtxError::Format)?;
        self.write_stdout(rendered.as_str())
    }

    fn cmd_area<'r>(&self, args: &'r Args) -> Result<(), CtxError<'r>> using alloc: Alloc<'static> {
        let flags = self.parse_flags(args, false, true)?;
        let Some(&target) = flags.positional.first() else {
            return Err(CtxError::MissingArgument {
                command: "area",
                example: "a crate or topic name, e.g. `blaze-ctx area blaze-ty`",
            });
        };
        if let Some(&first) = flags.positional.as_slice().get(1) {
            return Err(CtxError::ExtraArgument { command: "area", first });
        }
        let arena = self.arena()?;
        let index = self.load_index(arena.alloc())?;
        let report = area_report(&index, target, AreaOpts { include_stale: flags.include_stale }, alloc)
            .map_err(CtxError::Search)?;
        let val = area_to_value(&report, alloc);
        let rendered = render_value(&val, flags.format, alloc).map_err(CtxError::Format)?;
        self.write_stdout(rendered.as_str())
    }

    fn cmd_map<'r>(&self, args: &'r Args) -> Result<(), CtxError<'r>> using alloc: Alloc<'static> {
        let flags = self.parse_flags(args, false, false)?;
        if let Some(&first) = flags.positional.first() {
            return Err(CtxError::ExtraArgument { command: "map", first });
        }
        let arena = self.arena()?;
        let index = self.load_index(arena.alloc())?;
        let val = domain_map_to_value(
            index.domains.as_slice(),
            index.crates.len(),
            index.docs.len(),
            index.notes.len(),
            index.edges.len(),
            index.kb_summary(),
            alloc,
        );
        let rendered = render_value(&val, flags.format, alloc).map_err(CtxError::Format)?;
        self.write_stdout(rendered.as_str())
    }

    // -----------------------------------------------------------------------------------------
    // Repository snapshot collector (thin IO shell)
    // -----------------------------------------------------------------------------------------

    /// The whole file at `path` under the root, in `frame`.
    fn read<'f>(&self, frame: &'f Frame, path: &Path) -> Result<Bytes<'f>, CtxError<'static>> {
        let mut bytes = Bytes::new_in(frame, "blaze-ctx repo");
        self.root.read_all(self.cx, path, &mut bytes).map_err(CtxError::Fs)?;
        Ok(bytes)
    }

    /// Reject malformed source text before incremental reuse or anchor extraction.
    /// The CBOR index and arbitrary files hashed for anchors stay byte-oriented.
    fn read_source<'f>(&self, frame: &'f Frame, path: Path) -> Result<OwnedFile<'f>, CtxError<'static>> {
        let bytes = self.read(frame, &path)?;
        if let Err(error) = core::str::from_utf8(bytes.as_slice()) {
            return Err(CtxError::NotUtf8(path, error));
        }
        Ok(OwnedFile { path, bytes })
    }

    /// Whether a file (not a folder) is at `path`.
    fn is_file(&self, path: &Path) -> Result<bool, CtxError<'static>> {
        Ok(matches!(self.root.stat(self.cx, path).map_err(CtxError::Fs)?, Some(Meta { dir: false, .. })))
    }

    /// Reads `path` if it exists as a regular file under `root`.
    fn read_optional_file<'f>(&self, frame: &'f Frame, path: Path) -> Result<Option<OwnedFile<'f>>, CtxError<'static>> {
        if !self.is_file(&path)? {
            return Ok(None);
        }
        self.read_source(frame, path).map(Some)
    }

    fn collect_repo_files<'f>(&self, frame: &'f Frame) -> Result<OwnedRepo<'f>, CtxError<'static>>
        using alloc: Alloc<'static>
    {
        let excluded = self.read_workspace_excludes(frame)?;
        let crates = self.collect_crates(frame)?;
        // Skip the generated doc index `docs/README.md` (not a primary design doc; avoids noisy
        // edges).
        let docs = self.collect_files(frame, &Path::from_rel(DOCS_DIR), "md", &["upstream"], &["docs/README.md"])?;

        // Read native KB JSONL stores if present (replacing legacy `agents/howto/` & `agents/annoyances/`).
        let kb_facts = self.read_optional_file(frame, Path::from_rel(KB_FACTS))?;
        let kb_dead_ends = self.read_optional_file(frame, Path::from_rel(KB_DEAD_ENDS))?;
        let kb_baselines = self.read_optional_file(frame, Path::from_rel(KB_BASELINES))?;

        // Scan anchored paths from `path_hashes` in `facts.jsonl` and `dead_ends.jsonl`, hashing
        // each unique existing file with SHA-256 for anchor freshness verification.
        let anchor_paths = {
            let mut kb_slices: Scratch<'static, &[u8]> = Scratch::with_capacity(2);
            if let Some(f) = &kb_facts {
                kb_slices.push(f.bytes.as_slice());
            }
            if let Some(f) = &kb_dead_ends {
                kb_slices.push(f.bytes.as_slice());
            }
            collect_kb_anchor_paths(kb_slices.as_slice(), alloc)
        };
        let mut anchor_sha256: Scratch<'static, (Text<'static>, [u8; 32])> = Scratch::new();
        for raw_path in anchor_paths {
            let rel = Path::new(raw_path.as_str()).map_err(CtxError::AnchorPath)?;
            if self.is_file(&rel)? {
                let bytes = self.read(frame, &rel)?;
                let digest = blaze_sha256::digest(bytes.as_slice());
                anchor_sha256.push((raw_path, digest));
            }
        }

        Ok(OwnedRepo { excluded, crates, docs, kb_facts, kb_dead_ends, kb_baselines, anchor_sha256 })
    }

    /// `[workspace].exclude` of the root `Cargo.toml`; nothing when the root has no manifest.
    fn read_workspace_excludes(&self, frame: &Frame) -> Result<Scratch<'static, Text<'static>>, CtxError<'static>>
        using alloc: Alloc<'static>
    {
        let mut excluded = Scratch::new();
        let root_toml = Path::from_rel(CARGO_TOML);
        if self.root.stat(self.cx, &root_toml).map_err(CtxError::Fs)?.is_none() {
            return Ok(excluded);
        }
        let bytes = self.read(frame, &root_toml)?;
        let text = core::str::from_utf8(bytes.as_slice()).map_err(|error| CtxError::NotUtf8(root_toml, error))?;
        blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, alloc, |doc| {
            if let Some(ws) = doc.root().get("workspace") {
                if let Some(exc) = ws.get("exclude") {
                    for item in exc.children() {
                        if let Some(s) = item.as_str() {
                            with alloc = alloc { excluded.push(Text::from_str(s)); }
                        }
                    }
                }
            }
        })
        .map_err(CtxError::Workspace)?;
        Ok(excluded)
    }

    /// Each folder directly under `crates/` with a `Cargo.toml`, in name order (symbolic links
    /// are not followed), with its `src/lib.rs` or else `src/main.rs`.
    fn collect_crates<'f>(&self, frame: &'f Frame) -> Result<Scratch<'static, OwnedCrate<'f>>, CtxError<'static>>
        using alloc: Alloc<'static>
    {
        let mut out = Scratch::new();
        let Some(entries) = self.root.entries(self.cx, &Path::from_rel(CRATES_DIR)).map_err(CtxError::Fs)? else {
            return Ok(out);
        };
        let (cargo_leaf, lib_leaf, main_leaf) =
            (Path::from_rel(CARGO_TOML), Path::from_rel(LIB_RS), Path::from_rel(MAIN_RS));
        for i in 0..entries.len() {
            if entries.kind(i) != EntryKind::Dir {
                continue;
            }
            let dir = entries.path(i).map_err(CtxError::CrateName)?;
            let cargo_path = dir.join(&cargo_leaf);
            if !self.is_file(&cargo_path)? {
                continue;
            }
            let cargo_toml = self.read_source(frame, cargo_path)?.bytes;
            let lib_rs = dir.join(&lib_leaf);
            let main_rs = dir.join(&main_leaf);
            let entry = if self.is_file(&lib_rs)? {
                let file = self.read_source(frame, lib_rs)?;
                Some((file.path, file.bytes))
            } else if self.is_file(&main_rs)? {
                let file = self.read_source(frame, main_rs)?;
                Some((file.path, file.bytes))
            } else {
                None
            };
            out.push(OwnedCrate { dir, cargo_toml, entry });
        }
        Ok(out)
    }

    /// Every `*.<ext>` file beneath `start` (nothing when it is not there), skipping folders
    /// whose name starts with `.` or is in `skip_dirs` and the files `skip_files`, in path order.
    fn collect_files<'f>(
        &self,
        frame: &'f Frame,
        start: &Path,
        ext: &str,
        skip_dirs: &[&str],
        skip_files: &[&str],
    ) -> Result<Scratch<'static, OwnedFile<'f>>, CtxError<'static>> using alloc: Alloc<'static> {
        let mut paths: Scratch<'static, Path> = Scratch::new();
        self.root
            .walk(self.cx, Some(start), WALK, self.cx.frame(), |entries, enter| {
                for i in 0..entries.len() {
                    let name = entries.name(i);
                    match entries.kind(i) {
                        EntryKind::Dir if !name.starts_with('.') && !skip_dirs.contains(&name) => enter.enter(i),
                        EntryKind::File
                            if name.rsplit_once('.').is_some_and(|(stem, e)| !stem.is_empty() && e == ext) =>
                        {
                            let path = entries.path(i)?;
                            if !skip_files.contains(&path.as_str()) {
                                with alloc = alloc { paths.push(path); }
                            }
                        }
                        EntryKind::Dir | EntryKind::File | EntryKind::Link | EntryKind::Other
                        | EntryKind::Gone | EntryKind::Unknown => {}
                    }
                }
                Ok::<(), PathError>(())
            })
            .map_err(CtxError::Walk)?;
        paths.as_mut_slice().sort_unstable();

        let mut files = Scratch::new();
        for path in paths {
            files.push(self.read_source(frame, path)?);
        }
        Ok(files)
    }
}
