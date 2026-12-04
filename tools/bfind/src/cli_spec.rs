//! Declarative, pure `#![no_std]` CLI parser and `--help` formatter for `bfind`.
//!
//! Sans-IO by construction: takes `&[&str]` and an explicit `Alloc`, zero ambient `env::args`.

use core::fmt::Write as _;

use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_search::model::{ActorKind, EventKind};

use crate::format::OutputFormat;
use crate::signals::parse_event_kind;

/// Parsed, validated CLI invocation options.
#[derive(Debug)]
pub struct CliArgs<'a> {
    pub query: OwnString<SharedAlloc<'a>>,
    pub root: Option<OwnString<SharedAlloc<'a>>>,
    pub limit: usize,
    pub max_top_dirs: usize,
    pub max_per_project: u32,
    pub max_per_prefix_stem: u32,
    pub max_depth: u32,
    pub max_files: u64,
    pub max_dirs: u64,
    pub max_file_size: u64,
    pub timeout_ms: u64,
    pub threads: usize,
    pub format: OutputFormat,
    pub names_only: bool,
    pub content_only: bool,
    pub include_hidden: bool,
    pub no_ignore: bool,
    pub case_sensitive: bool,
    pub no_spill: bool,
    pub show_all: bool,
    pub spill_path_override: Option<OwnString<SharedAlloc<'a>>>,
    pub extra_exts: OwnVec<OwnString<SharedAlloc<'a>>, SharedAlloc<'a>>,
    pub color: ColorMode,
    pub index_path: Option<OwnString<SharedAlloc<'a>>>,
    pub reindex: bool,
    pub no_index: bool,
    pub index_only: bool,
    pub refresh_index: bool,
    pub no_refresh: bool,
    pub query_tab: Option<OwnString<SharedAlloc<'a>>>,
    pub query_json: Option<OwnString<SharedAlloc<'a>>>,
    pub explain: bool,
    pub verify_full: bool,
    pub gpu_filter: bool,
    pub emit_msl: bool,
    pub gpu_info: bool,
    pub signals_path: Option<OwnString<SharedAlloc<'a>>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColorMode {
    Auto,
    Always,
    Never,
}

/// Parsed arguments for `bfind vote <+1|-1> "<query>" <path>`.
#[derive(Debug)]
pub struct VoteArgs<'a> {
    pub up: bool,
    pub query: OwnString<SharedAlloc<'a>>,
    pub path: OwnString<SharedAlloc<'a>>,
    pub actor: ActorKind,
    pub format: OutputFormat,
    pub signals_path: Option<OwnString<SharedAlloc<'a>>>,
}

/// Parsed arguments for `bfind touch <path>` / `bfind signal <event> <path>`.
#[derive(Debug)]
pub struct SignalArgs<'a> {
    pub action: &'static str,
    pub kind: EventKind,
    pub path: OwnString<SharedAlloc<'a>>,
    pub query: Option<OwnString<SharedAlloc<'a>>>,
    pub actor: ActorKind,
    pub format: OutputFormat,
    pub signals_path: Option<OwnString<SharedAlloc<'a>>>,
}

/// Outcome of parsing CLI arguments.
#[derive(Debug)]
pub enum CliOutcome<'a> {
    Run(CliArgs<'a>),
    Vote(VoteArgs<'a>),
    Signal(SignalArgs<'a>),
    Help(OwnString<SharedAlloc<'a>>),
    Version(&'static str),
}

/// Typed CLI parse error.
#[derive(Debug)]
pub struct CliError<'a> {
    pub message: OwnString<SharedAlloc<'a>>,
}

pub const VERSION_STR: &str = "bfind 0.2.0 (blaze-search multi-signal + cross-script + BSG1 Navboost + SIMD BM25F)";

pub const HELP_TEXT: &str = "\
bfind — Google-style unified filesystem + content search (powered by blaze-search)

USAGE:
  bfind [OPTIONS] <QUERY> [ROOT]
  bfind vote <+1|-1> <QUERY> <PATH> [--actor human|llm] [--format pretty|tab|json]
  bfind touch <PATH> [--actor human|llm] [--query <QUERY>] [--dwell-ms <MS>]
  bfind signal <open|edit|commit|cite|dwell|skip> <PATH> [--query <QUERY>] [--dwell-ms <MS>]

DESCRIPTION:
  Combines directory search, filename search, and SIMD content search in ONE
  parallel getattrlistbulk/getdents64 walk over blaze-search. Fuses 5 signals:
  BM25F lexical + cross-script Unicode/Kana/Hanzi folding, persistent BSG1
  behavioral frecency, query-scoped Navboost voting, EntityGraph PageRank
  authority, and multi-branch cross-language Reciprocal Rank Fusion (RRF).
  Never silently truncates: when matches exceed `--limit`, automatically saves
  the full ranked output to a text file and prints its path.

QUERY SYNTAX:
  insta story                   Match both terms (AND-preferred, graceful OR)
  (insta OR instagram) AND story  Explicit nested boolean AND / OR / ! / NOT
  insta|story|stories           OR group (boosts hits matching multiple branches)
  \"instagram story\"~5           Exact or sloppy proximity phrase (or `a NEAR/5 b`)
  -install / !install           Exclude term
  story^3                       Explicit term boost multiplier
  café / インスタ / 數據         Cross-script diacritic, Kana, and Hanzi folding
  fn:walk struct:Query sym:foo  Code symbol definition search (exact line numbers!)
  kind:pdf|video|image|code     Multimodal file-kind filter
  ext:rs,ts,mjs  lang:rust      Filter by file extension or programming language
  in:andrewgazelka path:story   Filter by path substring
  size:>10kb  mtime:<7d         Size & relative modification-age range filters
  duration:10s..2m res:>=1080p  Video/image duration, resolution & codec filters
  pages:>5  title:attention     PDF page-count & document metadata filters
  similar:frame.png             Perceptual visual similarity via bfind-gpu cosine kernel
  depth:<=3                     Limit search depth inline

OPTIONS:
  -n, --limit <N>         Max results shown on stdout (default: 20)
      --all               Print all matches to stdout (disables truncation)
      --dirs <N>          Max directories in top DIRS section (default: 5)
      --per-project <N>   Max results per project in top view (default: 3)
      --per-stem <N>      Max prefix-only hits per stem (default: 1)
  -f, --format <FMT>      Output format: pretty, tab, json, paths (default: pretty)
      --query-tab <TAB>   LLM-first structured / multi-branch RRF query in blaze-tab syntax
      --query-json <JSON> LLM-first structured / multi-branch RRF query in strict JSON syntax
      --explain           Show AST plan, and with [ROOT] show per-hit 5-signal breakdown
  -F, --names-only        Search directory and file names only (zero file reads)
  -C, --content-only      Show only files with content matches
  -e, --ext <EXT>         Restrict to extension (repeatable or comma-separated)
  -d, --max-depth <N>     Maximum directory depth (default: 64)
  -H, --hidden            Include hidden dotfiles and dot-directories
      --no-ignore         Ignore .gitignore and built-in noise-dir pruning
  -s, --case-sensitive    Case-sensitive matching (default: case-insensitive)
  -o, --out <FILE>        Custom path for full overflow spill file
      --no-spill          Do not write an overflow spill file when truncated
      --max-file-size <B> Max file size to scan in bytes (default: 2097152)
      --max-files <N>     Bounded walk cap on files visited (default: 500000)
      --max-dirs <N>      Bounded walk cap on dirs visited (default: 100000)
      --timeout-ms <MS>   Bounded walk deadline in ms, 0 = 30000 (default: 30000)
  -j, --threads <N>       Worker thread count, 0 = auto (default: 0)
      --index-path <FILE> Custom path for persistent trigram + directory index
      --signals-path <F>  Custom path for persistent BSG1 behavioral ledger (~/.cache/bfind/signals.bsg1)
      --reindex           Force full rebuild of the persistent index
      --no-index          Bypass persistent index and run direct parallel walk
      --index-only        Build or refresh index for [ROOT] and print stats
      --refresh           Force synchronous incremental refresh before querying
      --no-refresh        Serve directly from verified index without background refresh
      --verify-full       Verify every 1-MiB chunk of the index (default: on-demand Merkle)
      --gpu-filter        Enable bfind-gpu 256-bit trigram Bloom compute pre-screening
      --gpu-info          Print bfind-gpu compute kernel descriptors & shader stats
      --emit-msl          Emit Metal Shading Language 2.4 compute kernels from bfind-gpu
      --color <WHEN>      Color mode: auto (TTY & no NO_COLOR), always, never (default: auto)
  -h, --help              Show this help message
  -V, --version           Print version information
";

pub fn parse_args<'a>(args: &[&str], alloc: SharedAlloc<'a>) -> Result<CliOutcome<'a>, CliError<'a>> {
    // Subcommand dispatch for persistent BSG1 Navboost voting & behavioral signals,
    // while keeping normal `bfind "<query>" [ROOT]` 100% unchanged!
    if let Some(&first) = args.first() {
        if first == "vote" && is_vote_subcommand(&args[1..]) {
            return parse_vote_args(&args[1..], alloc);
        }
        if first == "touch" && is_touch_subcommand(&args[1..]) {
            return parse_touch_args(&args[1..], alloc);
        }
        if first == "signal" && is_signal_subcommand(&args[1..]) {
            return parse_signal_args(&args[1..], alloc);
        }
    }

    let mut parsed = default_cli_args(alloc);

    let mut positionals: OwnVec<&str, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let mut after_double_dash = false;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i];
        if after_double_dash {
            let _ = positionals.try_push(arg);
            i += 1;
            continue;
        }
        if arg == "--" {
            after_double_dash = true;
            i += 1;
            continue;
        }
        if arg == "-h" || arg == "--help" {
            let mut h = OwnString::new_in(alloc);
            let _ = h.try_push_str(HELP_TEXT);
            return Ok(CliOutcome::Help(h));
        }
        if arg == "-V" || arg == "--version" {
            return Ok(CliOutcome::Version(VERSION_STR));
        }

        // Split `--opt=val` cleanly if present.
        let (flag, inline_val) = if arg.starts_with("--") {
            match arg.find('=') {
                Some(eq) => (&arg[..eq], Some(&arg[eq + 1..])),
                None => (arg, None),
            }
        } else {
            (arg, None)
        };

        match flag {
            "-n" | "--limit" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.limit = parse_usize(v, flag, alloc)?;
                if parsed.limit == 0 {
                    return Err(cli_err(alloc, flag, "must be >= 1"));
                }
            }
            "--dirs" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.max_top_dirs = parse_usize(v, flag, alloc)?;
            }
            "--per-project" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.max_per_project = parse_u32(v, flag, alloc)?.max(1);
            }
            "--per-stem" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.max_per_prefix_stem = parse_u32(v, flag, alloc)?.max(1);
            }
            "-f" | "--format" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.format = OutputFormat::parse(v)
                    .ok_or_else(|| cli_err(alloc, flag, "expected one of: pretty, tab, json, paths"))?;
            }
            "-e" | "--ext" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                for part in v.split(',') {
                    let p = part.trim().trim_start_matches('.');
                    if !p.is_empty() {
                        let _ = parsed.extra_exts.try_push(crate::tokenize::to_ascii_lowercase_in(p, alloc));
                    }
                }
            }
            "-d" | "--max-depth" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.max_depth = parse_u32(v, flag, alloc)?;
            }
            "-o" | "--out" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                parsed.spill_path_override = Some(s);
            }
            "--max-file-size" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.max_file_size = parse_u64(v, flag, alloc)?;
            }
            "--max-files" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.max_files = parse_u64(v, flag, alloc)?;
            }
            "--max-dirs" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.max_dirs = parse_u64(v, flag, alloc)?;
            }
            "--timeout-ms" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.timeout_ms = parse_u64(v, flag, alloc)?;
            }
            "-j" | "--threads" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.threads = parse_usize(v, flag, alloc)?;
            }
            "--index-path" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                parsed.index_path = Some(s);
            }
            "--signals-path" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                parsed.signals_path = Some(s);
            }
            "--reindex" => parsed.reindex = true,
            "--no-index" => parsed.no_index = true,
            "--index-only" => parsed.index_only = true,
            "--refresh" => parsed.refresh_index = true,
            "--no-refresh" => parsed.no_refresh = true,
            "--verify-full" => parsed.verify_full = true,
            "--gpu-filter" => parsed.gpu_filter = true,
            "--emit-msl" => parsed.emit_msl = true,
            "--gpu-info" => parsed.gpu_info = true,
            "--explain" => parsed.explain = true,
            "--query-tab" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                parsed.query_tab = Some(s);
            }
            "--query-json" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                parsed.query_json = Some(s);
            }
            "--color" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                parsed.color = match v {
                    "auto" => ColorMode::Auto,
                    "always" => ColorMode::Always,
                    "never" => ColorMode::Never,
                    _ => return Err(cli_err(alloc, flag, "expected auto, always, or never")),
                };
            }
            "-F" | "--names-only" => parsed.names_only = true,
            "-C" | "--content-only" => parsed.content_only = true,
            "-H" | "--hidden" => parsed.include_hidden = true,
            "--no-ignore" => parsed.no_ignore = true,
            "-s" | "--case-sensitive" => parsed.case_sensitive = true,
            "--no-spill" => parsed.no_spill = true,
            "--all" => parsed.show_all = true,
            other if other.starts_with('-') && other.len() > 1 => {
                // Allow `-term` query exclusions after a query positional has already been seen,
                // or reject unknown `--long` flags loudly (rule 3: no silent ignore!).
                if !other.starts_with("--") && !positionals.is_empty() {
                    let _ = positionals.try_push(other);
                } else {
                    return Err(cli_err(alloc, other, "unknown option (run `bfind --help`)"));
                }
            }
            pos => {
                let _ = positionals.try_push(pos);
            }
        }
        i += 1;
    }

    if parsed.index_only && parsed.no_index {
        return Err(cli_err(alloc, "--index-only", "cannot be combined with --no-index"));
    }
    if parsed.query_tab.is_some() && parsed.query_json.is_some() {
        return Err(cli_err(alloc, "--query-tab", "cannot be combined with --query-json"));
    }

    if parsed.emit_msl || parsed.gpu_info {
        return Ok(CliOutcome::Run(parsed));
    }

    if parsed.index_only {
        if positionals.len() == 1 {
            let mut r = OwnString::new_in(alloc);
            let _ = r.try_push_str(positionals[0]);
            parsed.root = Some(r);
        } else if positionals.len() > 1 {
            return Err(cli_err(
                alloc,
                "--index-only",
                "accepts at most one [ROOT] directory argument",
            ));
        }
        return Ok(CliOutcome::Run(parsed));
    }

    if parsed.query_tab.is_some() || parsed.query_json.is_some() {
        if positionals.len() == 1 {
            let mut r = OwnString::new_in(alloc);
            let _ = r.try_push_str(positionals[0]);
            parsed.root = Some(r);
        } else if positionals.len() > 1 {
            return Err(cli_err(
                alloc,
                "--query-tab/--query-json",
                "accepts at most one [ROOT] directory argument",
            ));
        }
        return Ok(CliOutcome::Run(parsed));
    }

    if positionals.is_empty() {
        let mut h = OwnString::new_in(alloc);
        let _ = h.try_push_str(HELP_TEXT);
        return Ok(CliOutcome::Help(h));
    }

    // First positional is the query; optional second positional (if 2 positionals, or last positional
    // if user ran `bfind insta story /Volumes/Projects` — driver checks if last positional is a dir).
    // Standard form: `bfind <QUERY> [ROOT]`.
    if positionals.len() == 1 {
        let _ = parsed.query.try_push_str(positionals[0]);
    } else if positionals.len() == 2 {
        let _ = parsed.query.try_push_str(positionals[0]);
        let mut r = OwnString::new_in(alloc);
        let _ = r.try_push_str(positionals[1]);
        parsed.root = Some(r);
    } else {
        // Multi-word unquoted query like `bfind post instagram story /Volumes/Projects` or `bfind post instagram story`:
        // If the last argument looks like a filesystem path (`/`, `.`, `~`), treat it as ROOT and join the rest as QUERY!
        let last = positionals[positionals.len() - 1];
        let last_is_path = last.starts_with('/')
            || last == "."
            || last == ".."
            || last.starts_with("./")
            || last.starts_with("../")
            || last.starts_with("~/");
        let query_end = if last_is_path {
            let mut r = OwnString::new_in(alloc);
            let _ = r.try_push_str(last);
            parsed.root = Some(r);
            positionals.len() - 1
        } else {
            positionals.len()
        };
        for (idx, p) in positionals.iter().take(query_end).enumerate() {
            if idx > 0 {
                let _ = parsed.query.try_push(' ');
            }
            let _ = parsed.query.try_push_str(p);
        }
    }

    Ok(CliOutcome::Run(parsed))
}

fn default_cli_args<'a>(alloc: SharedAlloc<'a>) -> CliArgs<'a> {
    CliArgs {
        query: OwnString::new_in(alloc),
        root: None,
        limit: 20,
        max_top_dirs: 5,
        max_per_project: 3,
        max_per_prefix_stem: 1,
        max_depth: 64,
        max_files: 500_000,
        max_dirs: 100_000,
        max_file_size: 2 * 1024 * 1024,
        timeout_ms: 30_000,
        threads: 0,
        format: OutputFormat::Pretty,
        names_only: false,
        content_only: false,
        include_hidden: false,
        no_ignore: false,
        case_sensitive: false,
        no_spill: false,
        show_all: false,
        spill_path_override: None,
        extra_exts: OwnVec::new_in(alloc),
        color: ColorMode::Auto,
        index_path: None,
        reindex: false,
        no_index: false,
        index_only: false,
        refresh_index: false,
        no_refresh: false,
        query_tab: None,
        query_json: None,
        explain: false,
        verify_full: false,
        gpu_filter: false,
        emit_msl: false,
        gpu_info: false,
        signals_path: None,
    }
}

fn is_vote_subcommand(rest: &[&str]) -> bool {
    let Some(&next) = rest.first() else {
        return false;
    };
    matches!(next, "+1" | "-1" | "up" | "down" | "-h" | "--help" | "--actor" | "--format" | "-f" | "--signals-path")
        || next.starts_with("--actor=")
        || next.starts_with("--format=")
        || next.starts_with("--signals-path=")
}

fn is_touch_subcommand(rest: &[&str]) -> bool {
    let Some(&next) = rest.first() else {
        return false;
    };
    // Avoid hijacking search flags like `bfind touch --no-index` if user runs `bfind touch ...`
    !matches!(
        next,
        "-n" | "--limit" | "--all" | "--reindex" | "--no-index" | "--index-only" | "--query-tab" | "--query-json" | "--explain"
    )
}

fn is_signal_subcommand(rest: &[&str]) -> bool {
    let Some(&next) = rest.first() else {
        return false;
    };
    matches!(next, "-h" | "--help" | "--actor" | "--format" | "-f" | "--signals-path" | "--query" | "--dwell-ms")
        || next.starts_with("--actor=")
        || next.starts_with("--format=")
        || next.starts_with("--signals-path=")
        || next.starts_with("--query=")
        || next.starts_with("--dwell-ms=")
        || parse_event_kind(next, None).is_some()
}

fn parse_vote_args<'a>(args: &[&str], alloc: SharedAlloc<'a>) -> Result<CliOutcome<'a>, CliError<'a>> {
    let mut actor = ActorKind::Human;
    let mut format = OutputFormat::Pretty;
    let mut signals_path: Option<OwnString<SharedAlloc<'a>>> = None;
    let mut positionals: OwnVec<&str, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i];
        if arg == "-h" || arg == "--help" {
            let mut h = OwnString::new_in(alloc);
            let _ = h.try_push_str(HELP_TEXT);
            return Ok(CliOutcome::Help(h));
        }
        if arg == "+1" || arg == "-1" {
            let _ = positionals.try_push(arg);
            i += 1;
            continue;
        }
        let (flag, inline_val) = if arg.starts_with("--") {
            match arg.find('=') {
                Some(eq) => (&arg[..eq], Some(&arg[eq + 1..])),
                None => (arg, None),
            }
        } else {
            (arg, None)
        };
        match flag {
            "--actor" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                actor = ActorKind::parse(v)
                    .ok_or_else(|| cli_err(alloc, flag, "expected `human` or `llm`"))?;
            }
            "-f" | "--format" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                format = OutputFormat::parse(v)
                    .ok_or_else(|| cli_err(alloc, flag, "expected one of: pretty, tab, json, paths"))?;
            }
            "--signals-path" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                signals_path = Some(s);
            }
            other if other.starts_with("--") => {
                return Err(cli_err(alloc, other, "unknown option for `bfind vote`"));
            }
            pos => {
                let _ = positionals.try_push(pos);
            }
        }
        i += 1;
    }

    if positionals.len() != 3 {
        return Err(cli_err(
            alloc,
            "vote",
            "usage: bfind vote <+1|-1> \"<query>\" <path> [--actor human|llm]",
        ));
    }
    let up = match positionals[0] {
        "+1" | "up" | "UP" => true,
        "-1" | "down" | "DOWN" => false,
        other => {
            return Err(cli_err(alloc, other, "expected `+1` or `-1` for vote direction"));
        }
    };
    let mut query = OwnString::new_in(alloc);
    let _ = query.try_push_str(positionals[1]);
    if query.as_str().trim().is_empty() {
        return Err(cli_err(alloc, "vote", "query must not be empty"));
    }
    let mut path = OwnString::new_in(alloc);
    let _ = path.try_push_str(positionals[2]);

    Ok(CliOutcome::Vote(VoteArgs { up, query, path, actor, format, signals_path }))
}

fn parse_touch_args<'a>(args: &[&str], alloc: SharedAlloc<'a>) -> Result<CliOutcome<'a>, CliError<'a>> {
    parse_signal_common("touch", Some("open"), args, alloc)
}

fn parse_signal_args<'a>(args: &[&str], alloc: SharedAlloc<'a>) -> Result<CliOutcome<'a>, CliError<'a>> {
    parse_signal_common("signal", None, args, alloc)
}

fn parse_signal_common<'a>(
    action: &'static str,
    fixed_kind: Option<&str>,
    args: &[&str],
    alloc: SharedAlloc<'a>,
) -> Result<CliOutcome<'a>, CliError<'a>> {
    let mut actor = ActorKind::Human;
    let mut format = OutputFormat::Pretty;
    let mut signals_path: Option<OwnString<SharedAlloc<'a>>> = None;
    let mut query: Option<OwnString<SharedAlloc<'a>>> = None;
    let mut dwell_ms: Option<u32> = None;
    let mut positionals: OwnVec<&str, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i];
        if arg == "-h" || arg == "--help" {
            let mut h = OwnString::new_in(alloc);
            let _ = h.try_push_str(HELP_TEXT);
            return Ok(CliOutcome::Help(h));
        }
        let (flag, inline_val) = if arg.starts_with("--") {
            match arg.find('=') {
                Some(eq) => (&arg[..eq], Some(&arg[eq + 1..])),
                None => (arg, None),
            }
        } else {
            (arg, None)
        };
        match flag {
            "--actor" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                actor = ActorKind::parse(v)
                    .ok_or_else(|| cli_err(alloc, flag, "expected `human` or `llm`"))?;
            }
            "-f" | "--format" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                format = OutputFormat::parse(v)
                    .ok_or_else(|| cli_err(alloc, flag, "expected one of: pretty, tab, json, paths"))?;
            }
            "--signals-path" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                signals_path = Some(s);
            }
            "-q" | "--query" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                let mut s = OwnString::new_in(alloc);
                let _ = s.try_push_str(v);
                query = Some(s);
            }
            "--dwell-ms" => {
                let v = next_val(args, &mut i, inline_val, flag, alloc)?;
                dwell_ms = Some(parse_u32(v, flag, alloc)?);
            }
            other if other.starts_with("--") => {
                return Err(cli_err(alloc, other, "unknown option for signal subcommand"));
            }
            pos => {
                let _ = positionals.try_push(pos);
            }
        }
        i += 1;
    }

    let (kind_raw, path_raw) = match fixed_kind {
        Some(k) => {
            if positionals.len() != 1 {
                return Err(cli_err(
                    alloc,
                    "touch",
                    "usage: bfind touch <path> [--actor human|llm] [--query \"...\"] [--dwell-ms N]",
                ));
            }
            (k, positionals[0])
        }
        None => {
            if positionals.len() != 2 {
                return Err(cli_err(
                    alloc,
                    "signal",
                    "usage: bfind signal <open|edit|commit|cite|dwell|skip> <path> [--query \"...\"] [--dwell-ms N]",
                ));
            }
            (positionals[0], positionals[1])
        }
    };

    let kind = parse_event_kind(kind_raw, dwell_ms).ok_or_else(|| {
        cli_err(alloc, kind_raw, "expected one of: open, edit, commit, cite, dwell, skip")
    })?;
    let mut path = OwnString::new_in(alloc);
    let _ = path.try_push_str(path_raw);

    Ok(CliOutcome::Signal(SignalArgs {
        action,
        kind,
        path,
        query,
        actor,
        format,
        signals_path,
    }))
}

fn next_val<'s, 'a>(
    args: &[&'s str],
    i: &mut usize,
    inline: Option<&'s str>,
    flag: &str,
    alloc: SharedAlloc<'a>,
) -> Result<&'s str, CliError<'a>> {
    if let Some(v) = inline {
        return Ok(v);
    }
    if *i + 1 < args.len() {
        *i += 1;
        Ok(args[*i])
    } else {
        Err(cli_err(alloc, flag, "requires a value"))
    }
}

fn parse_usize<'a>(v: &str, flag: &str, alloc: SharedAlloc<'a>) -> Result<usize, CliError<'a>> {
    v.parse::<usize>().map_err(|_| cli_err(alloc, flag, "expected non-negative integer"))
}

fn parse_u32<'a>(v: &str, flag: &str, alloc: SharedAlloc<'a>) -> Result<u32, CliError<'a>> {
    v.parse::<u32>().map_err(|_| cli_err(alloc, flag, "expected non-negative integer"))
}

fn parse_u64<'a>(v: &str, flag: &str, alloc: SharedAlloc<'a>) -> Result<u64, CliError<'a>> {
    v.parse::<u64>().map_err(|_| cli_err(alloc, flag, "expected non-negative integer"))
}

fn cli_err<'a>(alloc: SharedAlloc<'a>, subject: &str, detail: &str) -> CliError<'a> {
    let mut message = OwnString::new_in(alloc);
    let _ = write!(message, "{subject}: {detail}");
    CliError { message }
}
