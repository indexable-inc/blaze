//! Single source of truth for the `blaze` CLI ([`BLAZE_APP`]): commands, aliases, renamed
//! commands, flags, options, positionals, possible values, value hints, dynamic completers,
//! help text, usage lines, man pages, and shell completions (Rule 30: one primitive, `bstd::cli`).

use core::fmt;

use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
pub use bstd::cli::CommandSpec;
pub use bstd::cli::complete::{CompleteTarget, resolve_complete_target};
use bstd::cli::{
    FlagSpec, OptSpec, PositionalSpec, PossibleValue, RenamedSpec, SubcommandSpec,
    ValueCompleter, ValueHint,
};

use crate::{CliSpec, FlagSpec as CompletionFlag, SpecSource, SubcommandSpec as CompletionSubcommand};

/// Resolve normalized shell words including the cursor word. A positional
/// target hides the resolver's `after_double_dash` bit. Only in that state
/// does a flag-shaped cursor word also resolve as positional.
pub fn resolve_blaze_target<'a>(words: &mut [&'a str]) -> Option<CompleteTarget<'a>> {
    let index = words.len().checked_sub(1)?;
    let target = resolve_complete_target(&BLAZE_APP, words, index);
    if matches!(target, CompleteTarget::Positional { .. }) {
        let prefix = core::mem::replace(words.last_mut()?, "--");
        let probe = resolve_complete_target(&BLAZE_APP, words, index);
        *words.last_mut()? = prefix;
        if matches!(probe, CompleteTarget::Positional { .. }) {
            return None;
        }
    }
    Some(target)
}

// ---------------------------------------------------------------------------
// Shared static value sets & dynamic completers
// ---------------------------------------------------------------------------

const COLOR_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "auto", help: "Colorize when writing to a terminal", .. },
    PossibleValue { name: "always", help: "Always emit ANSI colors", .. },
    PossibleValue { name: "never", help: "Disable ANSI colors", .. },
];

const VIEW_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "person", help: "Human-readable diagnostic frames", .. },
    PossibleValue { name: "agent", help: "Compact structured lines for agents", .. },
    PossibleValue { name: "json", help: "Machine-readable JSON output", .. },
];

const POWER_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "auto", help: "Automatic power and QoS policy", .. },
    PossibleValue { name: "eco", help: "Energy-saving power and QoS policy", .. },
    PossibleValue { name: "max", help: "Maximum-performance power and QoS policy", .. },
];

const CI_FORMAT_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "auto", help: "Detect CI environment automatically", .. },
    PossibleValue { name: "plain", help: "Plain text CI report", .. },
    PossibleValue { name: "github", help: "GitHub Actions workflow annotations", .. },
];

const TODO_FORMAT_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "btab", help: "Blaze tabular format", .. },
    PossibleValue { name: "tab", help: "Tab-separated values", .. },
    PossibleValue { name: "json", help: "JSON todo artifact", .. },
];

const DRIVER_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "ready", help: "Incremental forward-wake ready driver", .. },
    PossibleValue { name: "phases", help: "Full phase-ordered check driver", .. },
];

const BLOCK_SCOPES_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "bodies", help: "Per-body block scopes", .. },
    PossibleValue { name: "modules", help: "Crate-level module block scopes", .. },
];

const SHELL_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "fish", help: "Fish shell completions", .. },
    PossibleValue { name: "nushell", help: "Nushell completions", .. },
    PossibleValue { name: "nu", help: "Nushell alias", hidden: true },
    PossibleValue { name: "bash", help: "GNU Bash completions", .. },
    PossibleValue { name: "zsh", help: "Zsh completions", .. },
];

const STORE_ACTION_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "usage", help: "Visualize Blaze home and store disk usage (default)", .. },
    PossibleValue { name: "publish", help: "Publish signed toolchain records to a folder origin", .. },
];

const STORE_BY_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "hybrid", help: "Top-level $BLAZE_HOME buckets + store/ by record kind (default)", .. },
    PossibleValue { name: "kind", help: "Aggregate store records and home buckets by semantic kind", .. },
    PossibleValue { name: "path", help: "Filesystem directory hierarchy under $BLAZE_HOME", .. },
    PossibleValue { name: "crate", help: "Group store, source, and PGO usage by crate or shelf bucket", .. },
];

const TOP_FORMAT_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "tui", help: "Interactive full-screen btop-style monitor (TTY default)", .. },
    PossibleValue { name: "tab", help: "Compact LLM-first blaze-tab table (non-TTY / --once default)", .. },
    PossibleValue { name: "json", help: "Machine-readable deterministic JSON snapshot", .. },
];

const TOP_THEME_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "gruvbox", help: "Gruvbox Material warm sunset (default)", .. },
    PossibleValue { name: "tokyo", help: "Tokyo Night", .. },
    PossibleValue { name: "catppuccin", help: "Catppuccin Mocha", .. },
    PossibleValue { name: "nord", help: "Nord", .. },
    PossibleValue { name: "mono", help: "Monochrome (bold/dim only, zero hue escapes)", .. },
];

const TOP_SORT_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "cpu", help: "Sort by aggregate CPU% (default)", .. },
    PossibleValue { name: "footprint", help: "Sort by physical memory footprint", .. },
    PossibleValue { name: "io", help: "Sort by disk I/O throughput", .. },
    PossibleValue { name: "pid", help: "Sort by OS process ID", .. },
    PossibleValue { name: "uptime", help: "Sort by command uptime", .. },
];

const TARGET_TRIPLE_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "aarch64-apple-darwin", help: "Apple Silicon macOS (Mach-O)", .. },
    PossibleValue { name: "aarch64-unknown-linux-gnu", help: "ARM64 Linux glibc (ELF64)", .. },
    PossibleValue { name: "x86_64-unknown-linux-gnu", help: "x86-64 Linux glibc (ELF64)", .. },
    PossibleValue { name: "aarch64-pc-windows-msvc", help: "ARM64 Windows MSVC (COFF-PE32+)", .. },
    PossibleValue { name: "x86_64-pc-windows-msvc", help: "x86-64 Windows MSVC (COFF-PE32+)", .. },
    PossibleValue { name: "native", help: "Host target triple alias", hidden: true },
];

const EMIT_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "jit", help: "Lazy JIT CodeRecords in store + persisted PGO (default)", .. },
    PossibleValue { name: "precompiled", help: "Eager parallel CodeRecords in store, zero AOT linking", .. },
    PossibleValue { name: "bundle", help: "Self-contained portable CodeRecord bundle + PGO hot tier", .. },
    PossibleValue {
        name: "standalone",
        help: "Standalone native Mach-O/ELF executable (full link on --release, incremental on dev)",
        ..
    },
    PossibleValue {
        name: "standalone:full",
        help: "Standalone native executable with forced full link",
        hidden: true,
        ..
    },
    PossibleValue {
        name: "standalone:incremental",
        help: "Standalone native executable with incremental delta patch link",
        hidden: true,
        ..
    },
];

const LTO_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue {
        name: "thin",
        help: "Item-incremental ThinLTO reusing cached optimized CodeRecords for unchanged functions (default)",
        ..
    },
    PossibleValue {
        name: "full",
        help: "Whole-program LTO + ICF across all reachable functions (for explicit releases/benchmarks)",
        ..
    },
];

const BUNDLE_SCOPE_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue {
        name: "hot",
        help: "Embed PGO-hot functions and entry roots in a standalone executable (default when `--bundle` has no value). Calling an omitted function exits 127.",
        ..
    },
    PossibleValue {
        name: "all",
        help: "Embed all reachable JIT code in a self-contained portable executable",
        ..
    },
];

const ON_FAILURE_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue {
        name: "keep-going",
        help: "Keep scanning all remaining reachable symbols/tests after a failure or panic and emit a deduplicated crash report (default)",
        ..
    },
    PossibleValue {
        name: "fail-fast",
        help: "Abort immediately on the first failing or panicking symbol/test",
        ..
    },
];

const ON_FAILURE_OPT: OptSpec<'static> = OptSpec {
    long: "on-failure",
    value_name: "POLICY",
    help: "Explicit abort policy on failure/panic (`keep-going` default, `fail-fast`)",
    possible_values: ON_FAILURE_VALUES,
    ..
};

const REPL_EDITION_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "blaze-2026.11", help: "Blaze 2026.11 edition (implicit bstd prelude)", .. },
    PossibleValue { name: "2024", help: "Standard Rust 2024 edition", .. },
];

const TARGET_TRIPLES: OptSpec<'static> = OptSpec {
    long: "target",
    value_name: "TRIPLE",
    multiple: true,
    value_delimiter: Some(','),
    help: "Target triple (repeat or separate with commas; defaults to host)",
    possible_values: TARGET_TRIPLE_VALUES,
    ..
};

const TARGET_COMPLETERS: &[ValueCompleter<'static>] = &[
    ValueCompleter::Prefixed { prefix: "github:", kind: "github-repo" },
    ValueCompleter::Dynamic { kind: "run-target" },
];

const WORKSPACE_PACKAGE_COMPLETERS: &[ValueCompleter<'static>] = &[
    ValueCompleter::Dynamic { kind: "workspace-package" },
];

const WORKSPACE_BIN_COMPLETERS: &[ValueCompleter<'static>] = &[
    ValueCompleter::Dynamic { kind: "workspace-bin" },
];

const GRANT_SHORTHAND_COMPLETERS: &[ValueCompleter<'static>] = &[
    ValueCompleter::Dynamic { kind: "grant-shorthand" },
];

const EXPLAIN_CODE_COMPLETERS: &[ValueCompleter<'static>] = &[
    ValueCompleter::Dynamic { kind: "explain-code" },
];

const BLAZE_COMMAND_COMPLETERS: &[ValueCompleter<'static>] = &[
    ValueCompleter::Dynamic { kind: "blaze-command" },
];

// ---------------------------------------------------------------------------
// Shared positional specs
// ---------------------------------------------------------------------------

const TARGET_DIR_POSITIONAL: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "TARGET",
    help: "Checkout directory, local `.rs` file, `github:owner/repo[@rev]`, or `~<query>` package",
    value_hint: ValueHint::DirPath,
    completers: TARGET_COMPLETERS,
    ..
}];

const DIR_POSITIONAL: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "DIR",
    help: "Workspace or package directory (defaults to current directory)",
    value_hint: ValueHint::DirPath,
    ..
}];

// ---------------------------------------------------------------------------
// Subcommand specifications
// ---------------------------------------------------------------------------

const CHECK_FLAGS: &[FlagSpec<'static>] = &[
    NO_REFLECT_PATCHES,
    NO_PATCHES,
    FlagSpec {
        long: "verify",
        help: "Run in-process CIC formal verification on #[blaze::theorem] and requires/ensures contracts after check",
        ..
    },
    FlagSpec {
        long: "no-verify",
        help: "Skip automatic proof-carrying verification during `blaze check` (verification is on by default for files with contracts/refinements/proofs)",
        ..
    },
    FlagSpec { long: "each", help: "Report each body individually", .. },
    FlagSpec {
        long: "allow-unsafe",
        help: "Allow `unsafe` code without failing capability checks",
        ..
    },
    FlagSpec {
        long: "verbose",
        short: Some('v'),
        help: "Print verbose diagnostic notes (including cfg-excluded files)",
        ..
    },
    FlagSpec { long: "stats", help: "Print telemetry summary at exit", .. },
    FlagSpec { long: "offline", help: "Run without accessing the network", .. },
    FlagSpec {
        long: "names-oracle",
        help: "Run differential names verification oracle",
        hidden: true,
        ..
    },
];

const CHECK_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "manifest-path",
        value_name: "PATH",
        help: "Path to Cargo.toml relative to repository root (keeps `..` path deps inside anchor)",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "package",
        short: Some('p'),
        value_name: "SPEC",
        multiple: true,
        help: "Package or query selector to check (e.g. `blaze-*`, `deps(foo)`, `changed()`)",
        completers: WORKSPACE_PACKAGE_COMPLETERS,
        ..
    },
    TARGET_TRIPLES,
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Colorize diagnostics",
        possible_values: COLOR_VALUES,
        ..
    },
    OptSpec {
        long: "view",
        value_name: "MODE",
        help: "Diagnostic output format",
        possible_values: VIEW_VALUES,
        ..
    },
    OptSpec {
        long: "fix",
        value_name: "SELECTOR",
        help: "Apply fixes (id, code, path, or all)",
        rest_until_flag: true,
        ..
    },
    OptSpec { long: "workers", value_name: "N", help: "Maximum concurrent workers", .. },
    OptSpec {
        long: "power",
        value_name: "MODE",
        help: "Power and QoS policy (auto, eco, max)",
        possible_values: POWER_VALUES,
        ..
    },
    OptSpec {
        long: "status-every",
        value_name: "SECS",
        help: "Emit periodic progress lines",
        ..
    },
    OptSpec {
        long: "origin",
        value_name: "ORIGIN",
        help: "Shared remote or folder record origin",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "origin-key",
        value_name: "HEX",
        help: "Trusted Ed25519 public key for origin",
        ..
    },
    OptSpec {
        long: "remote-cache",
        value_name: "URL",
        help: "Zero-tarball streaming Remote CAS URL (or set BLAZE_REMOTE_CACHE)",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "driver",
        value_name: "DRIVER",
        help: "Force the check driver; an error if it cannot serve the edit",
        hidden: true,
        possible_values: DRIVER_VALUES,
        ..
    },
    OptSpec {
        long: "block-scopes",
        value_name: "SCOPE",
        help: "Block scope resolution strategy",
        hidden: true,
        possible_values: BLOCK_SCOPES_VALUES,
        ..
    },
];

const CHECK_CMD: CommandSpec<'static> = CommandSpec {
    name: "check",
    about: "Check and lint a workspace incrementally",
    usage_args: "[dir] [options]",
    flags: CHECK_FLAGS,
    opts: CHECK_OPTS,
    positionals: TARGET_DIR_POSITIONAL,
    accepts_passthrough: false,
    ..
};

const BUILD_FLAGS: &[FlagSpec<'static>] = &[
    NO_REFLECT_PATCHES,
    NO_PATCHES,
    FlagSpec {
        long: "fast-dev",
        help: "Fast dev codegen (-O0): skip expensive multi-pass optimization on cold/dev functions",
        ..
    },
    FlagSpec {
        long: "jit",
        help: "Build a fast slot-based JIT + persisted PGO executable (default; primary path)",
        ..
    },
    FlagSpec {
        long: "compile-all",
        help: "Eagerly compile all reachable functions to CodeRecords in parallel (JIT, no AOT linking)",
        ..
    },
    FlagSpec {
        long: "aot-experimental",
        help: "Experimental: opt-in standalone Mach-O/ELF native binary export via ThinLTO + linking (no blaze runtime needed; default is lazy slot-based JIT + persisted PGO)",
        ..
    },
    FlagSpec {
        long: "incremental-link",
        help: "Enable padded-slot + GOT incremental AOT linking even with `--release` (on by default for non-release AOT builds; `--release` alone emits compact zero-overhead direct-call binaries)",
        ..
    },
    FlagSpec {
        long: "opt-all",
        help: "Optimize all functions with the optimizing backend in `--aot-experimental` (default optimizes hot/PGO paths only)",
        ..
    },
    FlagSpec {
        long: "release",
        short: Some('r'),
        help: "With `--aot-experimental`, emit a compact zero-overhead direct-call release binary (no padding/GOT indirection unless `--incremental-link` is also passed)",
        ..
    },
    FlagSpec { long: "allow-unsafe", help: "Allow `unsafe` code in the built program", .. },
    FlagSpec { long: "stats", help: "Print telemetry summary at exit", .. },
    FlagSpec { long: "offline", help: "Run without accessing the network", .. },
    FlagSpec {
        long: "verbose",
        short: Some('v'),
        help: "Print verbose diagnostic notes (including cfg-excluded files)",
        hidden: true,
        ..
    },
    FlagSpec {
        long: "names-oracle",
        help: "Run differential names verification oracle",
        hidden: true,
        ..
    },
];

const STACK_PROTECTOR: OptSpec<'static> = OptSpec {
    long: "stack-protector",
    value_name: "MODE",
    default: Some("none"),
    help: "Stack protection mode (only none is currently available for this command)",
    possible_values: &[
        PossibleValue { name: "none", .. },
        PossibleValue { name: "strong", hidden: true, .. },
        PossibleValue { name: "all", hidden: true, .. },
    ],
    ..
};

const BUILD_OPTS: &[OptSpec<'static>] = &[
    STACK_PROTECTOR,
    OptSpec {
        long: "emit",
        value_name: "MODE",
        help: "Canonical build output mode (`jit`, `precompiled`, `bundle`, `standalone`); prefer `blaze repl` / `blaze eval` for multi-crate pipelines",
        possible_values: EMIT_VALUES,
        ..
    },
    OptSpec {
        long: "bundle",
        value_name: "SCOPE",
        default_missing_value: Some("hot"),
        help: "Bundle JIT code into a standalone executable (`hot` default: hot functions and entry roots; `all`: every reachable function)",
        possible_values: BUNDLE_SCOPE_VALUES,
        ..
    },
    ON_FAILURE_OPT,
    OptSpec {
        long: "lto",
        value_name: "MODE",
        help: "Standalone AOT LTO mode (`thin` default item-incremental, `full` whole-program LTO + ICF)",
        possible_values: LTO_VALUES,
        ..
    },
    OptSpec {
        long: "manifest-path",
        value_name: "PATH",
        help: "Path to Cargo.toml relative to repository root (keeps `..` path deps inside anchor)",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "package",
        short: Some('p'),
        value_name: "SPEC",
        multiple: true,
        help: "Package or query selector to build (e.g. `blaze-*`, `deps(foo)`, `changed()`)",
        completers: WORKSPACE_PACKAGE_COMPLETERS,
        ..
    },
    OptSpec {
        long: "bin",
        value_name: "NAME",
        help: "Binary target to build",
        completers: WORKSPACE_BIN_COMPLETERS,
        ..
    },
    OptSpec {
        long: "grants",
        value_name: "SPEC",
        multiple: true,
        help: "Capability grants policy (inline `{...}`, `@file.json`, or `@-`)",
        ..
    },
    OptSpec {
        long: "grant",
        value_name: "SPEC",
        multiple: true,
        help: "Grant a capability shorthand (e.g. `all`, `net`, `fs=ro:.`, `time`)",
        completers: GRANT_SHORTHAND_COMPLETERS,
        ..
    },
    TARGET_TRIPLES,
    OptSpec {
        long: "output",
        short: Some('o'),
        value_name: "PATH",
        help: "Destination executable path",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec { long: "out", hidden: true, value_name: "PATH", value_hint: ValueHint::FilePath, .. },
    OptSpec {
        long: "out-dir",
        value_name: "DIR",
        help: "Destination directory (multiple targets use DIR/<target>/<bin>; default: target/blaze)",
        value_hint: ValueHint::DirPath,
        ..
    },
    OptSpec {
        long: "pgo-profile",
        value_name: "PATH",
        help: "Portable join-semilattice `.blzpgo` profile to merge into build PGO weights",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "emit-stream-bundle",
        value_name: "DIR",
        help: "Emit startup-priority BZST01 chunked streaming bundle and monorepo-index.bzmi into DIR",
        value_hint: ValueHint::DirPath,
        ..
    },
    OptSpec {
        long: "remote-cache",
        value_name: "URL",
        help: "Zero-tarball streaming Remote CAS URL (or set BLAZE_REMOTE_CACHE)",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec { long: "workers", value_name: "N", help: "Maximum concurrent workers", .. },
    OptSpec {
        long: "power",
        value_name: "MODE",
        help: "Power and QoS policy (auto, eco, max)",
        possible_values: POWER_VALUES,
        ..
    },
    OptSpec { long: "status-every", value_name: "SECS", help: "Emit periodic non-TTY build progress lines", .. },
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Colorize diagnostics",
        hidden: true,
        possible_values: COLOR_VALUES,
        ..
    },
    OptSpec {
        long: "view",
        value_name: "MODE",
        help: "Diagnostic output format",
        hidden: true,
        possible_values: VIEW_VALUES,
        ..
    },
    OptSpec {
        long: "origin",
        value_name: "ORIGIN",
        help: "Shared remote or folder record origin",
        hidden: true,
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "origin-key",
        value_name: "HEX",
        help: "Trusted Ed25519 public key for origin",
        hidden: true,
        ..
    },
    OptSpec {
        long: "driver",
        value_name: "DRIVER",
        help: "Force the check driver; an error if it cannot serve the edit",
        hidden: true,
        possible_values: DRIVER_VALUES,
        ..
    },
    OptSpec {
        long: "block-scopes",
        value_name: "SCOPE",
        help: "Block scope resolution strategy",
        hidden: true,
        possible_values: BLOCK_SCOPES_VALUES,
        ..
    },
];

const BUILD_CMD: CommandSpec<'static> = CommandSpec {
    name: "build",
    about: "Build an executable (`--emit=jit|precompiled|bundle|standalone` or strict BuildSpec JSON `{...}`; use `blaze repl` / `blaze eval` for multi-crate pipelines)",
    usage_args: "[dir|'{...}'] [--emit=<jit|precompiled|bundle|standalone>] [options]",
    flags: BUILD_FLAGS,
    opts: BUILD_OPTS,
    positionals: TARGET_DIR_POSITIONAL,
    examples: &[
        "blaze build --emit=precompiled -p app",
        "blaze build '{\"packages\":[\"app\"],\"emit\":\"precompiled\",\"profile\":\"release\"}'",
        "blaze eval 'crates.rdeps(\"blaze-flow\").where(|c| !c.is_proc_macro).build(.{ emit: Precompiled, profile: Release })'",
    ],
    accepts_passthrough: false,
    ..
};

const PATCH_FLAGS: &[FlagSpec<'static>] = &[
    NO_REFLECT_PATCHES,
    FlagSpec {
        long: "quiet",
        short: Some('q'),
        help: "Do not print patch summary lines",
        ..
    },
    FlagSpec {
        long: "emit-only",
        help: "Write the `BZOV01` overlay file without executing `<TARGET_BIN>`",
        ..
    },
    FlagSpec {
        long: "no-activate-got",
        help: "Do not activate GOT trampoline stubs in `<TARGET_BIN>` for functions still in-slot",
        ..
    },
    FlagSpec {
        long: "opt-all",
        help: "Optimize dirty functions with the optimizing backend before emitting the overlay",
        ..
    },
    FlagSpec { long: "allow-unsafe", help: "Allow `unsafe` code in the workspace", .. },
    FlagSpec { long: "stats", help: "Print telemetry summary at exit", .. },
    FlagSpec { long: "offline", help: "Run without accessing the network", .. },
];

const PATCH_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "manifest-path",
        value_name: "PATH",
        help: "Path to Cargo.toml relative to repository root",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "package",
        short: Some('p'),
        value_name: "SPEC",
        multiple: true,
        help: "Package to compile dirty functions from",
        completers: WORKSPACE_PACKAGE_COMPLETERS,
        ..
    },
    OptSpec {
        long: "bin",
        value_name: "NAME",
        help: "Binary target matching `<TARGET_BIN>`",
        ..
    },
    OptSpec {
        long: "slots",
        value_name: "PATH",
        help: "Explicit baseline `.blaze-slots` sidecar path (defaults to `<TARGET_BIN>.blaze-slots`)",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "overlay-out",
        value_name: "PATH",
        help: "Output `.bzov` overlay path (defaults to `<TARGET_BIN>.bzov`)",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Colorize diagnostics",
        possible_values: COLOR_VALUES,
        ..
    },
    OptSpec {
        long: "view",
        value_name: "MODE",
        help: "Diagnostic output format",
        possible_values: VIEW_VALUES,
        ..
    },
    OptSpec { long: "workers", value_name: "N", help: "Maximum concurrent workers", .. },
    OptSpec {
        long: "origin",
        value_name: "ORIGIN",
        help: "Shared remote or folder record origin",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "origin-key",
        value_name: "HEX",
        help: "Trusted Ed25519 public key for origin",
        ..
    },
];

const PATCH_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "TARGET_BIN",
    help: "Baseline incremental AOT executable to patch and launch with `BLAZE_OVERLAY`",
    value_hint: ValueHint::FilePath,
    required: true,
    ..
}];

const PATCH_CMD: CommandSpec<'static> = CommandSpec {
    name: "patch",
    about: "Compile dirty workspace functions into a `BZOV01` GOT-overlay against an existing AOT binary and launch it",
    usage_args: "<target-bin> [options] [-- <args>...]",
    flags: PATCH_FLAGS,
    opts: PATCH_OPTS,
    positionals: PATCH_POSITIONALS,
    accepts_passthrough: true,
    ..
};

const RUN_FLAGS: &[FlagSpec<'static>] = &[
    NO_REFLECT_PATCHES,
    NO_PATCHES,
    FlagSpec {
        long: "quiet",
        short: Some('q'),
        help: "Do not print status lines",
        ..
    },
    FlagSpec { long: "allow-unsafe", help: "Allow `unsafe` code in the run program", .. },
    FlagSpec {
        long: "from-source",
        help: "Skip prebuilt artifact probes and compile cleanly from source via Blaze JIT",
        ..
    },
    FlagSpec {
        long: "require-attested",
        help: "Require a GitHub Actions OIDC SLSA v1 attested prebuilt artifact (refuse local fallback)",
        ..
    },
    FlagSpec {
        long: "allow-all",
        help: "Disable capability sandbox restrictions (allow FS, net, env, and subprocesses)",
        ..
    },
    FlagSpec {
        long: "live",
        help: "Watch workspace sources and atomically hot-patch edited functions in the running process",
        ..
    },
    FlagSpec {
        long: "hot",
        help: "Alias for --live (watch and hot-patch edited functions in place)",
        hidden: true,
        ..
    },
    FlagSpec { long: "open", help: "Open Explore viewer in browser", .. },
    FlagSpec { long: "stats", help: "Print telemetry summary at exit", .. },
    FlagSpec { long: "offline", help: "Run without accessing the network", .. },
    FlagSpec { long: "refresh", help: "Resolve a GitHub ref again before running (default cache lifetime 5 minutes)", .. },
    FlagSpec {
        long: "verbose",
        short: Some('v'),
        help: "Print verbose diagnostic notes (including cfg-excluded files)",
        ..
    },
    FlagSpec { long: "each", help: "Report each body individually", hidden: true, .. },
    FlagSpec {
        long: "names-oracle",
        help: "Run differential names verification oracle",
        hidden: true,
        ..
    },
];

const RUN_OPTS: &[OptSpec<'static>] = &[
    STACK_PROTECTOR,
    OptSpec {
        long: "manifest-path",
        value_name: "PATH",
        help: "Path to Cargo.toml relative to repository root (keeps `..` path deps inside anchor)",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "package",
        short: Some('p'),
        value_name: "SPEC",
        multiple: true,
        help: "Package or query selector to run (e.g. `blaze-*`, `deps(foo)`, `changed()`)",
        completers: WORKSPACE_PACKAGE_COMPLETERS,
        ..
    },
    OptSpec {
        long: "bin",
        value_name: "NAME",
        help: "Binary target to run",
        completers: WORKSPACE_BIN_COMPLETERS,
        ..
    },
    OptSpec {
        long: "grants",
        value_name: "SPEC",
        multiple: true,
        help: "Capability grants policy (inline `{...}`, `@file.json`, or `@-`)",
        ..
    },
    OptSpec {
        long: "grant",
        value_name: "SPEC",
        multiple: true,
        help: "Grant a capability (`all`, `net`, `fs=ro:.`, or `<param>=whole`)",
        completers: GRANT_SHORTHAND_COMPLETERS,
        ..
    },
    OptSpec {
        long: "pgo-profile",
        value_name: "PATH",
        help: "Portable join-semilattice `.blzpgo` profile to merge into JIT PGO weights",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "allow-read",
        value_name: "PATHS",
        multiple: true,
        help: "Allow read access to comma-separated filesystem paths in the capability sandbox",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "allow-write",
        value_name: "PATHS",
        multiple: true,
        help: "Allow write access to comma-separated filesystem paths in the capability sandbox",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "allow-net",
        value_name: "HOSTS",
        multiple: true,
        help: "Allow network access to comma-separated hosts, `*.domain`, `loopback`, or CIDRs",
        ..
    },
    OptSpec {
        long: "allow-env",
        value_name: "VARS",
        multiple: true,
        help: "Allow reading comma-separated environment variable names",
        ..
    },
    OptSpec {
        long: "allow-run",
        value_name: "EXES",
        multiple: true,
        help: "Allow spawning comma-separated executable names",
        ..
    },
    OptSpec {
        long: "remote-cache",
        value_name: "URL",
        help: "Zero-tarball streaming Remote CAS URL (or set BLAZE_REMOTE_CACHE)",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "peer",
        value_name: "URL",
        multiple: true,
        help: "P2P chunk swarm peer URL for streaming `blaze run` (or set BLAZE_PEERS)",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec { long: "workers", value_name: "N", help: "Maximum concurrent workers", .. },
    OptSpec {
        long: "power",
        value_name: "MODE",
        help: "Power and QoS policy (auto, eco, max)",
        possible_values: POWER_VALUES,
        ..
    },
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Colorize diagnostics",
        hidden: true,
        possible_values: COLOR_VALUES,
        ..
    },
    OptSpec {
        long: "view",
        value_name: "MODE",
        help: "Diagnostic output format",
        hidden: true,
        possible_values: VIEW_VALUES,
        ..
    },
    OptSpec {
        long: "status-every",
        value_name: "SECS",
        help: "Emit periodic progress lines",
        hidden: true,
        ..
    },
    OptSpec {
        long: "origin",
        value_name: "ORIGIN",
        help: "Shared remote or folder record origin",
        hidden: true,
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "origin-key",
        value_name: "HEX",
        help: "Trusted Ed25519 public key for origin",
        hidden: true,
        ..
    },
    OptSpec {
        long: "driver",
        value_name: "DRIVER",
        help: "Force the check driver; an error if it cannot serve the edit",
        hidden: true,
        possible_values: DRIVER_VALUES,
        ..
    },
    OptSpec {
        long: "block-scopes",
        value_name: "SCOPE",
        help: "Block scope resolution strategy",
        hidden: true,
        possible_values: BLOCK_SCOPES_VALUES,
        ..
    },
];

const RUN_CMD: CommandSpec<'static> = CommandSpec {
    name: "run",
    about: "Compile what is reached and run a binary (slot-based JIT + persisted PGO)",
    usage_args: "[dir] [options] [-- <program args>...]",
    flags: RUN_FLAGS,
    opts: RUN_OPTS,
    positionals: TARGET_DIR_POSITIONAL,
    accepts_passthrough: true,
    ..
};

const NO_REFLECT_PATCHES: FlagSpec<'static> = FlagSpec {
    long: "no-reflect-patches",
    help: "Disable built-in ecosystem patches for proc macros and build scripts",
    ..
};

const NO_PATCHES: FlagSpec<'static> = FlagSpec {
    long: "no-patches",
    help: "Alias for --no-reflect-patches",
    ..
};

const TEST_FLAGS: &[FlagSpec<'static>] = &[
    NO_REFLECT_PATCHES,
    NO_PATCHES,
    FlagSpec { long: "affected", help: "Run only tests transitively affected by changed items (default smart mode)", .. },
    FlagSpec { long: "all", help: "Force rerun of all selected tests regardless of affected cone or cached passes", .. },
    FlagSpec { long: "lib", help: "Test only this package's library unit tests", .. },
    FlagSpec { long: "doc", help: "Test only this package's library documentation", .. },
    FlagSpec { long: "inventory", help: "Emit JSON inventory before running tests, then inventory_complete after doctests (v1)", .. },
    FlagSpec { long: "fail-fast", help: "Stop starting new tests after the first failure", .. },
    FlagSpec { long: "no-fail-fast", help: "Run all selected tests regardless of failures (default)", .. },
    FlagSpec { long: "allow-unsafe", help: "Allow `unsafe` code in tests", .. },
    FlagSpec { long: "stats", help: "Print telemetry summary at exit", .. },
    FlagSpec { long: "offline", help: "Run without accessing the network", .. },
    FlagSpec {
        long: "verbose",
        short: Some('v'),
        help: "Print verbose diagnostic notes (including cfg-excluded files)",
        ..
    },
    FlagSpec { long: "each", help: "Report each body individually", hidden: true, .. },
    FlagSpec {
        long: "names-oracle",
        help: "Run differential names verification oracle",
        hidden: true,
        ..
    },
];

const TEST_OPTS: &[OptSpec<'static>] = &[
    STACK_PROTECTOR,
    ON_FAILURE_OPT,
    OptSpec {
        long: "manifest-path",
        value_name: "PATH",
        help: "Path to Cargo.toml relative to repository root (keeps `..` path deps inside anchor)",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "package",
        short: Some('p'),
        value_name: "SPEC",
        multiple: true,
        help: "Package or query selector to test (e.g. `blaze-*`, `deps(foo)`, `changed()`)",
        completers: WORKSPACE_PACKAGE_COMPLETERS,
        ..
    },
    OptSpec {
        long: "bin",
        value_name: "NAME",
        multiple: true,
        help: "Test only the specified binary target",
        completers: WORKSPACE_BIN_COMPLETERS,
        ..
    },
    OptSpec {
        long: "test",
        value_name: "NAME",
        multiple: true,
        help: "Test only the specified integration test target",
        ..
    },
    OptSpec {
        long: "grants",
        value_name: "SPEC",
        multiple: true,
        help: "Capability grants policy (inline `{...}`, `@file.json`, or `@-`)",
        ..
    },
    OptSpec {
        long: "grant",
        value_name: "SPEC",
        multiple: true,
        help: "Grant a capability (`all`, `net`, `fs=ro:.`, or `<param>=whole`)",
        completers: GRANT_SHORTHAND_COMPLETERS,
        ..
    },
    OptSpec {
        long: "remote-cache",
        value_name: "URL",
        help: "Zero-tarball streaming Remote CAS URL (or set BLAZE_REMOTE_CACHE)",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec { long: "workers", value_name: "N", help: "Maximum concurrent workers", .. },
    OptSpec {
        long: "power",
        value_name: "MODE",
        help: "Power and QoS policy (auto, eco, max)",
        possible_values: POWER_VALUES,
        ..
    },
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Colorize diagnostics",
        hidden: true,
        possible_values: COLOR_VALUES,
        ..
    },
    OptSpec {
        long: "view",
        value_name: "MODE",
        help: "Diagnostic output format",
        hidden: true,
        possible_values: VIEW_VALUES,
        ..
    },
    OptSpec {
        long: "status-every",
        value_name: "SECS",
        help: "Emit periodic progress lines",
        hidden: true,
        ..
    },
    OptSpec {
        long: "origin",
        value_name: "ORIGIN",
        help: "Shared remote or folder record origin",
        hidden: true,
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "origin-key",
        value_name: "HEX",
        help: "Trusted Ed25519 public key for origin",
        hidden: true,
        ..
    },
    OptSpec {
        long: "driver",
        value_name: "DRIVER",
        help: "Force the check driver; an error if it cannot serve the edit",
        hidden: true,
        possible_values: DRIVER_VALUES,
        ..
    },
    OptSpec {
        long: "block-scopes",
        value_name: "SCOPE",
        help: "Block scope resolution strategy",
        hidden: true,
        possible_values: BLOCK_SCOPES_VALUES,
        ..
    },
];

const TEST_CMD: CommandSpec<'static> = CommandSpec {
    name: "test",
    about: "Run workspace tests incrementally (slot-based JIT + persisted PGO)",
    usage_args: "[dir] [options] [-- <test args>...]",
    flags: TEST_FLAGS,
    opts: TEST_OPTS,
    positionals: TARGET_DIR_POSITIONAL,
    accepts_passthrough: true,
    ..
};

const CI_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "no-test", help: "Skip running tests after check", .. },
    FlagSpec { long: "no-todo", help: "Do not write a CI todo file", .. },
    FlagSpec { long: "fix", help: "Apply automatic fixes before checking", .. },
    FlagSpec { long: "allow-incomplete", help: "Allow unchecked/incomplete items", .. },
];

const CI_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "format",
        value_name: "FORMAT",
        help: "Output format",
        possible_values: CI_FORMAT_VALUES,
        ..
    },
    OptSpec {
        long: "todo",
        value_name: "PATH",
        help: "Path for generated CI todo artifact",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "todo-format",
        value_name: "FORMAT",
        help: "CI todo artifact format",
        possible_values: TODO_FORMAT_VALUES,
        ..
    },
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Colorize output",
        possible_values: COLOR_VALUES,
        ..
    },
    OptSpec { long: "workers", value_name: "N", help: "Maximum concurrent workers", .. },
    OptSpec {
        long: "power",
        value_name: "MODE",
        help: "Power and QoS policy (auto, eco, max)",
        possible_values: POWER_VALUES,
        ..
    },
];

const CI_CMD: CommandSpec<'static> = CommandSpec {
    name: "ci",
    about: "Run CI checks with structured reporting",
    usage_args: "[dir] [options]",
    flags: CI_FLAGS,
    opts: CI_OPTS,
    positionals: DIR_POSITIONAL,
    accepts_passthrough: false,
    ..
};

const INSPECT_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "json", help: "Emit deterministic JSON output", .. },
    FlagSpec { long: "no-docs", help: "Omit inline LSP hover docs and Referenced Docs appendix", .. },
    FlagSpec { long: "no-outline", help: "Omit item outline header", .. },
    FlagSpec { long: "no-types", help: "Skip front2 semantic type inlay hints (outline + docs only)", .. },
    FlagSpec { long: "all-exprs", help: "Include all sub-expressions", .. },
    FlagSpec { long: "no-coercions", help: "Omit coercion hints", .. },
    FlagSpec { long: "no-defaults", help: "Omit defaulted argument hints", .. },
    FlagSpec { long: "no-try", help: "Omit `?` try-site hints", .. },
    FlagSpec { long: "no-bindings", help: "Omit local binding type hints", .. },
];

const INSPECT_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "lines",
        value_name: "START-END",
        help: "Inspect an inclusive 1-based line range (e.g. 10-80 or 42)",
        ..
    },
    OptSpec {
        long: "edition",
        value_name: "EDITION",
        help: "Override Rust edition (2015..2024, blaze-2026.11)",
        ..
    },
];

const INSPECT_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "TARGET",
    help: "File, line slice, or item (`<file.rs[:start-end|::item]>`) to inspect",
    value_hint: ValueHint::AnyPath,
    ..
}];

const INSPECT_CMD: CommandSpec<'static> = CommandSpec {
    name: "inspect",
    about: "View a file, line slice, or item with inline types and LSP-style docs",
    usage_args: "<file.rs[:start-end|::item]> [options]",
    flags: INSPECT_FLAGS,
    opts: INSPECT_OPTS,
    positionals: INSPECT_POSITIONALS,
    accepts_passthrough: false,
    ..
};

const SIZE_CMD: CommandSpec<'static> = CommandSpec {
    name: "size",
    about: "Report binary section and symbol sizes",
    usage_args: "<bin> [--save-baseline <path>] [--diff <baseline>] [--json]",
    flags: &[FlagSpec { long: "json", help: "Emit JSON", .. }],
    opts: &[
        OptSpec { long: "save-baseline", value_name: "PATH", value_hint: ValueHint::FilePath, help: "Save the current report as JSON", .. },
        OptSpec { long: "diff", value_name: "BASELINE", value_hint: ValueHint::FilePath, help: "Compare against a saved report", .. },
    ],
    positionals: &[PositionalSpec { name: "BIN", required: true, value_hint: ValueHint::FilePath, help: "Binary to analyze", .. }],
    ..
};

const DOCTOR_CMD: CommandSpec<'static> = CommandSpec {
    name: "doctor",
    about: "Check store, installation, and filesystem health",
    usage_args: "[--verify-store] [--json]",
    flags: &[
        FlagSpec { long: "verify-store", help: "Verify store segment and record contents", .. },
        FlagSpec { long: "json", help: "Emit JSON", .. },
    ],
    accepts_passthrough: false,
    ..
};

const PROVE_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec {
        long: "validate-lir",
        help: "Run proof-carrying symbolic LIR translation validation on Blaze's optimizer passes",
        ..
    },
    FlagSpec {
        long: "validate-worlds",
        help: "Run self-certifying sans-IO world/state-machine all-runs induction proofs",
        ..
    },
    FlagSpec {
        long: "synthesize",
        help: "Synthesize provably-correct implementations from inline specs via Proof-Carrying CEGIS",
        ..
    },
    FlagSpec {
        long: "verify-language",
        help: "Verify Blaze's 6 machine-checked language safety metatheorems and 3 planted-soundness-hole controls",
        ..
    },
    FlagSpec {
        long: "verify-all",
        help: "Verify Blaze's full stack: language safety, blaze-flow soundness, ARM64/store/scheduler, QF_ABV arrays, self-certifying LIR optimizer, worlds, and CEGIS",
        ..
    },
    FlagSpec {
        long: "tcb-audit",
        help: "Emit a deterministic TCB audit table (blaze-tab/JSON) of every #[blaze::trust], unproven unsafe, extern FFI boundary, and proof coverage summary",
        ..
    },
    FlagSpec {
        long: "no-round-trip",
        help: "Skip fresh-kernel .export re-verification (default: round-trip ON)",
        ..
    },
    FlagSpec { long: "stats", help: "Print summary statistics", .. },
];

const PROVE_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "fuel",
        value_name: "N",
        help: "Deterministic LCF proof search step budget (default 8000)",
        ..
    },
    OptSpec {
        long: "seed",
        value_name: "S",
        help: "Deterministic SplitMix64 seed (default 0)",
        ..
    },
    OptSpec {
        long: "verify-pcc",
        value_name: "FILE",
        help: "Audit a BLAZE-PCC-V1 proof-carrying code file through the zero-trust load-time verifier",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "export-certs",
        value_name: "DIR",
        help: "Write portable Lean 4 .export proof certificates for every proved obligation",
        value_hint: ValueHint::DirPath,
        ..
    },
    OptSpec {
        long: "emit-pcc",
        value_name: "DIR",
        help: "Write canonical BLAZE-PCC-V1 proof-carrying code envelopes into DIR and audit each through the load-time verifier",
        value_hint: ValueHint::DirPath,
        ..
    },
    OptSpec {
        long: "view",
        value_name: "MODE",
        help: "Structured output format",
        possible_values: VIEW_VALUES,
        ..
    },
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Colorize output",
        possible_values: COLOR_VALUES,
        ..
    },
];

const PROVE_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "PATH",
    multiple: true,
    help: "Source file(s) or directory to verify (defaults to current directory)",
    value_hint: ValueHint::AnyPath,
    ..
}];

const PROVE_CMD: CommandSpec<'static> = CommandSpec {
    name: "prove",
    about: "Formally prove #[blaze::theorem], requires/ensures contracts, and LIR passes in-process via Blaze's CIC kernel",
    usage_args: "[path...] [options]",
    flags: PROVE_FLAGS,
    opts: PROVE_OPTS,
    positionals: PROVE_POSITIONALS,
    accepts_passthrough: false,
    ..
};

const WHY_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "TARGET",
    help: "File or item to explain (`<file[::item]>`)",
    value_hint: ValueHint::AnyPath,
    ..
}];

const WHY_CMD: CommandSpec<'static> = CommandSpec {
    name: "why",
    about: "Explain why a file or item was rechecked",
    usage_args: "<file[::item]> [options]",
    flags: CHECK_FLAGS,
    opts: CHECK_OPTS,
    positionals: WHY_POSITIONALS,
    accepts_passthrough: false,
    ..
};

const EXPLAIN_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "CODE",
    help: "Exit status or diagnostic code (omit to list all exit statuses)",
    completers: EXPLAIN_CODE_COMPLETERS,
    ..
}];

const EXPLAIN_CMD: CommandSpec<'static> = CommandSpec {
    name: "explain",
    about: "Explain a diagnostic, lint, or exit status code",
    usage_args: "[code]",
    positionals: EXPLAIN_POSITIONALS,
    accepts_passthrough: false,
    ..
};

const CLEAN_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "store", help: "Also remove the home's shared store", .. },
    FlagSpec { long: "all", help: "Remove checkout state, shared store, and derived caches", .. },
];

const CLEAN_CMD: CommandSpec<'static> = CommandSpec {
    name: "clean",
    about: "Remove checkout state (and --store for home store)",
    usage_args: "[dir] [options]",
    flags: CLEAN_FLAGS,
    positionals: DIR_POSITIONAL,
    accepts_passthrough: false,
    ..
};

const GC_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec {
        long: "dry-run",
        help: "Report what would be compacted or evicted without deleting",
        ..
    },
    FlagSpec {
        long: "all-formats",
        help: "Remove all other-format store directories immediately",
        ..
    },
    FlagSpec {
        long: "background",
        help: "Run at background priority with non-blocking lock",
        ..
    },
];

const GC_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "max-gb",
        value_name: "N",
        help: "Store size budget in GiB (0 = unlimited)",
        ..
    },
    OptSpec {
        long: "max-bytes",
        value_name: "N",
        help: "Store size budget in bytes (0 = unlimited)",
        ..
    },
];

const GC_CMD: CommandSpec<'static> = CommandSpec {
    name: "gc",
    about: "Compact store and evict stale records",
    usage_args: "[options]",
    flags: GC_FLAGS,
    opts: GC_OPTS,
    accepts_passthrough: false,
    ..
};

const PEER_OPTS: &[OptSpec<'static>] = &[
    OptSpec { long: "bind", value_name: "IP:PORT", help: "TCP bind address (e.g. 0.0.0.0:0)", .. },
    OptSpec {
        long: "udp-port",
        value_name: "PORT",
        help: "UDP discovery port (default 41729)",
        ..
    },
    OptSpec { long: "udp-bind", value_name: "IP", help: "UDP discovery bind IP address", .. },
    OptSpec {
        long: "idle-secs",
        value_name: "SECS",
        help: "Exit after idle timeout in seconds (default 1800)",
        ..
    },
    OptSpec {
        long: "segments",
        value_name: "DIR",
        help: "Directory of BZS1/BLPS segments to serve",
        value_hint: ValueHint::DirPath,
        ..
    },
];

const PEER_CMD: CommandSpec<'static> = CommandSpec {
    name: "peer",
    about: "Serve crate and segment records to LAN peers",
    usage_args: "[options]",
    opts: PEER_OPTS,
    accepts_passthrough: false,
    ..
};

const TOOLCHAIN_CMD: CommandSpec<'static> = CommandSpec {
    name: "toolchain",
    about: "Print the pinned Rust toolchain",
    accepts_passthrough: false,
    ..
};

const WARM_TOOLCHAIN_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "fresh", help: "Re-warm toolchain records from scratch", .. },
    FlagSpec { long: "stats", help: "Print telemetry summary at exit", .. },
    FlagSpec { long: "offline", help: "Run without accessing the network", .. },
];

const WARM_TOOLCHAIN_OPTS: &[OptSpec<'static>] = &[
    OptSpec { long: "target", value_name: "TRIPLE", help: "Target triple to pre-warm (defaults to host)", .. },
    OptSpec { long: "workers", value_name: "N", help: "Maximum concurrent workers", .. },
    OptSpec {
        long: "power",
        value_name: "MODE",
        help: "Power and QoS policy (auto, eco, max)",
        possible_values: POWER_VALUES,
        ..
    },
    OptSpec {
        long: "origin",
        value_name: "ORIGIN",
        help: "Shared remote or folder record origin",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "origin-key",
        value_name: "HEX",
        help: "Trusted Ed25519 public key for origin",
        ..
    },
];

const WARM_TOOLCHAIN_CMD: CommandSpec<'static> = CommandSpec {
    name: "warm-toolchain",
    about: "Pre-warm toolchain records and the pinned clang shelf",
    usage_args: "[options]",
    flags: WARM_TOOLCHAIN_FLAGS,
    opts: WARM_TOOLCHAIN_OPTS,
    accepts_passthrough: false,
    ..
};

const SYSROOT_PACK_CMD: CommandSpec<'static> = CommandSpec {
    name: "pack",
    about: "Pack pinned std/bstd sysroot store records into a deterministic BZEX01 bundle",
    usage_args: "--out <PATH> [--target <TRIPLE>] [--cfg <NAME>]",
    opts: &[
        OptSpec {
            long: "out",
            short: Some('o'),
            value_name: "PATH",
            help: "Destination `.bzex01` bundle file path",
            value_hint: ValueHint::FilePath,
            ..
        },
        OptSpec {
            long: "target",
            value_name: "TRIPLE",
            help: "Target triple recorded in bundle metadata (defaults to host)",
            possible_values: TARGET_TRIPLE_VALUES,
            ..
        },
        OptSpec {
            long: "cfg",
            value_name: "NAME",
            default: Some("release"),
            help: "Configuration label recorded in bundle metadata (default: release)",
            ..
        },
    ],
    accepts_passthrough: false,
    ..
};

const SYSROOT_FETCH_CMD: CommandSpec<'static> = CommandSpec {
    name: "fetch",
    about: "Stream, verify, and atomically install a BZEX01 sysroot bundle into ~/.blaze/store",
    usage_args: "[--url <URL> | --file <PATH>] [--target <TRIPLE>] [--cfg <NAME>] [--digest <BLAKE3_HEX>] [--sha256 <SHA256_HEX>] [--quiet]",
    flags: &[FlagSpec {
        long: "quiet",
        short: Some('q'),
        help: "Suppress progress lines on stderr",
        ..
    }],
    opts: &[
        OptSpec {
            long: "url",
            value_name: "URL",
            help: "HTTPS URL of a `.bzex01` sysroot bundle (defaults to public R2 release URL)",
            value_hint: ValueHint::Url,
            ..
        },
        OptSpec {
            long: "file",
            value_name: "PATH",
            help: "Local `.bzex01` sysroot bundle file to stream-verify and install",
            value_hint: ValueHint::FilePath,
            ..
        },
        OptSpec {
            long: "target",
            value_name: "TRIPLE",
            help: "Target triple to fetch and verify against bundle metadata (defaults to host)",
            possible_values: TARGET_TRIPLE_VALUES,
            ..
        },
        OptSpec {
            long: "cfg",
            value_name: "NAME",
            default: Some("release"),
            help: "Expected configuration label in bundle metadata (default: release)",
            ..
        },
        OptSpec {
            long: "digest",
            value_name: "HEX",
            help: "Expected 64-hex BZEX01 bundle BLAKE3 digest (verified before allocating)",
            ..
        },
        OptSpec {
            long: "sha256",
            value_name: "HEX",
            help: "Expected 64-hex SHA-256 digest of the `.bzex01` wire stream (verified before committing)",
            ..
        },
    ],
    accepts_passthrough: false,
    ..
};

const SYSROOT_CMD: CommandSpec<'static> = CommandSpec {
    name: "sysroot",
    about: "Pack or stream-fetch pre-indexed BZEX01 std/bstd sysroot bundles",
    usage_args: "<pack|fetch> [options]",
    subcommands: &[
        SubcommandSpec { name: "pack", about: SYSROOT_PACK_CMD.about, spec: &SYSROOT_PACK_CMD, .. },
        SubcommandSpec { name: "fetch", about: SYSROOT_FETCH_CMD.about, spec: &SYSROOT_FETCH_CMD, .. },
    ],
    examples: &[
        "blaze sysroot fetch",
        "blaze sysroot fetch --url https://blaze-releases.ix.dev/sysroot/<pin>/sysroot-aarch64-apple-darwin.bzex01",
        "blaze sysroot fetch --file ./sysroot-aarch64-apple-darwin.bzex01",
        "blaze sysroot pack --out ./sysroot-aarch64-apple-darwin.bzex01",
    ],
    accepts_passthrough: false,
    ..
};

const STORE_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "json", help: "Emit deterministic JSON storage usage report", .. },
    FlagSpec { long: "tab", help: "Emit compact blaze-tab rows (non-TTY default)", .. },
];

const STORE_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        short: Some('d'),
        long: "depth",
        value_name: "N",
        help: "Maximum tree depth to expand (default: 2)",
        ..
    },
    OptSpec {
        long: "top",
        value_name: "N",
        help: "Maximum visible rows before folding small entries into (other) (default: 24)",
        ..
    },
    OptSpec {
        long: "by",
        value_name: "MODE",
        help: "Grouping mode: hybrid (default), kind, path, crate",
        possible_values: STORE_BY_VALUES,
        ..
    },
    OptSpec {
        long: "signer",
        value_name: "KEY_FILE",
        help: "File holding the signer's Ed25519 seed (64 hex digits, for `blaze store publish`)",
        value_hint: ValueHint::FilePath,
        ..
    },
];

const STORE_POSITIONALS: &[PositionalSpec<'static>] = &[
    PositionalSpec {
        name: "ACTION",
        help: "Store operation (`usage` default, or `publish`)",
        possible_values: STORE_ACTION_VALUES,
        ..
    },
    PositionalSpec {
        name: "FOLDER",
        help: "Destination folder origin (for `publish`)",
        value_hint: ValueHint::DirPath,
        ..
    },
];

const STORE_CMD: CommandSpec<'static> = CommandSpec {
    name: "store",
    about: "Visualize Blaze home/store disk usage or publish signed toolchain records",
    usage_args: "[-d <N>] [--top <N>] [--by hybrid|kind|path|crate] [--json] | publish <folder> --signer <key file>",
    flags: STORE_FLAGS,
    opts: STORE_OPTS,
    positionals: STORE_POSITIONALS,
    examples: &[
        "blaze store",
        "blaze store -d 2 --by kind",
        "blaze store --by path --top 20",
        "blaze store --json",
    ],
    accepts_passthrough: false,
    ..
};

const QUERY_FLAGS: &[FlagSpec<'static>] = &[FlagSpec {
    long: "json",
    help: "Emit structured JSON instead of compact blaze-tab",
    ..
}];

const QUERY_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "file",
        short: Some('f'),
        value_name: "PATH",
        value_hint: ValueHint::FilePath,
        help: "Read a Blaze REPL query script from a file (or - for stdin)",
        ..
    },
    OptSpec {
        long: "fuel",
        value_name: "N",
        help: "Deterministic execution fuel budget (1..=100000; default 25000)",
        ..
    },
    OptSpec {
        long: "branch",
        value_name: "NAME",
        help: "Default branch name to evaluate against",
        ..
    },
    OptSpec {
        long: "snap-id",
        value_name: "HEX",
        help: "Default 64-char hex BLAKE3 snapshot digest to evaluate against",
        ..
    },
];

const QUERY_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "EXPR",
    help: "Blaze REPL expression to evaluate on ix Code DB (reads stdin when omitted and --file is not set)",
    ..
}];

const QUERY_CMD: CommandSpec<'static> = CommandSpec {
    name: "query",
    about: "Evaluate a Blaze REPL query on your organization's ix Code DB via /exec after opting in with blaze login",
    usage_args: "[<expr>] [--file <PATH>] [--json] [--fuel <N>] [--branch <NAME>] [--snap-id <HEX>]",
    flags: QUERY_FLAGS,
    opts: QUERY_OPTS,
    positionals: QUERY_POSITIONALS,
    examples: &[
        "blaze query 'failed_txs.where(|t| t.fail_kind == \"BorrowError\").take(10)'",
        "blaze query 'callers(\"calc_fee\").project(\"canonical_path\", \"kind\")'",
        "blaze query 'sigs().where(|s| s.kind == \"struct\").take(10)' --json",
        "blaze query --file queries/drift.blz --branch main --fuel 50000",
        "echo 'entropy()' | blaze query",
    ],
    accepts_passthrough: false,
    ..
};

const CODEMOD_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "skip-tests", help: "Skip `tests/` and `*_test(s).rs` files", .. },
    FlagSpec { long: "apply", help: "Write rewritten files atomically (dry-run by default)", .. },
    FlagSpec { long: "json", help: "Emit deterministic JSON report", .. },
];

const CODEMOD_OPTS: &[OptSpec<'static>] = &[
    OptSpec { long: "pattern", value_name: "PAT", help: "Rust token pattern with `$x` / `$...args` metavariables", .. },
    OptSpec { long: "replace", value_name: "TPL", help: "Replacement template for `--pattern`", .. },
    OptSpec { long: "rename-path", value_name: "OLD", help: "Exact Rust path to rename (e.g. `blaze_own::Csr`)", .. },
    OptSpec { long: "to", value_name: "NEW", help: "Target Rust path for `--rename-path`", .. },
    OptSpec { long: "string-exact", value_name: "STR", help: "Exact Rust string literal to replace", .. },
    OptSpec { long: "string-prefix", value_name: "PREFIX", help: "Rust string literal prefix to replace (`$rest` captures suffix)", .. },
    OptSpec { long: "replace-expr", value_name: "EXPR", help: "Replacement Rust expression for `--string-exact`/`--string-prefix`", .. },
    OptSpec { long: "add-use", value_name: "PATH", help: "Insert `use <path>;` if missing in modified files", .. },
    OptSpec { long: "in", value_name: "PATH", value_hint: ValueHint::AnyPath, help: "Directory or file to scan (default `.`)", .. },
];

const CODEMOD_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "PATH",
    value_hint: ValueHint::AnyPath,
    help: "Optional directory or file to scan (fallback for `--in`)",
    ..
}];

const CODEMOD_CMD: CommandSpec<'static> = CommandSpec {
    name: "codemod",
    about: "Syntax-aware, comment- and string-safe Rust codemod runner (dry-run by default)",
    usage_args: "[--pattern <pat> --replace <tpl> | --rename-path <old> --to <new> | --string-exact <s|prefix> --replace-expr <e>] [--apply]",
    flags: CODEMOD_FLAGS,
    opts: CODEMOD_OPTS,
    positionals: CODEMOD_POSITIONALS,
    examples: &[
        "blaze codemod --rename-path blaze_own::Csr --to blaze_own::Lists --in crates/",
        "blaze codemod --pattern 'Csr::new($...a)' --replace 'Lists::new($...a)' --apply",
    ],
    accepts_passthrough: false,
    ..
};

const PROF_LEVEL_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "totals", help: "Worker totals and effect counts", .. },
    PossibleValue { name: "spans", help: "Span table, wait/effect distributions, and critical chain", .. },
    PossibleValue { name: "detail", help: "Hardware counters and per-site allocation tracking", .. },
];

const PROF_ACTION_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "ls", help: "List live processes and saved `.cbor` snapshots", .. },
    PossibleValue { name: "status", help: "Query live process profiling status", .. },
    PossibleValue { name: "on", help: "Enable profiling live in a running process", .. },
    PossibleValue { name: "off", help: "Disable profiling live in a running process", .. },
    PossibleValue { name: "snapshot", help: "Capture a live CBOR snapshot", .. },
    PossibleValue { name: "show", help: "Inspect a saved `.cbor` snapshot", .. },
    PossibleValue { name: "advise", help: "Show ranked realistic optimization advice", .. },
    PossibleValue { name: "annotate", help: "Drop a timestamped marker into a live process", .. },
];

const PROF_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "jit", help: "Inspect JIT tiering, cold-compile waste, CodeRecord cache hits, and stack-frame telemetry", .. },
    FlagSpec { long: "sampler", help: "Enable on-CPU stack sampling when toggling profiling on", .. },
    FlagSpec { long: "no-sampler", help: "Disable on-CPU stack sampling when toggling profiling", .. },
    FlagSpec { long: "reset", help: "Reset live delta counters after capturing a snapshot", .. },
    FlagSpec { long: "no-save", help: "Do not persist live snapshot into `$HOME/.blaze/profiles/`", .. },
    FlagSpec { long: "json", help: "Emit snapshot as deterministic JSON", .. },
    FlagSpec { long: "cbor", help: "Emit raw deterministic CBOR bytes", .. },
];

const PROF_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "level",
        value_name: "LEVEL",
        possible_values: PROF_LEVEL_VALUES,
        help: "Profiling granularity (`totals`, `spans`, or `detail`)",
        ..
    },
    OptSpec {
        long: "pid",
        value_name: "PID",
        help: "Target live process PID for `status`/`on`/`off`/`snapshot`/`advise`/`annotate`",
        ..
    },
    OptSpec {
        long: "jit-trace",
        value_name: "FILE",
        help: "JIT telemetry `.tab` file under `$HOME/.blaze/profiles/` to analyze with `--jit`",
        ..
    },
];

const PROF_POSITIONALS: &[PositionalSpec<'static>] = &[
    PositionalSpec {
        name: "ACTION",
        required: false,
        possible_values: PROF_ACTION_VALUES,
        help: "Profiling action (`ls`, `status`, `on`, `off`, `snapshot`, `show`, `advise`, `annotate`)",
        ..
    },
    PositionalSpec {
        name: "ARGS",
        multiple: true,
        help: "PID, snapshot ID (`latest` or `<file>.cbor`), or annotation tag/note",
        ..
    },
];

const PROF_CMD: CommandSpec<'static> = CommandSpec {
    name: "prof",
    about: "Live CBOR profiling control, historical snapshots, JIT telemetry, and bottleneck advisor",
    usage_args: "[ls|status|on|off|snapshot|show|advise|annotate] [args...] [options]",
    flags: PROF_FLAGS,
    opts: PROF_OPTS,
    positionals: PROF_POSITIONALS,
    examples: &[
        "blaze prof ls",
        "blaze prof --jit",
        "blaze prof --jit --json",
        "blaze prof on 12345 --level detail --sampler",
        "blaze prof snapshot 12345 --json",
        "blaze prof advise latest",
    ],
    accepts_passthrough: false,
    ..
};

const COMPLETIONS_FLAGS: &[FlagSpec<'static>] = &[FlagSpec {
    long: "install",
    help: "Install completions into standard autoload directories (all shells if <shell> omitted)",
    ..
}];

const COMPLETIONS_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "SHELL",
    help: "Target shell (`fish`, `nushell`, `bash`, `zsh`)",
    possible_values: SHELL_VALUES,
    ..
}];

const COMPLETIONS_CMD: CommandSpec<'static> = CommandSpec {
    name: "completions",
    about: "Generate or install shell completion scripts (fish, nushell, bash, zsh)",
    usage_args: "<fish|nushell|bash|zsh> [--install]",
    flags: COMPLETIONS_FLAGS,
    positionals: COMPLETIONS_POSITIONALS,
    examples: &[
        "blaze completions fish",
        "blaze completions nushell",
        "blaze completions --install",
    ],
    accepts_passthrough: false,
    ..
};

const MAN_FLAGS: &[FlagSpec<'static>] = &[FlagSpec {
    long: "install",
    help: "Install all man pages into ${XDG_DATA_HOME:-$HOME/.local/share}/man/man1",
    ..
}];

const MAN_OPTS: &[OptSpec<'static>] = &[OptSpec {
    long: "out-dir",
    value_name: "DIR",
    help: "Write all generated man pages (`blaze.1`, `blaze-<cmd>.1`, ...) into DIR",
    value_hint: ValueHint::DirPath,
    ..
}];

const MAN_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "COMMAND",
    help: "Subcommand to render (omit for top-level `blaze.1`)",
    completers: BLAZE_COMMAND_COMPLETERS,
    ..
}];

const MAN_CMD: CommandSpec<'static> = CommandSpec {
    name: "man",
    about: "Generate or install groff/mandoc manual pages",
    usage_args: "[command] [--out-dir <dir>] [--install]",
    flags: MAN_FLAGS,
    opts: MAN_OPTS,
    positionals: MAN_POSITIONALS,
    examples: &[
        "blaze man | mandoc | less",
        "blaze man build",
        "blaze man --install",
    ],
    accepts_passthrough: false,
    ..
};

const REPL_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "json", help: "Emit structured JSON EvalResponse instead of compact blaze-tab", .. },
    FlagSpec { long: "reset", help: "Clear bound variables and persistent items in the target session", .. },
    FlagSpec { long: "close", help: "Shut down the warm background worker for `--session <name>`", .. },
    FlagSpec { long: "sessions", help: "List active and file-backed REPL sessions for this workspace", .. },
];

const REPL_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "eval",
        short: Some('e'),
        value_name: "EXPR",
        help: "Evaluate a typed relational pipeline or Rust/bstd expression non-interactively and exit",
        ..
    },
    OptSpec {
        long: "session",
        short: Some('s'),
        value_name: "NAME",
        help: "Named file-backed persistent session (`~/.blaze/repl/<ws>-<name>.blzrepl`, optional 0600 socket accelerator; or set `BLAZE_SESSION`)",
        ..
    },
    OptSpec {
        long: "edition",
        value_name: "EDITION",
        help: "Edition for this invocation, including named sessions. Use blaze-2026.11 for |> and .match or 2024 for standard Rust",
        default: Some("blaze-2026.11"),
        possible_values: REPL_EDITION_VALUES,
        ..
    },
    OptSpec {
        long: "serve-session",
        value_name: "NAME",
        help: "Internal: run the idle-expiring private 0600 Unix socket accelerator for session NAME",
        hidden: true,
        ..
    },
    OptSpec {
        long: "workspace",
        value_name: "DIR",
        help: "Workspace root directory for `--serve-session`",
        hidden: true,
        value_hint: ValueHint::DirPath,
        ..
    },
];

const REPL_CMD: CommandSpec<'static> = CommandSpec {
    name: "repl",
    about: "Primary typed Blaze interface: relational crate pipelines (`crates`, `fixpoint`, `sccs`, `BuildSpec`) + persistent JIT Rust REPL (compact `blaze-tab` off-TTY)",
    usage_args: "[-e <expr>] [--session <name>] [--reset|--close|--sessions] [--json] [--edition <edition>]",
    flags: REPL_FLAGS,
    opts: REPL_OPTS,
    examples: &[
        "blaze repl",
        "blaze repl -e '42 |> Some |> Option::unwrap_or(_, 0)'",
        "blaze repl -e 'crates.rdeps(\"blaze-flow\").where(|c| !c.is_proc_macro).build(.{ emit: Precompiled, profile: Release }).test(.{ filter: \"dst\" })'",
        "blaze repl -e 'fixpoint(crates.package(\"blaze-flow\"), |s| s.direct_rdeps().where(|c| !c.is_proc_macro)).inspect()'",
    ],
    accepts_passthrough: false,
    ..
};

const EVAL_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "EXPR",
    help: "Typed relational pipeline or Rust/bstd expression to evaluate (reads stdin if omitted)",
    ..
}];

const EVAL_CMD: CommandSpec<'static> = CommandSpec {
    name: "eval",
    about: "Primary stateful one-shot REPL evaluator (`--session <name>` / `BLAZE_SESSION` backed by `.blzrepl` + warm 0600 socket; outputs compact `blaze-tab`)",
    usage_args: "[--session <name>] [--reset|--close|--sessions] [--json] [--edition <edition>] [expr]",
    flags: REPL_FLAGS,
    opts: REPL_OPTS,
    positionals: EVAL_POSITIONALS,
    examples: &[
        "blaze eval 'Some(42).match { Some(v) => v, None => 0 }'",
        "blaze eval --edition 2024 '1 + 2'",
        "blaze eval --session dev 'let core = crates.rdeps(\"blaze-flow\").where(|c| !c.is_proc_macro)'",
        "blaze eval --session dev 'core.build(.{ emit: Precompiled, profile: Release }).test(.{ filter: \"dst\" })'",
        "blaze eval --sessions",
    ],
    accepts_passthrough: false,
    ..
};

const RPC_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "REQUEST_JSON",
    help: "Canonical `blaze_api::Request` JSON object (reads from stdin when omitted)",
    ..
}];

const RPC_CMD: CommandSpec<'static> = CommandSpec {
    name: "rpc",
    about: "Execute a typed JSON `blaze_api::Request` and emit canonical `blaze_api::Response` JSON on stdout",
    usage_args: "[request-json]",
    positionals: RPC_POSITIONALS,
    examples: &[
        "blaze rpc '{\"cmd\":\"check\",\"target\":{\"kind\":\"workspace\"}}'",
        "echo '{\"cmd\":\"why\",\"query\":{\"kind\":\"summary\",\"limit\":10}}' | blaze rpc",
    ],
    accepts_passthrough: false,
    ..
};

const MCP_CMD: CommandSpec<'static> = CommandSpec {
    name: "mcp",
    about: "Run the stdio MCP JSON-RPC 2.0 server (`blaze_eval` persistent REPL + in-process `blaze_rpc`)",
    usage_args: "",
    examples: &["blaze mcp"],
    accepts_passthrough: false,
    ..
};

const DEPLOY_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec {
        long: "dry-run",
        help: "Compute the deterministic manifest or binary digest and target without making network calls",
        ..
    },
    FlagSpec {
        long: "rollback",
        help: "Roll back a deployed service to its previous version (`POST /v1/rollback`)",
        ..
    },
    FlagSpec {
        long: "status",
        help: "List deployed services and runtime status (`GET /v1/services`)",
        ..
    },
    FlagSpec {
        long: "no-supervisor",
        help: "Deploy a `.ixa64` binary without a hot-reload supervisor wrapper",
        ..
    },
];

const DEPLOY_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "app",
        value_name: "NAME",
        help: "Application DNS label (`[a-z0-9-]`, max 63 chars; defaults to the package, file stem, or directory name, with main for a manifest-free current directory)",
        ..
    },
    OptSpec {
        long: "server",
        value_name: "URL",
        help: "Deploy server base URL (defaults to `$BLAZE_DEPLOY_URL`, `$IX_HOST`, or `http://127.0.0.1:8080`)",
        value_hint: ValueHint::Url,
        ..
    },
    OptSpec {
        long: "domain",
        value_name: "DOMAIN",
        help: "Target deployment base domain (defaults to `app.ix.dev`)",
        ..
    },
    OptSpec {
        long: "token",
        value_name: "TOKEN",
        help: "Bearer auth token for deploy server (defaults to `$BLAZE_DEPLOY_TOKEN` or `$IX_TOKEN`)",
        ..
    },
    OptSpec {
        long: "port",
        value_name: "PORT",
        help: "TCP port to bind on first `.ixa64` binary deploy (`0` for ephemeral; defaults to `0`)",
        ..
    },
];

const DEPLOY_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "PATH",
    help: "Standalone .rs, .bl, or .ixa64 file, or project directory (defaults to `.`)",
    value_hint: ValueHint::FilePath,
    ..
}];

const DEPLOY_CMD: CommandSpec<'static> = CommandSpec {
    name: "deploy",
    about: "Deploy a project, standalone source file, or AArch64 binary to IX",
    usage_args: "[path] [--app <name>] [--server <url>] [--domain <app.ix.dev>] [--token <token>] [--port <port>] [--dry-run | --rollback | --status] [--no-supervisor]",
    flags: DEPLOY_FLAGS,
    opts: DEPLOY_OPTS,
    positionals: DEPLOY_POSITIONALS,
    examples: &[
        "blaze deploy",
        "blaze deploy hello.rs",
        "blaze deploy game.bl --app my-game",
        "blaze deploy ./app.ixa64 --app my-svc --port 8080 --server http://127.0.0.1:9400",
        "blaze deploy --rollback --app my-svc",
        "blaze deploy --status",
        "blaze deploy --dry-run",
    ],
    accepts_passthrough: false,
    ..
};

const TOP_FLAGS: &[FlagSpec<'static>] = &[FlagSpec {
    long: "once",
    help: "Capture one fleet snapshot and exit immediately (auto-enabled off-TTY)",
    ..
}];

const TOP_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "format",
        value_name: "FMT",
        help: "Output format (`tui` on TTY, `tab` when `--once` or piped)",
        possible_values: TOP_FORMAT_VALUES,
        ..
    },
    OptSpec {
        long: "theme",
        value_name: "NAME",
        help: "Color theme preset (`gruvbox`, `tokyo`, `catppuccin`, `nord`, `mono`)",
        possible_values: TOP_THEME_VALUES,
        ..
    },
    OptSpec {
        long: "interval-ms",
        value_name: "MS",
        help: "Refresh poll interval in milliseconds (default 250, clamped 50..=5000)",
        ..
    },
    OptSpec {
        long: "sort",
        value_name: "COL",
        help: "Initial process table sort column",
        possible_values: TOP_SORT_VALUES,
        ..
    },
];

const TOP_CMD: CommandSpec<'static> = CommandSpec {
    name: "top",
    about: "Live themeable fleet monitor for all running Blaze builds, tests, and runs",
    usage_args: "[--once] [--format <tui|tab|json>] [--theme <name>] [--interval-ms <ms>] [--sort <col>]",
    flags: TOP_FLAGS,
    opts: TOP_OPTS,
    examples: &[
        "blaze top",
        "blaze top --theme tokyo --sort footprint",
        "blaze top --once --format tab",
        "blaze top --once --format json",
    ],
    accepts_passthrough: false,
    ..
};

const REPLAY_FLAGS: &[FlagSpec<'static>] = &[FlagSpec {
    long: "inspect",
    help: "Emit the verified boundary-event timeline table in blaze-tab format",
    ..
}];

const REPLAY_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "from",
        value_name: "SEQ",
        help: "Starting EventSeq (0-based, inclusive) when inspecting events",
        ..
    },
    OptSpec {
        long: "to",
        value_name: "SEQ",
        help: "Ending EventSeq (0-based, inclusive) when inspecting events",
        ..
    },
    OptSpec {
        long: "limit",
        value_name: "N",
        help: "Maximum event rows emitted by `--inspect` (default 64)",
        ..
    },
    OptSpec {
        long: "pubkey",
        value_name: "HEX",
        help: "Require a valid Ed25519 signature from this 64-hex-char public key",
        ..
    },
];

const REPLAY_CMD: CommandSpec<'static> = CommandSpec {
    name: "replay",
    about: "Verify and inspect deterministic BZRL01 time-travel replay traces and signed crash bundles",
    usage_args: "<trace.bzrl> [--inspect] [--from <seq>] [--to <seq>] [--limit <n>] [--pubkey <hex>]",
    flags: REPLAY_FLAGS,
    opts: REPLAY_OPTS,
    positionals: &[PositionalSpec {
        name: "TRACE",
        required: true,
        value_hint: ValueHint::FilePath,
        help: "Path to a BZRL01 replay trace or sealed crash bundle",
        ..
    }],
    examples: &[
        "blaze replay crash.bzrl",
        "blaze replay crash.bzrl --pubkey <64-hex>",
        "blaze replay crash.bzrl --inspect --from 70 --to 80",
    ],
    accepts_passthrough: false,
    ..
};

const ENV_ACTION_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "init", help: "Create a starter pure `blaze.rs` environment file", .. },
    PossibleValue { name: "lock", help: "Evaluate `blaze.rs` and write a verified `BLZENV01` `blaze.lock`", .. },
    PossibleValue { name: "update", help: "Re-pin `blaze.lock` (or `~/.blaze/env.lock`) from verified artifacts", .. },
    PossibleValue { name: "status", help: "Validate `blaze.rs` + `blaze.lock` and report active toolchain/env pins", .. },
    PossibleValue { name: "hook", help: "Emit sub-ms built-in `direnv` shell hook (`bash`, `zsh`, or `fish`)", .. },
    PossibleValue { name: "apply", help: "Emit exact minimal shell delta commands for the current directory", .. },
];

const ENV_SHELL_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "bash", help: "GNU Bash hook / delta", .. },
    PossibleValue { name: "zsh", help: "Zsh hook / delta", .. },
    PossibleValue { name: "fish", help: "Fish shell hook / delta", .. },
];

const HOME_ACTION_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "init", help: "Create a starter `~/.blaze/home.rs` standalone HomeSpec", .. },
    PossibleValue { name: "lock", help: "Evaluate `~/.blaze/home.rs` and seal `~/.blaze/home.lock`", .. },
    PossibleValue { name: "update", help: "Update `~/.blaze/home.lock` from verified artifacts", .. },
    PossibleValue { name: "diff", help: "Show minimal declarative dotfile/package/service diff without applying", .. },
    PossibleValue { name: "switch", help: "Atomically commit a verified `HomeSpec` generation", .. },
    PossibleValue { name: "rollback", help: "Instant O(1) rollback to a previous `HomeSpec` generation", .. },
    PossibleValue { name: "status", help: "Show active standalone `HomeSpec` generation and lock digest", .. },
];

const OS_ACTION_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "init", help: "Create a starter pure `system.rs` (`DarwinAarch64` / `LinuxAarch64` / `blazeOS`)", .. },
    PossibleValue { name: "diff", help: "Show minimal declarative system + embedded home state diff", .. },
    PossibleValue { name: "switch", help: "Verify `system.lock` and atomically switch to a new `blazeOS` generation", .. },
    PossibleValue { name: "rollback", help: "Instant O(1) rollback to parent or specified generation ID", .. },
    PossibleValue { name: "generations", help: "List all immutable generations in the `BLZGEN01` ledger", .. },
    PossibleValue { name: "status", help: "Show active `blazeOS` generation, platform, and closure digest", .. },
];

const OS_PLATFORM_VALUES: &[PossibleValue<'static>] = &[
    PossibleValue { name: "darwin", help: "Apple Silicon macOS (`DarwinAarch64`, replaces nix-darwin)", .. },
    PossibleValue { name: "linux", help: "ARM64 Linux (`LinuxAarch64`, replaces NixOS)", .. },
    PossibleValue { name: "bare-metal", help: "Bare-metal content-addressed `blazeOS` AArch64 image", .. },
];

const UPDATE_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "check", help: "Check Blaze and lockfile freshness without modifying files", .. },
    FlagSpec { long: "offline", help: "Validate against local store and lockfiles only without network access", .. },
];

const UPDATE_CMD: CommandSpec<'static> = CommandSpec {
    name: "update",
    about: "Update Blaze binary and re-pin repo `blaze.lock` or global `~/.blaze/env.lock` with SLSA verification",
    usage_args: "[--check] [--offline]",
    flags: UPDATE_FLAGS,
    examples: &[
        "blaze update",
        "blaze update --check",
        "blaze update --offline",
    ],
    accepts_passthrough: false,
    ..
};

const ENV_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "home", help: "Target `~/.blaze/home.rs` + `~/.blaze/home.lock` instead of repo `blaze.rs`", .. },
    FlagSpec { long: "json", help: "Emit deterministic machine-readable status output", .. },
];

const ENV_POSITIONALS: &[PositionalSpec<'static>] = &[
    PositionalSpec {
        name: "ACTION",
        required: true,
        possible_values: ENV_ACTION_VALUES,
        help: "Environment action (`init`, `lock`, `update`, `status`, `hook`, `apply`)",
        ..
    },
    PositionalSpec {
        name: "SHELL",
        possible_values: ENV_SHELL_VALUES,
        help: "Target shell for `hook` or `apply` (`bash`, `zsh`, `fish`)",
        ..
    },
];

const ENV_CMD: CommandSpec<'static> = CommandSpec {
    name: "env",
    about: "Deterministic pure-Blaze repo environments (`blaze.rs` + required `blaze.lock`) and sub-ms built-in direnv",
    usage_args: "<init|lock|update|status|hook|apply> [bash|zsh|fish] [--home] [--json]",
    flags: ENV_FLAGS,
    positionals: ENV_POSITIONALS,
    examples: &[
        "blaze env init",
        "blaze env lock",
        "blaze env status",
        "eval \"$(blaze env hook zsh)\"",
        "blaze env apply zsh",
    ],
    accepts_passthrough: false,
    ..
};

const HOME_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "dry-run", help: "Compute minimal declarative diff without modifying generation ledger", .. },
];

const HOME_POSITIONALS: &[PositionalSpec<'static>] = &[
    PositionalSpec {
        name: "ACTION",
        required: true,
        possible_values: HOME_ACTION_VALUES,
        help: "Home environment action (`init`, `lock`, `update`, `diff`, `switch`, `rollback`, `status`)",
        ..
    },
    PositionalSpec {
        name: "GEN_ID",
        help: "Optional target generation ID for `rollback`",
        ..
    },
];

const HOME_CMD: CommandSpec<'static> = CommandSpec {
    name: "home",
    about: "Standalone declarative user environment (`~/.blaze/home.rs`, replaces Home Manager on macOS & Linux)",
    usage_args: "<init|lock|update|diff|switch|rollback|status> [gen-id] [--dry-run]",
    flags: HOME_FLAGS,
    positionals: HOME_POSITIONALS,
    examples: &[
        "blaze home init",
        "blaze home diff",
        "blaze home switch",
        "blaze home rollback",
    ],
    accepts_passthrough: false,
    ..
};

const OS_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "dry-run", help: "Compute minimal declarative switch plan without flipping active generation", .. },
];

const OS_OPTS: &[OptSpec<'static>] = &[OptSpec {
    long: "platform",
    value_name: "PLATFORM",
    possible_values: OS_PLATFORM_VALUES,
    help: "Target host platform (`darwin`, `linux`, or `bare-metal`)",
    ..
}];

const OS_POSITIONALS: &[PositionalSpec<'static>] = &[
    PositionalSpec {
        name: "ACTION",
        required: true,
        possible_values: OS_ACTION_VALUES,
        help: "System generation action (`init`, `diff`, `switch`, `rollback`, `generations`, `status`)",
        ..
    },
    PositionalSpec {
        name: "GEN_ID",
        help: "Optional target generation ID for `rollback`",
        ..
    },
];

const OS_CMD: CommandSpec<'static> = CommandSpec {
    name: "os",
    about: "Unified `blazeOS` declarative system generations & O(1) rollback (macOS, Linux, bare-metal)",
    usage_args: "<init|diff|switch|rollback|generations|status> [gen-id] [--dry-run] [--platform <darwin|linux|bare-metal>]",
    flags: OS_FLAGS,
    opts: OS_OPTS,
    positionals: OS_POSITIONALS,
    examples: &[
        "blaze os init --platform darwin",
        "blaze os diff",
        "blaze os switch",
        "blaze os rollback",
        "blaze os generations",
    ],
    accepts_passthrough: false,
    ..
};

const JSON_FLAG: FlagSpec<'static> =
    FlagSpec { long: "json", help: "Emit machine-readable JSON output", .. };

const PROFILE_DIR_OPT: OptSpec<'static> = OptSpec {
    long: "dir",
    value_name: "DIR",
    value_hint: ValueHint::DirPath,
    help: "Directory for a command override",
    ..
};

const INSTALL_CMD: CommandSpec<'static> = CommandSpec {
    name: "install",
    about: "Install an application and activate a profile generation",
    usage_args: "<TARGET> [--name <CMD>] [--bin <BIN>] [--package <PKG>] [--url <URL>] [--file <PATH>] [--pin] [--dir <DIR>] [--target <TRIPLE>] [--quiet] [--offline] [--json]",
    flags: &[
        FlagSpec { long: "pin", help: "Protect the new generation from garbage collection", .. },
        FlagSpec { long: "quiet", help: "Suppress progress output", .. },
        FlagSpec { long: "offline", help: "Disable network access", .. },
        JSON_FLAG,
    ],
    opts: &[
        OptSpec { long: "name", value_name: "CMD", help: "Command name to install", .. },
        OptSpec { long: "bin", value_name: "BIN", completers: WORKSPACE_BIN_COMPLETERS, help: "Binary to install", .. },
        OptSpec { long: "package", value_name: "PKG", completers: WORKSPACE_PACKAGE_COMPLETERS, help: "Package to install", .. },
        OptSpec { long: "url", value_name: "URL", value_hint: ValueHint::Url, help: "Bundle download URL", .. },
        OptSpec { long: "file", value_name: "PATH", value_hint: ValueHint::FilePath, help: "Local binary or bundle path", .. },
        PROFILE_DIR_OPT,
        OptSpec { long: "target", value_name: "TRIPLE", possible_values: TARGET_TRIPLE_VALUES, help: "Application target triple", .. },
    ],
    positionals: &[PositionalSpec {
        name: "TARGET",
        required: true,
        value_hint: ValueHint::FilePath,
        completers: TARGET_COMPLETERS,
        help: "Application, bundle URL, or local binary or bundle path",
        ..
    }],
    accepts_passthrough: false,
    ..
};

const PROFILE_LIST_CMD: CommandSpec<'static> = CommandSpec {
    name: "list",
    about: "List installed profile generations",
    usage_args: "[--json]",
    flags: &[JSON_FLAG],
    accepts_passthrough: false,
    ..
};

const PROFILE_SWITCH_CMD: CommandSpec<'static> = CommandSpec {
    name: "switch",
    about: "Activate an installed generation",
    usage_args: "<GEN_ID> [--json]",
    flags: &[JSON_FLAG],
    positionals: &[PositionalSpec { name: "GEN_ID", required: true, help: "Generation ID to activate", .. }],
    accepts_passthrough: false,
    ..
};

const PROFILE_ROLLBACK_CMD: CommandSpec<'static> = CommandSpec {
    name: "rollback",
    about: "Activate the parent of the current generation",
    usage_args: "[--json]",
    flags: &[JSON_FLAG],
    accepts_passthrough: false,
    ..
};

const PROFILE_PIN_CMD: CommandSpec<'static> = CommandSpec {
    name: "pin",
    about: "Pin a generation or a command in a directory",
    usage_args: "<TARGET> [--dir <DIR>] [--command <CMD>] [--unpin] [--json]",
    flags: &[
        FlagSpec { long: "unpin", help: "Remove the selected pin", .. },
        JSON_FLAG,
    ],
    opts: &[
        PROFILE_DIR_OPT,
        OptSpec { long: "command", value_name: "CMD", help: "Command overridden in the directory", .. },
    ],
    positionals: &[PositionalSpec {
        name: "TARGET",
        required: true,
        help: "Generation ID or app hash for the directory override",
        ..
    }],
    accepts_passthrough: false,
    ..
};

const PROFILE_GC_CMD: CommandSpec<'static> = CommandSpec {
    name: "gc",
    about: "Collect unreachable generations, applications, and code records",
    usage_args: "[--keep-ancestors <N>] [--dry-run] [--json]",
    flags: &[
        FlagSpec { long: "dry-run", help: "Report what would be reclaimed", .. },
        JSON_FLAG,
    ],
    opts: &[
        OptSpec { long: "keep-ancestors", value_name: "N", help: "Number of active generation ancestors to retain", .. },
    ],
    accepts_passthrough: false,
    ..
};

const PROFILE_RESOLVE_CMD: CommandSpec<'static> = CommandSpec {
    name: "resolve",
    about: "Resolve an installed command using directory pins and the active generation",
    usage_args: "<COMMAND> [--dir <DIR>] [--json]",
    flags: &[JSON_FLAG],
    opts: &[PROFILE_DIR_OPT],
    positionals: &[PositionalSpec { name: "COMMAND", required: true, help: "Installed command name", .. }],
    accepts_passthrough: false,
    ..
};

const PROFILE_CMD: CommandSpec<'static> = CommandSpec {
    name: "profile",
    about: "Manage application profile generations and directory pins",
    usage_args: "<list|switch|rollback|pin|gc|resolve>",
    subcommands: &[
        SubcommandSpec { name: "list", about: PROFILE_LIST_CMD.about, spec: &PROFILE_LIST_CMD, .. },
        SubcommandSpec { name: "switch", about: PROFILE_SWITCH_CMD.about, spec: &PROFILE_SWITCH_CMD, .. },
        SubcommandSpec { name: "rollback", about: PROFILE_ROLLBACK_CMD.about, spec: &PROFILE_ROLLBACK_CMD, .. },
        SubcommandSpec { name: "pin", about: PROFILE_PIN_CMD.about, spec: &PROFILE_PIN_CMD, .. },
        SubcommandSpec { name: "gc", about: PROFILE_GC_CMD.about, spec: &PROFILE_GC_CMD, .. },
        SubcommandSpec { name: "resolve", about: PROFILE_RESOLVE_CMD.about, spec: &PROFILE_RESOLVE_CMD, .. },
    ],
    accepts_passthrough: false,
    ..
};

const SELF_PROMOTE_CMD: CommandSpec<'static> = CommandSpec {
    name: "promote",
    about: "Install a Blaze binary as a new generation and activate it",
    usage_args: "<BLAZE_BIN> [--launcher <PATH>] [--fact-shim <PATH>] [--version <VER>] [--src-rev <REV>] [--store-format <N>] [--verified] [--pin] [--json]",
    flags: &[
        FlagSpec { long: "verified", help: "Record that the binary's provenance was verified", .. },
        FlagSpec { long: "pin", help: "Pin the promoted binary against garbage collection", .. },
        FlagSpec { long: "json", help: "Emit machine-readable JSON output", .. },
    ],
    opts: &[
        OptSpec { long: "launcher", value_name: "PATH", value_hint: ValueHint::FilePath, help: "Companion blaze-launcher binary", .. },
        OptSpec { long: "fact-shim", value_name: "PATH", value_hint: ValueHint::FilePath, help: "Companion blaze-fact-shim binary", .. },
        OptSpec { long: "version", value_name: "VER", help: "Release version of the binary", .. },
        OptSpec { long: "src-rev", value_name: "REV", help: "Source revision of the binary", .. },
        OptSpec { long: "store-format", value_name: "N", help: "Store format supported by the binary", .. },
    ],
    positionals: &[
        PositionalSpec { name: "BLAZE_BIN", required: true, value_hint: ValueHint::FilePath, help: "Blaze binary to promote", .. },
    ],
    accepts_passthrough: false,
    ..
};

const SELF_LIST_CMD: CommandSpec<'static> = CommandSpec {
    name: "list",
    about: "List installed Blaze binary generations",
    usage_args: "[--json]",
    flags: &[JSON_FLAG],
    accepts_passthrough: false,
    ..
};

const SELF_USE_CMD: CommandSpec<'static> = CommandSpec {
    name: "use",
    about: "Activate an installed Blaze binary generation",
    usage_args: "<TARGET> [--json]",
    flags: &[JSON_FLAG],
    positionals: &[
        PositionalSpec {
            name: "TARGET",
            required: true,
            help: "Generation number (1 or #1), binary hash prefix, or source revision prefix",
            ..
        },
    ],
    accepts_passthrough: false,
    ..
};

const SELF_ROLLBACK_CMD: CommandSpec<'static> = CommandSpec {
    name: "rollback",
    about: "Activate the previous Blaze binary generation",
    usage_args: "[--json]",
    flags: &[JSON_FLAG],
    accepts_passthrough: false,
    ..
};

const SELF_GC_CMD: CommandSpec<'static> = CommandSpec {
    name: "gc",
    about: "Remove old unpinned Blaze binary generations",
    usage_args: "[--keep <N>] [--dry-run] [--json]",
    flags: &[
        FlagSpec { long: "dry-run", help: "Show what would be removed without deleting binaries", .. },
        FlagSpec { long: "json", help: "Emit machine-readable JSON output", .. },
    ],
    opts: &[
        OptSpec { long: "keep", value_name: "N", default: Some("5"), help: "Number of recent generations to retain", .. },
    ],
    accepts_passthrough: false,
    ..
};

const SELF_UPGRADE_CMD: CommandSpec<'static> = CommandSpec {
    name: "upgrade",
    about: "Build Blaze from the current checkout and promote it as the active generation",
    usage_args: "[DIR] [--hot] [--fast-dev] [--pgo-profile <PATH>] [--pin] [--json]",
    flags: &[
        FlagSpec {
            long: "hot",
            help: "Fast self-iteration: build a standalone hot bundle with `--bundle=hot --fast-dev`",
            ..
        },
        FlagSpec {
            long: "fast-dev",
            help: "Skip expensive multi-pass optimization on cold/dev functions during self-build",
            ..
        },
        FlagSpec { long: "pin", help: "Pin the promoted generation against garbage collection", .. },
        FlagSpec { long: "json", help: "Emit machine-readable JSON output", .. },
    ],
    opts: &[
        OptSpec {
            long: "pgo-profile",
            value_name: "PATH",
            value_hint: ValueHint::FilePath,
            help: "Portable `.blzpgo` profile to merge into the self-build",
            ..
        },
    ],
    positionals: &[
        PositionalSpec {
            name: "DIR",
            required: false,
            value_hint: ValueHint::DirPath,
            help: "Blaze repository checkout directory (defaults to current directory)",
            ..
        },
    ],
    accepts_passthrough: false,
    ..
};

const SELF_CMD: CommandSpec<'static> = CommandSpec {
    name: "self",
    about: "Manage installed Blaze binary generations",
    usage_args: "<command> [options]",
    subcommands: &[
        SubcommandSpec { name: "upgrade", about: SELF_UPGRADE_CMD.about, spec: &SELF_UPGRADE_CMD, .. },
        SubcommandSpec { name: "promote", about: SELF_PROMOTE_CMD.about, spec: &SELF_PROMOTE_CMD, .. },
        SubcommandSpec { name: "list", about: SELF_LIST_CMD.about, spec: &SELF_LIST_CMD, .. },
        SubcommandSpec { name: "use", about: SELF_USE_CMD.about, spec: &SELF_USE_CMD, .. },
        SubcommandSpec { name: "rollback", about: SELF_ROLLBACK_CMD.about, spec: &SELF_ROLLBACK_CMD, .. },
        SubcommandSpec { name: "gc", about: SELF_GC_CMD.about, spec: &SELF_GC_CMD, .. },
    ],
    accepts_passthrough: false,
    ..
};

const VERSION_CMD: CommandSpec<'static> = CommandSpec {
    name: "version",
    about: "Print blaze and toolchain versions",
    accepts_passthrough: false,
    ..
};

// Hidden internal commands

const COMPLETE_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "shell",
        value_name: "SHELL",
        help: "Target shell protocol",
        possible_values: SHELL_VALUES,
        ..
    },
    OptSpec { long: "index", value_name: "N", help: "0-based active word index", .. },
    OptSpec {
        long: "line",
        value_name: "TEXT",
        help: "Full command line string to split and complete (Nushell protocol)",
        ..
    },
];

const COMPLETE_CMD: CommandSpec<'static> = CommandSpec {
    name: "__complete",
    about: "Internal dynamic shell completion engine",
    usage_args: "--shell <fish|nushell|bash|zsh> [--index <N>] [--line <text>] [-- <words>...]",
    opts: COMPLETE_OPTS,
    accepts_passthrough: true,
    ..
};

const ENGINE_DRY_POSITIONALS: &[PositionalSpec<'static>] = &[PositionalSpec {
    name: "FILE",
    help: "Edited source file path inside the checkout",
    value_hint: ValueHint::FilePath,
    ..
}];

const ENGINE_DRY_CMD: CommandSpec<'static> = CommandSpec {
    name: "engine-dry",
    about: "Dry-run the edit forward wake over the stored answer",
    usage_args: "<file> [options]",
    flags: CHECK_FLAGS,
    opts: CHECK_OPTS,
    positionals: ENGINE_DRY_POSITIONALS,
    accepts_passthrough: false,
    ..
};

const ENGINE_KEYS_CMD: CommandSpec<'static> = CommandSpec {
    name: "engine-keys",
    about: "Print the stored answer's root and page keys",
    usage_args: "[options]",
    flags: CHECK_FLAGS,
    opts: CHECK_OPTS,
    positionals: DIR_POSITIONAL,
    accepts_passthrough: false,
    ..
};

const JOURNAL_HELPER_CMD: CommandSpec<'static> = CommandSpec {
    name: "journal-helper",
    about: "Run the checkout filesystem journal helper",
    usage_args: "[dir]",
    positionals: DIR_POSITIONAL,
    accepts_passthrough: false,
    ..
};

const JIT_EXEC_FLAGS: &[FlagSpec<'static>] = &[FlagSpec {
    long: "stats",
    help: "Print telemetry summary at exit",
    hidden: true,
    ..
}];

const JIT_EXEC_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "exe",
        value_name: "PATH",
        help: "Path to the built JIT launcher executable",
        hidden: true,
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "arg0",
        value_name: "NAME",
        help: "Original argv[0] passed to the built executable",
        hidden: true,
        ..
    },
    OptSpec {
        long: "manifest",
        value_name: "HEX",
        help: "Hex-encoded JIT build manifest",
        hidden: true,
        ..
    },
];

const JIT_EXEC_CMD: CommandSpec<'static> = CommandSpec {
    name: "jit-exec",
    about: "Execute a slot-based JIT + persisted PGO binary built by `blaze build`",
    usage_args: "--exe <path> --arg0 <name> --manifest <hex> [-- <args>...]",
    flags: JIT_EXEC_FLAGS,
    opts: JIT_EXEC_OPTS,
    accepts_passthrough: true,
    ..
};

// ---------------------------------------------------------------------------
// Root `BLAZE_APP` specification
// ---------------------------------------------------------------------------

const ROOT_FLAGS: &[FlagSpec<'static>] = &[
    FlagSpec { long: "stats", help: "Print telemetry summary at exit", .. },
    FlagSpec {
        long: "verbose",
        short: Some('v'),
        help: "Print verbose diagnostic notes (including cfg-excluded files)",
        ..
    },
];

const ROOT_OPTS: &[OptSpec<'static>] = &[
    OptSpec {
        long: "package",
        short: Some('p'),
        value_name: "NAME",
        multiple: true,
        help: "Select package in workspace",
        completers: WORKSPACE_PACKAGE_COMPLETERS,
        ..
    },
    OptSpec {
        long: "bin",
        value_name: "NAME",
        help: "Select binary target",
        completers: WORKSPACE_BIN_COMPLETERS,
        ..
    },
    OptSpec {
        long: "output",
        short: Some('o'),
        value_name: "PATH",
        help: "Output path for `blaze build`",
        value_hint: ValueHint::FilePath,
        ..
    },
    OptSpec {
        long: "view",
        value_name: "MODE",
        help: "Output view: person, agent, or json",
        possible_values: VIEW_VALUES,
        ..
    },
    OptSpec {
        long: "color",
        value_name: "WHEN",
        help: "Color output: auto, always, or never",
        possible_values: COLOR_VALUES,
        ..
    },
    OptSpec {
        long: "fix",
        value_name: "SELECTOR",
        help: "Apply automatic fixes (`blaze check`)",
        rest_until_flag: true,
        ..
    },
    OptSpec { long: "workers", value_name: "N", help: "Limit concurrent worker threads", .. },
];

const LOGIN_CMD: CommandSpec<'static> = CommandSpec {
    name: "login",
    about: "Save credentials for your organization's ix Code DB",
    usage_args: "--org <ORG> [--url <URL>] [--token <TOKEN>]",
    opts: &[
        OptSpec { long: "url", value_name: "URL", help: "Code DB URL (or BLAZE_CODE_DB_URL)", .. },
        OptSpec { long: "org", value_name: "ORG", help: "Organization slug", .. },
        OptSpec { long: "token", value_name: "TOKEN", help: "Bearer token (or BLAZE_TOKEN)", .. },
    ],
    ..
};

const LOGOUT_CMD: CommandSpec<'static> = CommandSpec {
    name: "logout",
    about: "Remove the saved Org Code DB credentials",
    ..
};

// The native compiler serves sig. The release still generates shell completions here.
const SIG_CMD: CommandSpec<'static> = CommandSpec {
    name: "sig",
    about: "Show a function's signature and effects or a type's fields and layout",
    usage_args: "PATH [FILE.rs] [-p PKG] [--json]",
    flags: &[JSON_FLAG],
    opts: &[OptSpec {
        long: "package",
        short: Some('p'),
        value_name: "PKG",
        help: "Select a workspace member",
        completers: WORKSPACE_PACKAGE_COMPLETERS,
        ..
    }],
    positionals: &[
        PositionalSpec { name: "PATH", help: "Item path, such as Parser::word", required: true, .. },
        PositionalSpec { name: "FILE.rs", help: "Standalone Rust file", value_hint: ValueHint::FilePath, .. },
    ],
    ..
};

const SUBCOMMANDS: &[SubcommandSpec<'static>] = &[
    SubcommandSpec {
        name: "check",
        aliases: &["engine-check"],
        about: CHECK_CMD.about,
        spec: &CHECK_CMD,
        ..
    },
    SubcommandSpec { name: "build", about: BUILD_CMD.about, spec: &BUILD_CMD, .. },
    SubcommandSpec { name: "patch", about: PATCH_CMD.about, spec: &PATCH_CMD, .. },
    SubcommandSpec { name: "run", about: RUN_CMD.about, spec: &RUN_CMD, .. },
    SubcommandSpec { name: "install", about: INSTALL_CMD.about, spec: &INSTALL_CMD, .. },
    SubcommandSpec { name: "profile", about: PROFILE_CMD.about, spec: &PROFILE_CMD, .. },
    SubcommandSpec { name: "test", about: TEST_CMD.about, spec: &TEST_CMD, .. },
    SubcommandSpec { name: "repl", about: REPL_CMD.about, spec: &REPL_CMD, .. },
    SubcommandSpec { name: "eval", about: EVAL_CMD.about, spec: &EVAL_CMD, .. },
    SubcommandSpec { name: "ci", about: CI_CMD.about, spec: &CI_CMD, .. },
    SubcommandSpec { name: "inspect", about: INSPECT_CMD.about, spec: &INSPECT_CMD, .. },
    SubcommandSpec { name: "size", about: SIZE_CMD.about, spec: &SIZE_CMD, .. },
    SubcommandSpec { name: "doctor", about: DOCTOR_CMD.about, spec: &DOCTOR_CMD, .. },
    SubcommandSpec { name: "prove", about: PROVE_CMD.about, spec: &PROVE_CMD, .. },
    SubcommandSpec { name: "why", about: WHY_CMD.about, spec: &WHY_CMD, .. },
    SubcommandSpec { name: "explain", about: EXPLAIN_CMD.about, spec: &EXPLAIN_CMD, .. },
    SubcommandSpec { name: "clean", about: CLEAN_CMD.about, spec: &CLEAN_CMD, .. },
    SubcommandSpec { name: "gc", about: GC_CMD.about, spec: &GC_CMD, .. },
    SubcommandSpec { name: "peer", about: PEER_CMD.about, spec: &PEER_CMD, .. },
    SubcommandSpec { name: "toolchain", about: TOOLCHAIN_CMD.about, spec: &TOOLCHAIN_CMD, .. },
    SubcommandSpec {
        name: "warm-toolchain",
        about: WARM_TOOLCHAIN_CMD.about,
        spec: &WARM_TOOLCHAIN_CMD,
        ..
    },
    SubcommandSpec { name: "sysroot", about: SYSROOT_CMD.about, spec: &SYSROOT_CMD, .. },
    SubcommandSpec { name: "store", about: STORE_CMD.about, spec: &STORE_CMD, .. },
    SubcommandSpec { name: "completions", about: COMPLETIONS_CMD.about, spec: &COMPLETIONS_CMD, .. },
    SubcommandSpec { name: "man", about: MAN_CMD.about, spec: &MAN_CMD, .. },
    SubcommandSpec { name: "prof", about: PROF_CMD.about, spec: &PROF_CMD, .. },
    SubcommandSpec { name: "replay", about: REPLAY_CMD.about, spec: &REPLAY_CMD, .. },
    SubcommandSpec { name: "top", about: TOP_CMD.about, spec: &TOP_CMD, .. },
    SubcommandSpec { name: "query", about: QUERY_CMD.about, spec: &QUERY_CMD, .. },
    SubcommandSpec { name: "codemod", about: CODEMOD_CMD.about, spec: &CODEMOD_CMD, .. },
    SubcommandSpec { name: "rpc", about: RPC_CMD.about, spec: &RPC_CMD, .. },
    SubcommandSpec { name: "mcp", about: MCP_CMD.about, spec: &MCP_CMD, .. },
    SubcommandSpec { name: "deploy", about: DEPLOY_CMD.about, spec: &DEPLOY_CMD, .. },
    SubcommandSpec { name: "login", about: LOGIN_CMD.about, spec: &LOGIN_CMD, .. },
    SubcommandSpec { name: "logout", about: LOGOUT_CMD.about, spec: &LOGOUT_CMD, .. },
    SubcommandSpec { name: "update", about: UPDATE_CMD.about, spec: &UPDATE_CMD, .. },
    SubcommandSpec { name: "env", about: ENV_CMD.about, spec: &ENV_CMD, .. },
    SubcommandSpec { name: "home", about: HOME_CMD.about, spec: &HOME_CMD, .. },
    SubcommandSpec { name: "os", about: OS_CMD.about, spec: &OS_CMD, .. },
    SubcommandSpec { name: "self", about: SELF_CMD.about, spec: &SELF_CMD, .. },
    SubcommandSpec { name: "version", about: VERSION_CMD.about, spec: &VERSION_CMD, .. },
    SubcommandSpec { name: "sig", about: SIG_CMD.about, spec: &SIG_CMD, .. },
    // Hidden internal commands
    SubcommandSpec {
        name: "__complete",
        about: COMPLETE_CMD.about,
        spec: &COMPLETE_CMD,
        hidden: true,
        ..
    },
    SubcommandSpec {
        name: "engine-dry",
        about: ENGINE_DRY_CMD.about,
        spec: &ENGINE_DRY_CMD,
        hidden: true,
        ..
    },
    SubcommandSpec {
        name: "engine-keys",
        about: ENGINE_KEYS_CMD.about,
        spec: &ENGINE_KEYS_CMD,
        hidden: true,
        ..
    },
    SubcommandSpec {
        name: "journal-helper",
        about: JOURNAL_HELPER_CMD.about,
        spec: &JOURNAL_HELPER_CMD,
        hidden: true,
        ..
    },
    SubcommandSpec {
        name: "jit-exec",
        about: JIT_EXEC_CMD.about,
        spec: &JIT_EXEC_CMD,
        hidden: true,
        ..
    },
];

const EXAMPLES: &[&str] = &[
    "blaze check",
    "blaze build --emit=precompiled -p app -o ./app",
    "blaze build '{\"packages\":[\"app\"],\"emit\":\"precompiled\",\"profile\":\"release\"}'",
    "blaze eval 'crates.rdeps(\"blaze-flow\").where(|c| !c.is_proc_macro).build(.{ emit: Precompiled, profile: Release })'",
    "blaze repl",
    "blaze test",
];

const RENAMED: &[RenamedSpec<'static>] = &[RenamedSpec {
    old: "export",
    new_cmd: "build",
    message: "use `blaze build` (`--jit` for primary slot-based JIT + persisted PGO, or `--aot-experimental` for experimental standalone AOT export)",
}];

/// The ONE single source of truth for the `blaze` CLI (Rule 30: `bstd::cli::CommandSpec`).
pub const BLAZE_APP: CommandSpec<'static> = CommandSpec {
    name: "blaze",
    about: "incremental Rust compiler, builder, runner, and tester",
    version: Some(env!("CARGO_PKG_VERSION")),
    usage_args: "<command> [options] [dir]",
    flags: ROOT_FLAGS,
    opts: ROOT_OPTS,
    subcommands: SUBCOMMANDS,
    examples: EXAMPLES,
    renamed: RENAMED,
    accepts_passthrough: false,
    ..
};

// ---------------------------------------------------------------------------
// Thin helpers over `BLAZE_APP`
// ---------------------------------------------------------------------------

/// Look up a top-level `blaze` subcommand by canonical name or alias.
#[must_use]
pub fn find_subcommand<'a>(name: &str) -> Option<&'a SubcommandSpec<'a>> {
    BLAZE_APP
        .subcommands
        .iter()
        .find(|sub| sub.name == name || sub.aliases.iter().any(|&alias| alias == name))
}

/// Render a concise single-line usage summary for `blaze` listing all visible commands.
pub fn render_usage(out: &mut impl fmt::Write) -> fmt::Result {
    write!(out, "usage: {} <command> [options] (commands: ", BLAZE_APP.name)?;
    let mut first = true;
    for sub in BLAZE_APP.subcommands {
        if sub.hidden {
            continue;
        }
        if !first {
            out.write_str(", ")?;
        }
        out.write_str(sub.name)?;
        first = false;
    }
    out.write_char(')')
}

/// Convert `BLAZE_APP` (or a specific subcommand when `Some`) into a [`CliSpec`] for
/// `blaze-shell` completions.
pub fn to_cli_spec_in<'a>(subcommand: Option<&str>, alloc: Alloc<'a>) -> CliSpec<'a> {
    let mut cli = CliSpec::empty_in(BLAZE_APP.name, SpecSource::Manual, alloc);
    with alloc = alloc {
        let active = if let Some(sub) = subcommand {
            cli.command.push(' ');
            if let Some(entry) = find_subcommand(sub) {
                cli.command.push_str(entry.name);
                entry.spec
            } else {
                cli.command.push_str(sub);
                return cli;
            }
        } else {
            &BLAZE_APP
        };
        collect_flags(active, &mut cli.flags);
        for sub in active.subcommands {
            if !sub.hidden {
                cli.subcommands.push(CompletionSubcommand {
                    name: String::from_str(sub.name),
                    description: String::from_str(sub.about),
                });
            }
        }
    }
    cli
}

fn collect_flags(spec: &CommandSpec<'_>, flags: &mut Vec<CompletionFlag>) using alloc: Alloc<'_> {
    for f in spec.flags {
        if f.hidden {
            continue;
        }
        let mut long = String::new();
        long.push_str("--");
        long.push_str(f.long);
        let short = f.short.map(|ch| {
            let mut s = String::new();
            s.push('-');
            s.push(ch);
            s
        });
        flags.push(CompletionFlag {
            long: Some(long),
            short,
            value_hint: None,
            description: String::from_str(f.help),
        });
    }
    for o in spec.opts {
        if o.hidden {
            continue;
        }
        let mut long = String::new();
        long.push_str("--");
        long.push_str(o.long);
        let short = o.short.map(|ch| {
            let mut s = String::new();
            s.push('-');
            s.push(ch);
            s
        });
        let value_hint = if o.value_name.is_empty() {
            None
        } else {
            let mut h = String::new();
            h.push('<');
            h.push_str(o.value_name);
            h.push('>');
            Some(h)
        };
        flags.push(CompletionFlag {
            long: Some(long),
            short,
            value_hint,
            description: String::from_str(o.help),
        });
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::FixedString;
    use bstd::cli::{
        CliError, ParseOutcome,
        complete::{DynamicNeed, Shell, plan_completions_in, render_completions_in},
        format_help_with_path_in,
        man::{ManOptions, render_all_man_pages_in},
        parse_in,
    };

    use super::{BLAZE_APP, find_subcommand, render_usage, to_cli_spec_in};
    use crate::test_support::{must_err, must_ok, must_some};

    #[test]
    fn shell_projection_preserves_nested_commands_and_canonical_aliases() {
        let alloc = blaze_own::testing::heap().alloc();
        let profile = to_cli_spec_in(Some("profile"), alloc);
        assert!(profile.subcommands.iter().any(|s| s.name.as_str() == "gc"));
        let alias = to_cli_spec_in(Some("engine-check"), alloc);
        assert_eq!(alias.command.as_str(), "blaze check");
        assert_eq!(alias, to_cli_spec_in(Some("check"), alloc));
    }

    #[test]
    fn install_parses_source_selection_and_profile_options() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(ParseOutcome::Matched(install)) = parse_in(
            &BLAZE_APP,
            &[
                "install", "tools", "--name", "tool", "--bin", "helper", "--package", "tools",
                "--url", "https://example.com/tool.bzex01", "--pin", "--dir", "./workspace",
                "--target", "aarch64-apple-darwin", "--quiet", "--json",
            ],
            alloc,
        ) else {
            panic!("expected install matches");
        };
        assert!(install.command_path() == ["blaze", "install"]);
        assert_eq!(install.positional(0), Some("tools"));
        for (name, value) in [
            ("name", "tool"),
            ("bin", "helper"),
            ("package", "tools"),
            ("url", "https://example.com/tool.bzex01"),
            ("dir", "./workspace"),
            ("target", "aarch64-apple-darwin"),
        ] {
            assert_eq!(install.opt(name), Some(value));
        }
        for flag in ["pin", "quiet", "json"] {
            assert!(install.flag(flag));
        }
        let Ok(ParseOutcome::Matched(local)) =
            parse_in(&BLAZE_APP, &["install", "tool", "--file", "./tool", "--offline"], alloc)
        else {
            panic!("expected local install matches");
        };
        assert_eq!(local.opt("file"), Some("./tool"));
        assert!(local.flag("offline"));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["install", "--json"], alloc),
            Err(CliError::MissingRequiredPositional { name: "TARGET" })
        ));
    }

    #[test]
    fn profile_subcommands_parse_operands_flags_and_help() {
        let alloc = blaze_own::testing::heap().alloc();
        let cases: &[(&[&str], Option<&str>, &[(&str, &str)], &[&str])] = &[
            (&["profile", "list", "--json"], None, &[], &["json"]),
            (&["profile", "switch", "3", "--json"], Some("3"), &[], &["json"]),
            (&["profile", "rollback", "--json"], None, &[], &["json"]),
            (
                &["profile", "pin", "1", "--dir", "./workspace", "--command", "tool", "--unpin", "--json"],
                Some("1"), &[("dir", "./workspace"), ("command", "tool")], &["unpin", "json"],
            ),
            (
                &["profile", "gc", "--keep-ancestors", "0", "--dry-run", "--json"],
                None, &[("keep-ancestors", "0")], &["dry-run", "json"],
            ),
            (
                &["profile", "resolve", "tool", "--dir", "./workspace", "--json"],
                Some("tool"), &[("dir", "./workspace")], &["json"],
            ),
        ];
        for &(args, positional, options, flags) in cases {
            let Ok(ParseOutcome::Matched(parsed)) = parse_in(&BLAZE_APP, args, alloc) else {
                panic!("expected profile subcommand matches");
            };
            assert!(parsed.command_path() == ["blaze", "profile", args[1]]);
            assert_eq!(parsed.positional(0), positional);
            for &(name, value) in options {
                assert_eq!(parsed.opt(name), Some(value));
            }
            for &flag in flags {
                assert!(parsed.flag(flag));
            }
            assert!(matches!(
                parse_in(&BLAZE_APP, &["profile", args[1], "--help"], alloc),
                Ok(ParseOutcome::Help { .. })
            ));
        }
        for (command, required) in [("switch", "GEN_ID"), ("pin", "TARGET"), ("resolve", "COMMAND")] {
            assert!(matches!(
                parse_in(&BLAZE_APP, &["profile", command], alloc),
                Err(CliError::MissingRequiredPositional { name }) if name == required
            ));
        }
    }

    #[test]
    fn size_and_doctor_accept_their_documented_options() {
        let alloc = blaze_own::testing::heap().alloc();
        let ParseOutcome::Matched(size) = must_ok(parse_in(
            &BLAZE_APP, &["size", "a.out", "--save-baseline", "new.json", "--diff", "old.json", "--json"], alloc,
        )) else {
            panic!("expected size matches")
        };
        bstd::test::assert_eq!(size.positional(0), Some("a.out"));
        bstd::test::assert_eq!(size.opt("save-baseline"), Some("new.json"));
        bstd::test::assert_eq!(size.opt("diff"), Some("old.json"));
        assert!(size.flag("json"));
        assert!(parse_in(&BLAZE_APP, &["size", "--json"], alloc).is_err());
        let ParseOutcome::Matched(doctor) = must_ok(parse_in(
            &BLAZE_APP, &["doctor", "--verify-store", "--json"], alloc,
        )) else {
            panic!("expected doctor matches")
        };
        assert!(doctor.flag("verify-store"));
        assert!(doctor.flag("json"));
        assert!(parse_in(&BLAZE_APP, &["doctor", "--", "extra"], alloc).is_err());
    }

    #[test]
    fn stack_protector_modes_are_validated_for_build_run_and_test() {
        let alloc = blaze_own::testing::heap().alloc();
        for command in ["build", "run", "test"] {
            let ParseOutcome::Matched(defaults) =
                must_ok(parse_in(&BLAZE_APP, &[command], alloc))
            else {
                panic!("expected command matches")
            };
            bstd::test::assert_eq!(defaults.opt("stack-protector"), Some("none"));
            for mode in ["none", "strong", "all"] {
                let ParseOutcome::Matched(parsed) =
                    must_ok(parse_in(&BLAZE_APP, &[command, "--stack-protector", mode], alloc))
                else {
                    panic!("expected command matches")
                };
                bstd::test::assert_eq!(parsed.opt("stack-protector"), Some(mode));
            }
            let ParseOutcome::Matched(inline) =
                must_ok(parse_in(&BLAZE_APP, &[command, "--stack-protector=strong"], alloc))
            else {
                panic!("expected command matches")
            };
            bstd::test::assert_eq!(inline.opt("stack-protector"), Some("strong"));
            assert!(parse_in(&BLAZE_APP, &[command, "--stack-protector", "invalid"], alloc).is_err());
        }
    }

    #[test]
    fn affected_selection_flags_are_test_only() {
        let alloc = blaze_own::testing::heap().alloc();
        for (flag, name) in [("--affected", "affected"), ("--all", "all")] {
            let Ok(ParseOutcome::Matched(test)) = parse_in(&BLAZE_APP, &["test", flag], alloc) else {
                panic!("expected blaze test {flag} to parse");
            };
            assert!(test.flag(name));
            for command in ["check", "run"] {
                assert!(matches!(
                    parse_in(&BLAZE_APP, &[command, flag], alloc),
                    Err(CliError::UnknownFlag { flag: rejected, .. }) if rejected == name
                ));
            }
        }
    }

    #[test]
    fn build_requires_jit_or_aot_experimental_flags_and_removes_legacy_flags() {
        let alloc = blaze_own::testing::heap().alloc();

        let Ok(ParseOutcome::Matched(jit)) = parse_in(
            &BLAZE_APP,
            &[
                "build",
                "--jit",
                "--allow-unsafe",
                "--grants",
                "{\"net\":true}",
                "--grant",
                "fs=ro:.",
                "-o",
                "./app",
            ],
            alloc,
        ) else {
            panic!("expected Matched for build --jit");
        };
        assert!(jit.flag("jit"));
        assert!(!jit.flag("aot-experimental"));
        assert!(jit.flag("allow-unsafe"));
        assert_eq!(jit.opt("grants"), Some("{\"net\":true}"));
        assert_eq!(jit.opt("grant"), Some("fs=ro:."));
        assert_eq!(jit.opt("output"), Some("./app"));

        let Ok(ParseOutcome::Matched(aot)) =
            parse_in(&BLAZE_APP, &["build", "--aot-experimental", "-r", "-o", "./app"], alloc)
        else {
            panic!("expected Matched for build --aot-experimental -r");
        };
        assert!(aot.flag("aot-experimental"));
        assert!(aot.flag("release"));

        let Ok(ParseOutcome::Matched(inc)) = parse_in(
            &BLAZE_APP,
            &["build", "--aot-experimental", "--release", "--incremental-link", "-o", "./app"],
            alloc,
        ) else {
            panic!("expected Matched for build --aot-experimental --release --incremental-link");
        };
        assert!(inc.flag("aot-experimental"));
        assert!(inc.flag("release"));
        assert!(inc.flag("incremental-link"));

        let Ok(ParseOutcome::Matched(patch)) = parse_in(
            &BLAZE_APP,
            &["patch", "./my-blaze", "--emit-only", "--no-activate-got", "--", "check"],
            alloc,
        ) else {
            panic!("expected Matched for patch ./my-blaze");
        };
        assert_eq!(patch.positional(0), Some("./my-blaze"));
        assert!(patch.flag("emit-only"));
        assert!(patch.flag("no-activate-got"));
        assert_eq!(patch.passthrough(), &["check"]);

        assert!(matches!(
            parse_in(&BLAZE_APP, &["build", "--aot", "-o", "./app"], alloc),
            Err(CliError::UnknownFlag { flag: "aot", .. })
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["build", "--standalone", "-o", "./app"], alloc),
            Err(CliError::UnknownFlag { flag: "standalone", .. })
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["build", "--deny-stubs"], alloc),
            Err(CliError::UnknownFlag { flag: "deny-stubs", .. })
        ));

        let build = must_some(find_subcommand("build"));
        let help = must_ok(format_help_with_path_in(build.spec, &["blaze", "build"], false, alloc));
        assert!(help.as_str().contains("--jit"));
        assert!(help.as_str().contains("--compile-all"));
        assert!(help.as_str().contains("--aot-experimental"));
        assert!(!help.as_str().contains("--deny-stubs"));
        assert!(help.as_str().contains("--allow-unsafe"));
        assert!(!help.as_str().contains("--allow-unsafe-script"));
        assert!(help.as_str().contains("--grants <SPEC>"));
        assert!(help.as_str().contains("--grant <SPEC>"));
        assert!(!help.as_str().contains("--standalone"));
    }

    #[test]
    fn build_compile_all_rejects_deny_stubs_and_removed_allow_unsafe_script() {
        let alloc = blaze_own::testing::heap().alloc();

        let Ok(ParseOutcome::Matched(eager_build)) =
            parse_in(&BLAZE_APP, &["build", "--compile-all"], alloc)
        else {
            panic!("expected Matched for build --compile-all");
        };
        assert!(eager_build.flag("compile-all"));
        assert!(!eager_build.flag("jit"));
        assert!(!eager_build.flag("aot-experimental"));

        let Ok(ParseOutcome::Matched(jit_eager_build)) =
            parse_in(&BLAZE_APP, &["build", "--jit", "--compile-all"], alloc)
        else {
            panic!("expected Matched for build --jit --compile-all");
        };
        assert!(jit_eager_build.flag("jit"));
        assert!(jit_eager_build.flag("compile-all"));
        assert!(!jit_eager_build.flag("aot-experimental"));

        assert!(matches!(
            parse_in(&BLAZE_APP, &["build", "--deny-stubs"], alloc),
            Err(CliError::UnknownFlag { flag: "deny-stubs", .. })
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["build", "--aot-experimental", "--deny-stubs"], alloc),
            Err(CliError::UnknownFlag { flag: "deny-stubs", .. })
        ));

        for sub in ["check", "build", "run", "test"] {
            assert!(
                matches!(
                    parse_in(&BLAZE_APP, &[sub, "--allow-unsafe-script", "foo"], alloc),
                    Err(CliError::UnknownFlag { flag: "allow-unsafe-script", .. })
                ),
                "{sub} must reject removed --allow-unsafe-script flag"
            );
        }
    }

    #[test]
    fn check_run_and_test_accept_grants_and_allow_unsafe() {
        let alloc = blaze_own::testing::heap().alloc();

        let Ok(ParseOutcome::Matched(checked)) =
            parse_in(&BLAZE_APP, &["check", "--allow-unsafe"], alloc)
        else {
            panic!("expected Matched for check --allow-unsafe");
        };
        assert!(checked.flag("allow-unsafe"));

        for sub in ["run", "test"] {
            let Ok(ParseOutcome::Matched(parsed)) = parse_in(
                &BLAZE_APP,
                &[
                    sub,
                    "--allow-unsafe",
                    "--grants",
                    "@policy.json",
                    "--grants",
                    "@-",
                    "--grant",
                    "all",
                    "--grant",
                    "time",
                ],
                alloc,
            ) else {
                panic!("expected Matched for {sub}");
            };
            assert!(parsed.flag("allow-unsafe"));
            let specs = must_ok(parsed.opt_all("grants", alloc));
            assert_eq!(specs.as_slice(), &["@policy.json", "@-"]);
            let grants = must_ok(parsed.opt_all("grant", alloc));
            assert_eq!(grants.as_slice(), &["all", "time"]);
        }
    }

    #[test]
    fn renamed_export_help_completions_man_and_dynamic_plans_work() {
        let alloc = blaze_own::testing::heap().alloc();

        assert!(matches!(
            parse_in(&BLAZE_APP, &["export"], alloc),
            Err(CliError::RenamedCommand { old: "export", .. })
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["help", "engine-check"], alloc),
            Ok(ParseOutcome::Help { command, .. }) if command.name == "check"
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["completions", "fish"], alloc),
            Ok(ParseOutcome::Matched(m)) if m.positional(0) == Some("fish")
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["completions", "--install"], alloc),
            Ok(ParseOutcome::Matched(m)) if m.flag("install") && m.positional(0).is_none()
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["man", "build", "--out-dir", "./man"], alloc),
            Ok(ParseOutcome::Matched(m)) if m.positional(0) == Some("build") && m.opt("out-dir") == Some("./man")
        ));
        assert!(matches!(
            parse_in(
                &BLAZE_APP,
                &["__complete", "--shell", "fish", "--index", "2", "--", "blaze", "run", "github:rip"],
                alloc
            ),
            Ok(ParseOutcome::Matched(m)) if m.passthrough() == ["blaze", "run", "github:rip"]
        ));

        // Dynamic completion triggers
        let gh_plan = must_ok(plan_completions_in(&BLAZE_APP, &["blaze", "run", "github:rip"], 2, alloc));
        assert_eq!(
            gh_plan.dynamic.as_slice(),
            &[
                DynamicNeed { kind: "github-repo", query: "rip", trigger_prefix: Some("github:") },
                DynamicNeed { kind: "run-target", query: "github:rip", trigger_prefix: None },
            ]
        );

        let run_target_plan = must_ok(plan_completions_in(&BLAZE_APP, &["blaze", "run", "ripg"], 2, alloc));
        assert_eq!(
            run_target_plan.dynamic.as_slice(),
            &[DynamicNeed { kind: "run-target", query: "ripg", trigger_prefix: None }]
        );

        let tilde_plan = must_ok(plan_completions_in(&BLAZE_APP, &["blaze", "run", "~fd"], 2, alloc));
        assert_eq!(
            tilde_plan.dynamic.as_slice(),
            &[DynamicNeed { kind: "run-target", query: "~fd", trigger_prefix: None }]
        );

        let pkg_plan =
            must_ok(plan_completions_in(&BLAZE_APP, &["blaze", "build", "-p", "bl"], 3, alloc));
        assert_eq!(
            pkg_plan.dynamic.as_slice(),
            &[DynamicNeed { kind: "workspace-package", query: "bl", trigger_prefix: None }]
        );
        let sig_plan = must_ok(plan_completions_in(&BLAZE_APP, &["blaze", "sig", "-p", "bl"], 3, alloc));
        assert_eq!(sig_plan.dynamic.as_slice(), pkg_plan.dynamic.as_slice());

        let grant_plan =
            must_ok(plan_completions_in(&BLAZE_APP, &["blaze", "run", "--grant", "f"], 3, alloc));
        assert_eq!(
            grant_plan.dynamic.as_slice(),
            &[DynamicNeed { kind: "grant-shorthand", query: "f", trigger_prefix: None }]
        );

        // Man pages and all 4 shell completion scripts render cleanly.
        let pages = must_ok(render_all_man_pages_in(&BLAZE_APP, &ManOptions::default(), alloc));
        assert!(pages.len() >= 15);
        assert_eq!(pages[0].filename.as_str(), "blaze.1");
        assert!(pages.iter().any(|p| p.filename.as_str() == "blaze-sig.1"));
        assert!(!pages.iter().any(|p| p.filename.as_str().contains("__complete")));

        for shell in [Shell::Fish, Shell::Nushell, Shell::Bash, Shell::Zsh] {
            let script = must_ok(render_completions_in(&BLAZE_APP, shell, alloc));
            assert!(script.as_str().contains("blaze"));
            assert!(script.as_str().contains("__complete"));
        }

        // Legacy CliSpec bridge and usage helper stay in sync.
        let mut usage = FixedString::<4096>::new();
        must_ok(render_usage(&mut usage));
        assert!(usage.as_str().contains("commands: check, build, patch, run, install, profile, test"));
        let root_cli = to_cli_spec_in(None, alloc);
        assert!(root_cli.subcommands.iter().any(|s| s.name.as_str() == "completions"));
        assert!(root_cli.subcommands.iter().any(|s| s.name.as_str() == "man"));
    }

    #[test]
    fn test_accepts_lib_test_and_bin_target_filters() {
        let alloc = blaze_own::testing::heap().alloc();

        let Ok(ParseOutcome::Matched(parsed)) = parse_in(
            &BLAZE_APP,
            &[
                "test",
                "-p",
                "blaze-ladder",
                "--lib",
                "--test",
                "smoke",
                "--test",
                "poly",
                "--bin",
                "tool",
                "--",
                "poly_canon",
            ],
            alloc,
        ) else {
            panic!("expected Matched for test --lib --test --bin");
        };
        assert!(parsed.flag("lib"));
        let tests = must_ok(parsed.opt_all("test", alloc));
        assert_eq!(tests.as_slice(), &["smoke", "poly"]);
        let bins = must_ok(parsed.opt_all("bin", alloc));
        assert_eq!(bins.as_slice(), &["tool"]);
        assert_eq!(parsed.passthrough(), &["poly_canon"]);

        assert!(matches!(
            parse_in(&BLAZE_APP, &["check", "--lib"], alloc),
            Err(CliError::UnknownFlag { flag: "lib", .. })
        ));
        assert!(matches!(
            parse_in(&BLAZE_APP, &["run", "--test", "smoke"], alloc),
            Err(CliError::UnknownFlag { flag: "test", .. })
        ));

        let test_cmd = must_some(find_subcommand("test"));
        let help = must_ok(format_help_with_path_in(test_cmd.spec, &["blaze", "test"], false, alloc));
        assert!(help.as_str().contains("--lib"));
        assert!(help.as_str().contains("--test <NAME>"));
        assert!(help.as_str().contains("--bin <NAME>"));
        assert!(help.as_str().contains("--fail-fast"));
        assert!(help.as_str().contains("--no-fail-fast"));
        assert!(help.as_str().contains("--inventory"));

        let ParseOutcome::Matched(ff) =
            must_ok(parse_in(&BLAZE_APP, &["test", "--fail-fast"], alloc))
        else {
            panic!("expected Matched for test --fail-fast");
        };
        assert!(ff.flag("fail-fast"));
        assert!(!ff.flag("no-fail-fast"));

        let ParseOutcome::Matched(nff) =
            must_ok(parse_in(&BLAZE_APP, &["test", "--no-fail-fast"], alloc))
        else {
            panic!("expected Matched for test --no-fail-fast");
        };
        assert!(!nff.flag("fail-fast"));
        assert!(nff.flag("no-fail-fast"));
    }

    #[test]
    fn manifest_path_option_parses_with_zero_aliases_across_core_commands() {
        let alloc = blaze_own::testing::heap().alloc();

        for sub in ["check", "build", "run", "test"] {
            let entry = must_some(find_subcommand(sub));
            let opt = must_some(entry.spec.opts.iter().find(|o| o.long == "manifest-path"));
            assert_eq!(opt.short, None, "{sub} --manifest-path must have zero short alias");
            assert_eq!(
                entry.spec.opts.iter().filter(|o| o.long.contains("manifest")).count(),
                1,
                "{sub} must define only canonical `--manifest-path` (zero aliases)"
            );

            let Ok(ParseOutcome::Matched(spaced)) =
                parse_in(&BLAZE_APP, &[sub, "--manifest-path", "apps/Cargo.toml"], alloc)
            else {
                panic!("expected Matched for {sub} --manifest-path apps/Cargo.toml");
            };
            assert_eq!(spaced.opt("manifest-path"), Some("apps/Cargo.toml"));

            let Ok(ParseOutcome::Matched(eq)) =
                parse_in(&BLAZE_APP, &[sub, "--manifest-path=apps/Cargo.toml"], alloc)
            else {
                panic!("expected Matched for {sub} --manifest-path=apps/Cargo.toml");
            };
            assert_eq!(eq.opt("manifest-path"), Some("apps/Cargo.toml"));

            assert!(matches!(
                parse_in(&BLAZE_APP, &[sub, "--manifest", "apps/Cargo.toml"], alloc),
                Err(CliError::UnknownFlag { flag: "manifest", .. })
            ));
            assert!(matches!(
                parse_in(&BLAZE_APP, &[sub, "-m", "apps/Cargo.toml"], alloc),
                Err(CliError::UnknownShort { flag: 'm', suggestion: Some("manifest-path") })
            ));

            let help = must_ok(format_help_with_path_in(entry.spec, &["blaze", sub], false, alloc));
            assert!(
                help.as_str().contains("--manifest-path <PATH>"),
                "{sub} help must document --manifest-path <PATH>:\n{}",
                help.as_str()
            );
        }
    }

    #[test]
    fn rpc_subcommand_parses_optional_json_positional_and_has_zero_aliases() {
        let alloc = blaze_own::testing::heap().alloc();

        let entry = must_some(find_subcommand("rpc"));
        assert!(entry.aliases.is_empty(), "rpc must have zero aliases");
        assert!(entry.spec.flags.is_empty());
        assert!(entry.spec.opts.is_empty());

        let Ok(ParseOutcome::Matched(stdin_mode)) = parse_in(&BLAZE_APP, &["rpc"], alloc) else {
            panic!("expected Matched for bare `blaze rpc` (stdin mode)");
        };
        assert_eq!(stdin_mode.positional(0), None);

        let payload = "{\"cmd\":\"check\",\"target\":{\"kind\":\"workspace\"}}";
        let Ok(ParseOutcome::Matched(arg_mode)) =
            parse_in(&BLAZE_APP, &["rpc", payload], alloc)
        else {
            panic!("expected Matched for `blaze rpc <json>`");
        };
        assert_eq!(arg_mode.positional(0), Some(payload));

        assert!(matches!(
            parse_in(&BLAZE_APP, &["rpc", "--json"], alloc),
            Err(CliError::UnknownFlag { flag: "json", .. })
        ));

        let mut usage = FixedString::<4096>::new();
        must_ok(render_usage(&mut usage));
        assert!(usage.as_str().contains("rpc"));
        let root_cli = to_cli_spec_in(None, alloc);
        assert!(root_cli.subcommands.iter().any(|s| s.name.as_str() == "rpc"));
    }

    #[test]
    fn deploy_subcommand_parses_options_flags_and_positional() {
        let alloc = blaze_own::testing::heap().alloc();

        let entry = must_some(find_subcommand("deploy"));
        assert!(entry.aliases.is_empty(), "deploy must have zero aliases");

        let Ok(ParseOutcome::Matched(bare)) = parse_in(&BLAZE_APP, &["deploy"], alloc) else {
            panic!("expected Matched for bare `blaze deploy`");
        };
        assert_eq!(bare.positional(0), None);
        assert_eq!(bare.opt("app"), None);
        assert_eq!(bare.opt("server"), None);
        assert_eq!(bare.opt("domain"), None);
        assert!(bare.opt("token").is_none());
        assert_eq!(bare.opt("port"), None);
        assert!(!bare.flag("dry-run"));
        assert!(!bare.flag("rollback"));
        assert!(!bare.flag("status"));
        assert!(!bare.flag("no-supervisor"));

        let Ok(ParseOutcome::Matched(full)) = parse_in(
            &BLAZE_APP,
            &[
                "deploy",
                "./apps/payments",
                "--app",
                "payments",
                "--server",
                "http://127.0.0.1:9090",
                "--domain",
                "staging.ix.dev",
                "--token",
                "tok-test-secret",
                "--port",
                "8080",
                "--dry-run",
                "--no-supervisor",
            ],
            alloc,
        ) else {
            panic!("expected Matched for full `blaze deploy`");
        };
        assert_eq!(full.positional(0), Some("./apps/payments"));
        assert_eq!(full.opt("app"), Some("payments"));
        assert_eq!(full.opt("server"), Some("http://127.0.0.1:9090"));
        assert_eq!(full.opt("domain"), Some("staging.ix.dev"));
        assert!(full.opt("token") == Some("tok-test-secret"));
        assert_eq!(full.opt("port"), Some("8080"));
        assert!(full.flag("dry-run"));
        assert!(full.flag("no-supervisor"));

        let Ok(ParseOutcome::Matched(ctl)) = parse_in(
            &BLAZE_APP,
            &["deploy", "--rollback", "--status", "--app", "payments"],
            alloc,
        ) else {
            panic!("expected Matched for control flags");
        };
        assert!(ctl.flag("rollback"));
        assert!(ctl.flag("status"));

        assert!(matches!(
            parse_in(&BLAZE_APP, &["deploy", "--unknown-flag"], alloc),
            Err(CliError::UnknownFlag { flag: "unknown-flag", .. })
        ));

        let help = must_ok(format_help_with_path_in(entry.spec, &["blaze", "deploy"], false, alloc));
        assert!(help.as_str().contains("--app <NAME>"));
        assert!(help.as_str().contains("--server <URL>"));
        assert!(help.as_str().contains("--domain <DOMAIN>"));
        assert!(help.as_str().contains("--token <TOKEN>"));
        assert!(help.as_str().contains("--port <PORT>"));
        assert!(help.as_str().contains("--dry-run"));
        assert!(help.as_str().contains("--rollback"));
        assert!(help.as_str().contains("--status"));
        assert!(help.as_str().contains("--no-supervisor"));

        let mut usage = FixedString::<4096>::new();
        must_ok(render_usage(&mut usage));
        assert!(usage.as_str().contains("deploy"));
        let root_cli = to_cli_spec_in(None, alloc);
        assert!(root_cli.subcommands.iter().any(|s| s.name.as_str() == "deploy"));
    }

    #[test]
    fn blaze_app_did_you_mean_suggestions_and_fix_box_rendering() {
        let alloc = blaze_own::testing::heap().alloc();

        // Unknown subcommands on real BLAZE_APP.
        for (typo, expected) in [("tun", "run"), ("chek", "check"), ("clena", "clean")] {
            assert_eq!(
                parse_in(&BLAZE_APP, &[typo], alloc),
                Err(CliError::UnknownSubcommand { name: typo, suggestion: Some(expected) })
            );
        }
        assert_eq!(
            parse_in(&BLAZE_APP, &["zzzzzz"], alloc),
            Err(CliError::UnknownSubcommand { name: "zzzzzz", suggestion: None })
        );

        // Unknown flags on real BLAZE_APP.
        assert_eq!(
            parse_in(&BLAZE_APP, &["check", "--alow-unsafe"], alloc),
            Err(CliError::UnknownFlag { flag: "alow-unsafe", suggestion: Some("allow-unsafe") })
        );
        assert_eq!(
            parse_in(&BLAZE_APP, &["check", "--verbos"], alloc),
            Err(CliError::UnknownFlag { flag: "verbos", suggestion: Some("verbose") })
        );

        // Full command-line preservation + TTY `╭─ fix ──╮` vs plain non-TTY rendering.
        let args = &["tun", "--", "seize"];
        let err = must_err(parse_in(&BLAZE_APP, args, alloc));
        let rich = must_ok(bstd::cli::format_error_in(
            &BLAZE_APP,
            args,
            &err,
            bstd::cli::ErrorRenderOpts::RICH,
            alloc,
        ));
        assert!(bstd::ansi::has_ansi(rich.as_str()));
        let rich_stripped = must_ok(bstd::ansi::strip_in(rich.as_str(), alloc));
        let rp = rich_stripped.as_str();
        let expected_tty_plain = concat!(
            "error  unknown command tun\n",
            "\n",
            "  ╭─ fix ────────────────────────────────────╮\n",
            "  │  Did you mean   blaze run -- seize       │\n",
            "  ╰──────────────────────────────────────────╯\n",
            "\n",
            "  commands: check, build, patch, run, install, profile, test, repl, eval, ci,\n",
            "            inspect, size, doctor, prove, why, explain, clean, gc, peer,\n",
            "            toolchain, warm-toolchain, sysroot, store, completions, man, prof,\n",
            "            replay, top, query, codemod, rpc, mcp, deploy, login, logout, update,\n",
            "            env, home, os, self, version, sig\n",
            "  run blaze --help for full usage\n",
        );
        assert_eq!(rp, expected_tty_plain);
        assert!(!rp.contains("bstd::cli:"), "\n{rp}");
        assert!(!rp.contains('`'), "\n{rp}");

        let plain = must_ok(bstd::cli::format_error_in(
            &BLAZE_APP,
            args,
            &err,
            bstd::cli::ErrorRenderOpts::PLAIN,
            alloc,
        ));
        let p = plain.as_str();
        assert!(!bstd::ansi::has_ansi(p));
        assert!(!p.contains('╭') && !p.contains('│') && !p.contains('╰'));
        let expected_plain = concat!(
            "error: unknown command `tun`\n",
            "  fix: Did you mean `blaze run -- seize`\n",
            "  commands: check, build, patch, run, install, profile, test, repl, eval, ci, inspect, size, doctor, prove, why, explain, clean, gc, peer, toolchain, warm-toolchain, sysroot, store, completions, man, prof, replay, top, query, codemod, rpc, mcp, deploy, login, logout, update, env, home, os, self, version, sig\n",
            "  run `blaze --help` for full usage\n",
        );
        assert_eq!(p, expected_plain);
        assert!(!p.contains("bstd::cli:"), "\n{p}");

        // Gibberish omits `Did you mean` and `╭─ fix` in both modes.
        let gib = must_err(parse_in(&BLAZE_APP, &["zzzzzz"], alloc));
        let gib_rich = must_ok(bstd::cli::format_error_in(
            &BLAZE_APP,
            &["zzzzzz"],
            &gib,
            bstd::cli::ErrorRenderOpts::RICH,
            alloc,
        ));
        let gib_plain = must_ok(bstd::cli::format_error_in(
            &BLAZE_APP,
            &["zzzzzz"],
            &gib,
            bstd::cli::ErrorRenderOpts::PLAIN,
            alloc,
        ));
        assert!(!gib_rich.as_str().contains("Did you mean") && !gib_rich.as_str().contains("╭─ fix"));
        assert!(!gib_plain.as_str().contains("Did you mean") && !gib_plain.as_str().contains("fix:"));
    }

    #[test]
    fn run_accepts_live_and_hot_flags_and_other_commands_refuse_them() {
        let alloc = blaze_own::testing::heap().alloc();
        match parse_in(&BLAZE_APP, &["run", "--live", "--", "--flag"], alloc) {
            Ok(ParseOutcome::Matched(m)) => {
                assert!(m.flag("live"));
                assert!(!m.flag("hot"));
                assert_eq!(m.passthrough(), ["--flag"]);
            }
            other @ (Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) | Err(_)) => {
                panic!("expected matched `run --live`, got {other:?}")
            }
        }
        match parse_in(&BLAZE_APP, &["run", "--hot"], alloc) {
            Ok(ParseOutcome::Matched(m)) => {
                assert!(m.flag("hot"));
            }
            other @ (Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) | Err(_)) => {
                panic!("expected matched `run --hot`, got {other:?}")
            }
        }
        assert!(parse_in(&BLAZE_APP, &["check", "--live"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["test", "--live"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["build", "--hot"], alloc).is_err());
    }

    #[test]
    fn top_subcommand_parses_once_format_theme_interval_and_sort() {
        let alloc = blaze_own::testing::heap().alloc();

        let entry = must_some(find_subcommand("top"));
        assert!(entry.aliases.is_empty());

        let Ok(ParseOutcome::Matched(bare)) = parse_in(&BLAZE_APP, &["top"], alloc) else {
            panic!("expected Matched for bare `blaze top`");
        };
        assert!(!bare.flag("once"));
        assert_eq!(bare.opt("format"), None);
        assert_eq!(bare.opt("theme"), None);
        assert_eq!(bare.opt("interval-ms"), None);
        assert_eq!(bare.opt("sort"), None);

        let Ok(ParseOutcome::Matched(full)) = parse_in(
            &BLAZE_APP,
            &[
                "top",
                "--once",
                "--format",
                "json",
                "--theme",
                "tokyo",
                "--interval-ms",
                "100",
                "--sort",
                "footprint",
            ],
            alloc,
        ) else {
            panic!("expected Matched for full `blaze top`");
        };
        assert!(full.flag("once"));
        assert_eq!(full.opt("format"), Some("json"));
        assert_eq!(full.opt("theme"), Some("tokyo"));
        assert_eq!(full.opt("interval-ms"), Some("100"));
        assert_eq!(full.opt("sort"), Some("footprint"));

        let help = must_ok(format_help_with_path_in(entry.spec, &["blaze", "top"], false, alloc));
        assert!(help.as_str().contains("--once"));
        assert!(help.as_str().contains("--format <FMT>"));
        assert!(help.as_str().contains("--theme <NAME>"));
        assert!(help.as_str().contains("--interval-ms <MS>"));
        assert!(help.as_str().contains("--sort <COL>"));
    }

    #[test]
    fn run_and_build_parse_attested_prebuilt_pgo_profile_and_capability_flags() {
        let alloc = blaze_own::testing::heap().alloc();

        // Attested prebuilt flags on `blaze run`.
        let Ok(ParseOutcome::Matched(from_src)) =
            parse_in(&BLAZE_APP, &["run", "--from-source", "github:owner/repo"], alloc)
        else {
            panic!("expected Matched for `run --from-source`");
        };
        assert!(from_src.flag("from-source"));
        assert!(!from_src.flag("require-attested"));
        assert_eq!(from_src.positional(0), Some("github:owner/repo"));

        let Ok(ParseOutcome::Matched(req_att)) =
            parse_in(&BLAZE_APP, &["run", "--require-attested", "github:owner/repo"], alloc)
        else {
            panic!("expected Matched for `run --require-attested`");
        };
        assert!(req_att.flag("require-attested"));
        assert!(!req_att.flag("from-source"));

        // Capability sandbox flags on `blaze run` (`--opt=val` and repeatable `--opt val`).
        let Ok(ParseOutcome::Matched(caps)) = parse_in(
            &BLAZE_APP,
            &[
                "run",
                "--allow-read=/tmp/in,/var/data",
                "--allow-read",
                "/opt/assets",
                "--allow-write=/tmp/out",
                "--allow-net=api.github.com:443,loopback",
                "--allow-env=RUST_LOG,APP_MODE",
                "--allow-run=git,rg",
                "--pgo-profile",
                "/tmp/ci.blzpgo",
                "--",
                "--app-arg",
            ],
            alloc,
        ) else {
            panic!("expected Matched for `run` with capability + pgo flags");
        };
        assert!(!caps.flag("allow-all"));
        assert_eq!(caps.opt("pgo-profile"), Some("/tmp/ci.blzpgo"));
        assert_eq!(caps.opt("allow-write"), Some("/tmp/out"));
        assert_eq!(caps.opt("allow-net"), Some("api.github.com:443,loopback"));
        assert_eq!(caps.opt("allow-env"), Some("RUST_LOG,APP_MODE"));
        assert_eq!(caps.opt("allow-run"), Some("git,rg"));
        let reads = must_ok(caps.opt_all("allow-read", alloc));
        assert_eq!(reads.as_slice(), &["/tmp/in,/var/data", "/opt/assets"]);
        assert_eq!(caps.passthrough(), ["--app-arg"]);

        let Ok(ParseOutcome::Matched(all)) = parse_in(&BLAZE_APP, &["run", "--allow-all"], alloc)
        else {
            panic!("expected Matched for `run --allow-all`");
        };
        assert!(all.flag("allow-all"));

        // `--pgo-profile` on `blaze build`.
        let Ok(ParseOutcome::Matched(bld)) =
            parse_in(&BLAZE_APP, &["build", "--pgo-profile", "./ci.blzpgo", "-o", "./out"], alloc)
        else {
            panic!("expected Matched for `build --pgo-profile`");
        };
        assert_eq!(bld.opt("pgo-profile"), Some("./ci.blzpgo"));
        assert_eq!(bld.opt("output"), Some("./out"));

        // Non-`run` subcommands refuse `run`-only attested/capability flags.
        assert!(parse_in(&BLAZE_APP, &["check", "--from-source"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["check", "--require-attested"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["build", "--allow-all"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["build", "--allow-read=/tmp"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["test", "--allow-net=example.com"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["test", "--pgo-profile", "ci.blzpgo"], alloc).is_err());
    }

    #[test]
    fn build_parses_emit_stream_bundle_and_core_commands_parse_remote_cache() {
        let alloc = blaze_own::testing::heap().alloc();

        // `--emit-stream-bundle <DIR>` on `blaze build`.
        let Ok(ParseOutcome::Matched(bld)) = parse_in(
            &BLAZE_APP,
            &[
                "build",
                "--emit-stream-bundle",
                "/tmp/stream-out",
                "--remote-cache",
                "https://pkg.ix.dev/orgs/acme",
                "-o",
                "./out",
            ],
            alloc,
        ) else {
            panic!("expected Matched for `build --emit-stream-bundle --remote-cache`");
        };
        assert_eq!(bld.opt("emit-stream-bundle"), Some("/tmp/stream-out"));
        assert_eq!(bld.opt("remote-cache"), Some("https://pkg.ix.dev/orgs/acme"));
        assert_eq!(bld.opt("output"), Some("./out"));

        // `--remote-cache <URL>` accepted on `check`, `run`, and `test`.
        for sub in ["check", "run", "test"] {
            let Ok(ParseOutcome::Matched(m)) = parse_in(
                &BLAZE_APP,
                &[sub, "--remote-cache=https://cdn.pkg.ix.dev/pub/v1"],
                alloc,
            ) else {
                panic!("expected Matched for `{sub} --remote-cache`");
            };
            assert_eq!(m.opt("remote-cache"), Some("https://cdn.pkg.ix.dev/pub/v1"));
        }

        // `--emit-stream-bundle` is `build`-only; `check`, `run`, `test` must refuse it.
        assert!(parse_in(&BLAZE_APP, &["check", "--emit-stream-bundle", "/tmp/x"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["run", "--emit-stream-bundle", "/tmp/x"], alloc).is_err());
        assert!(parse_in(&BLAZE_APP, &["test", "--emit-stream-bundle", "/tmp/x"], alloc).is_err());

        // `--peer <URL>` repeatable on `blaze run`.
        let Ok(ParseOutcome::Matched(run_peers)) = parse_in(
            &BLAZE_APP,
            &[
                "run",
                "--peer",
                "http://10.0.0.5:41729",
                "--peer=https://peer.example.com",
            ],
            alloc,
        ) else {
            panic!("expected Matched for `run --peer`");
        };
        let peers = must_ok(run_peers.opt_all("peer", alloc));
        assert_eq!(peers.as_slice(), &["http://10.0.0.5:41729", "https://peer.example.com"]);
        assert!(parse_in(&BLAZE_APP, &["check", "--peer", "http://10.0.0.5:41729"], alloc).is_err());
    }

    #[test]
    fn self_promote_parses_binary_companions_metadata_and_flags() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(ParseOutcome::Matched(bare)) =
            parse_in(&BLAZE_APP, &["self", "promote", "./blaze"], alloc)
        else {
            panic!("expected Matched for `blaze self promote ./blaze`");
        };
        assert!(bare.command_path() == ["blaze", "self", "promote"]);
        assert!(bare.positional(0) == Some("./blaze"));
        assert!(!bare.flag("verified"));
        assert!(!bare.flag("pin"));
        assert!(!bare.flag("json"));
        assert!(bare.opt("launcher").is_none());
        assert!(bare.opt("fact-shim").is_none());

        let Ok(ParseOutcome::Matched(full)) = parse_in(
            &BLAZE_APP,
            &[
                "self", "promote", "./blaze", "--launcher", "./blaze-launcher",
                "--fact-shim", "./blaze-fact-shim", "--version", "0.2",
                "--src-rev", "abcdef1234", "--store-format", "7", "--verified", "--pin", "--json",
            ],
            alloc,
        ) else {
            panic!("expected Matched for self promote with companions and metadata");
        };
        assert!(full.positional(0) == Some("./blaze"));
        assert!(full.opt("launcher") == Some("./blaze-launcher"));
        assert!(full.opt("fact-shim") == Some("./blaze-fact-shim"));
        assert!(full.opt("version") == Some("0.2"));
        assert!(full.opt("src-rev") == Some("abcdef1234"));
        assert!(full.opt("store-format") == Some("7"));
        assert!(full.flag("verified") && full.flag("pin") && full.flag("json"));
        assert!(
            parse_in(&BLAZE_APP, &["self", "promote"], alloc)
                == Err(CliError::MissingRequiredPositional { name: "BLAZE_BIN" })
        );
        assert!(full.active_command().positionals[0].value_hint == bstd::cli::ValueHint::FilePath);
        for name in ["launcher", "fact-shim"] {
            let opt = must_some(full.active_command().opts.iter().find(|opt| opt.long == name));
            assert!(opt.value_hint == bstd::cli::ValueHint::FilePath);
        }
    }

    #[test]
    fn self_list_use_and_rollback_parse_generation_selection_and_json() {
        let alloc = blaze_own::testing::heap().alloc();
        for command in ["list", "rollback"] {
            for json in [false, true] {
                let words = ["self", command, "--json"];
                let args = if json { &words[..] } else { &words[..2] };
                let Ok(ParseOutcome::Matched(parsed)) = parse_in(&BLAZE_APP, args, alloc) else {
                    panic!("expected Matched for self {command}");
                };
                assert!(parsed.command_path() == ["blaze", "self", command]);
                assert!(parsed.positional(0).is_none());
                assert!(parsed.flag("json") == json);
            }
        }
        for target in ["1", "#1", "0123abcd", "abcdef1234"] {
            let Ok(ParseOutcome::Matched(parsed)) =
                parse_in(&BLAZE_APP, &["self", "use", target, "--json"], alloc)
            else {
                panic!("expected Matched for self use {target}");
            };
            assert!(parsed.command_path() == ["blaze", "self", "use"]);
            assert!(parsed.positional(0) == Some(target));
            assert!(parsed.flag("json"));
        }
        assert!(
            parse_in(&BLAZE_APP, &["self", "use", "--json"], alloc)
                == Err(CliError::MissingRequiredPositional { name: "TARGET" })
        );
    }

    #[test]
    fn self_gc_parses_retention_default_override_and_dry_run() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(ParseOutcome::Matched(bare)) = parse_in(&BLAZE_APP, &["self", "gc"], alloc) else {
            panic!("expected Matched for self gc");
        };
        assert!(bare.opt("keep") == Some("5"));
        assert!(!bare.flag("dry-run") && !bare.flag("json"));
        let Ok(ParseOutcome::Matched(full)) =
            parse_in(&BLAZE_APP, &["self", "gc", "--keep", "2", "--dry-run", "--json"], alloc)
        else {
            panic!("expected Matched for self gc with retention and output flags");
        };
        assert!(full.command_path() == ["blaze", "self", "gc"]);
        assert!(full.opt("keep") == Some("2"));
        assert!(full.flag("dry-run") && full.flag("json"));
        assert!(
            parse_in(&BLAZE_APP, &["self", "gc", "--keep"], alloc)
                == Err(CliError::MissingValue { opt: "keep" })
        );
    }

    #[test]
    fn self_rejects_unknown_flags_and_resolves_both_help_levels() {
        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(
            parse_in(&BLAZE_APP, &["self", "list", "--unknown"], alloc),
            Err(CliError::UnknownFlag { flag: "unknown", .. }),
        ));
        let Ok(ParseOutcome::Help { command, path }) =
            parse_in(&BLAZE_APP, &["self", "--help"], alloc)
        else {
            panic!("expected Help for self");
        };
        assert!(command.name == "self");
        assert!(path.as_slice() == ["blaze", "self"]);
        for name in ["upgrade", "promote", "list", "use", "rollback", "gc"] {
            assert!(command.subcommands.iter().any(|entry| entry.name == name));
            let Ok(ParseOutcome::Help { command, path }) =
                parse_in(&BLAZE_APP, &["self", name, "--help"], alloc)
            else {
                panic!("expected Help for self {name}");
            };
            assert!(command.name == name);
            assert!(path.as_slice() == ["blaze", "self", name]);
            let help = must_ok(format_help_with_path_in(command, path.as_slice(), false, alloc));
            assert!(help.as_str().contains("--json"));
        }
        let Ok(ParseOutcome::Matched(hot_build)) = parse_in(
            &BLAZE_APP,
            &["build", "--bundle=hot", "--fast-dev", "--on-failure=keep-going", "-p", "blaze-cli"],
            alloc,
        ) else {
            panic!("expected Matched for `blaze build --bundle=hot --fast-dev --on-failure=keep-going`");
        };
        assert_eq!(hot_build.opt("bundle"), Some("hot"));
        assert!(hot_build.flag("fast-dev"));
        assert_eq!(hot_build.opt("on-failure"), Some("keep-going"));
        let Ok(ParseOutcome::Matched(bare_bundle)) =
            parse_in(&BLAZE_APP, &["build", "--bundle", "-p", "blaze-cli"], alloc)
        else {
            panic!("expected Matched for bare `blaze build --bundle`");
        };
        assert_eq!(bare_bundle.opt("bundle"), Some("hot"));
        let Ok(ParseOutcome::Matched(all_bundle)) = parse_in(
            &BLAZE_APP,
            &["build", "--bundle=all", "--on-failure=fail-fast", "-p", "blaze-cli"],
            alloc,
        ) else {
            panic!("expected Matched for `blaze build --bundle=all --on-failure=fail-fast`");
        };
        assert_eq!(all_bundle.opt("bundle"), Some("all"));
        assert_eq!(all_bundle.opt("on-failure"), Some("fail-fast"));
        let Ok(ParseOutcome::Matched(test_policy)) =
            parse_in(&BLAZE_APP, &["test", "--on-failure=fail-fast", "-p", "blaze-cli"], alloc)
        else {
            panic!("expected Matched for `blaze test --on-failure=fail-fast`");
        };
        assert_eq!(test_policy.opt("on-failure"), Some("fail-fast"));
        let Ok(ParseOutcome::Matched(self_up)) =
            parse_in(&BLAZE_APP, &["self", "upgrade", "--hot", "--fast-dev"], alloc)
        else {
            panic!("expected Matched for `blaze self upgrade --hot --fast-dev`");
        };
        assert!(self_up.flag("hot"));
        assert!(self_up.flag("fast-dev"));
    }

    #[test]
    fn update_env_home_and_os_subcommands_parse_actions_and_flags() {
        let alloc = blaze_own::testing::heap().alloc();

        let Ok(ParseOutcome::Matched(upd)) = parse_in(&BLAZE_APP, &["update", "--check", "--offline"], alloc) else {
            panic!("expected Matched for `blaze update --check --offline`");
        };
        assert!(upd.flag("check"));
        assert!(upd.flag("offline"));

        let Ok(ParseOutcome::Matched(env_hook)) = parse_in(&BLAZE_APP, &["env", "hook", "zsh"], alloc) else {
            panic!("expected Matched for `blaze env hook zsh`");
        };
        assert_eq!(env_hook.positional(0), Some("hook"));
        assert_eq!(env_hook.positional(1), Some("zsh"));

        let Ok(ParseOutcome::Matched(home_sw)) = parse_in(&BLAZE_APP, &["home", "switch", "--dry-run"], alloc) else {
            panic!("expected Matched for `blaze home switch --dry-run`");
        };
        assert_eq!(home_sw.positional(0), Some("switch"));
        assert!(home_sw.flag("dry-run"));

        let Ok(ParseOutcome::Matched(os_rb)) =
            parse_in(&BLAZE_APP, &["os", "rollback", "3", "--platform", "darwin"], alloc)
        else {
            panic!("expected Matched for `blaze os rollback 3 --platform darwin`");
        };
        assert_eq!(os_rb.positional(0), Some("rollback"));
        assert_eq!(os_rb.positional(1), Some("3"));
        assert_eq!(os_rb.opt("platform"), Some("darwin"));
    }

    #[test]
    fn repl_eval_and_build_emit_shorthand_parse_cleanly() {
        let alloc = blaze_own::testing::heap().alloc();

        for mode in ["jit", "precompiled", "bundle", "standalone", "standalone:full", "standalone:incremental"] {
            let Ok(ParseOutcome::Matched(bld)) =
                parse_in(&BLAZE_APP, &["build", "--emit", mode, "-p", "blaze-api"], alloc)
            else {
                panic!("expected Matched for `blaze build --emit {mode}`");
            };
            assert_eq!(bld.opt("emit"), Some(mode));
        }
        assert!(parse_in(&BLAZE_APP, &["build", "--emit=lazy"], alloc).is_err());

        let Ok(ParseOutcome::Matched(repl)) = parse_in(
            &BLAZE_APP,
            &["repl", "-e", "crates.inspect()", "--session", "dev", "--json"],
            alloc,
        ) else {
            panic!("expected Matched for `blaze repl -e ... --session dev --json`");
        };
        assert_eq!(repl.opt("eval"), Some("crates.inspect()"));
        assert_eq!(repl.opt("edition"), Some("blaze-2026.11"));
        assert_eq!(repl.opt("session"), Some("dev"));
        assert!(repl.flag("json"));

        let Ok(ParseOutcome::Matched(ev)) = parse_in(
            &BLAZE_APP,
            &["eval", "--session", "ci", "crates.rdeps(\"blaze-flow\").build(.{ emit: Precompiled })"],
            alloc,
        ) else {
            panic!("expected Matched for `blaze eval --session ci ...`");
        };
        assert_eq!(ev.opt("session"), Some("ci"));
        assert_eq!(ev.opt("edition"), Some("blaze-2026.11"));
        assert_eq!(
            ev.positional(0),
            Some("crates.rdeps(\"blaze-flow\").build(.{ emit: Precompiled })")
        );

        for command in ["repl", "eval"] {
            let Ok(ParseOutcome::Matched(standard)) =
                parse_in(&BLAZE_APP, &[command, "--edition", "2024", "-e", "1 + 2"], alloc)
            else {
                panic!("expected Rust 2024 override");
            };
            assert_eq!(standard.opt("edition"), Some("2024"));
        }

        let Ok(ParseOutcome::Matched(sess)) = parse_in(&BLAZE_APP, &["eval", "--sessions"], alloc) else {
            panic!("expected Matched for `blaze eval --sessions`");
        };
        assert!(sess.flag("sessions"));
    }

    #[test]
    fn store_usage_and_publish_flags_parse_cleanly() {
        let alloc = blaze_own::testing::heap().alloc();

        let Ok(ParseOutcome::Matched(def)) = parse_in(&BLAZE_APP, &["store"], alloc) else {
            panic!("expected Matched for `blaze store`");
        };
        assert_eq!(def.opt("depth"), None);
        assert!(!def.flag("json"));

        let Ok(ParseOutcome::Matched(usage)) = parse_in(
            &BLAZE_APP,
            &["store", "-d", "3", "--by", "kind", "--top", "16", "--json"],
            alloc,
        ) else {
            panic!("expected Matched for `blaze store -d 3 --by kind --top 16 --json`");
        };
        assert_eq!(usage.opt("depth"), Some("3"));
        assert_eq!(usage.opt("by"), Some("kind"));
        assert_eq!(usage.opt("top"), Some("16"));
        assert!(usage.flag("json"));

        let Ok(ParseOutcome::Matched(pub_cmd)) =
            parse_in(&BLAZE_APP, &["store", "publish", "/tmp/origin", "--signer", "key.hex"], alloc)
        else {
            panic!("expected Matched for `blaze store publish`");
        };
        assert_eq!(pub_cmd.positional(0), Some("publish"));
        assert_eq!(pub_cmd.positional(1), Some("/tmp/origin"));
        assert_eq!(pub_cmd.opt("signer"), Some("key.hex"));
    }

    #[test]
    fn prof_jit_flag_parses_with_and_without_action() {
        let alloc = blaze_own::testing::heap().alloc();

        let Ok(ParseOutcome::Matched(bare_jit)) = parse_in(&BLAZE_APP, &["prof", "--jit"], alloc) else {
            panic!("expected Matched for `blaze prof --jit`");
        };
        assert!(bare_jit.flag("jit"));
        assert!(!bare_jit.flag("json"));
        assert_eq!(bare_jit.positional(0), None);

        let Ok(ParseOutcome::Matched(json_jit)) =
            parse_in(&BLAZE_APP, &["prof", "--jit", "--jit-trace", "jit-latest.tab", "--json"], alloc)
        else {
            panic!("expected Matched for `blaze prof --jit --jit-trace jit-latest.tab --json`");
        };
        assert!(json_jit.flag("jit"));
        assert!(json_jit.flag("json"));
        assert_eq!(json_jit.opt("jit-trace"), Some("jit-latest.tab"));
    }
}
