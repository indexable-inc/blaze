//! `blaze`, on the execution engine (blaze-engine): `blaze check [dir]` (check_command.rs over
//! engine_check.rs), `blaze run [dir]` and `blaze test [dir]` (engine_start.rs: the engine's
//! check, then the program or the tests over what it stored), `blaze clean`, `blaze explain`.
//! This binary performs every effect through bstd and nothing else. `[dir]` is the checkout,
//! relative to where blaze was started, in any spelling a person writes ([`checkout`]); `.` or no
//! argument is the start directory itself, bstd's `Fs::root`. The old request machine
//! (blaze-drive's `Request` and its effect loop here) is gone (2026-11-19).
//!
//! | module | what |
//! |---|---|
//! | [`engine_check`] | the check: the engine's stages, its answer and what it printed |
//! | [`engine_start`] | `run` and `test` from the engine's answer |
//! | [`store`] | records by key, behind the `Store` trait |
//! | [`print`] | findings drawn by blaze-report, the closing line, and the profile |
//!
//! After the command: `--color=auto|always|never` (auto: frames on a terminal or under
//! `CLICOLOR_FORCE`, lines otherwise; blaze_report::frame::detect), `--stats` (the profile's
//! summary line on stderr), `--origin <folder> --origin-key <hex>` (the shared cache).

#![feature(macro_attr, allocator_api, alloc_error_hook, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// Names owns borrowed world columns across a scoped pool join. Its lifetime
// extensions are checked at the construction and dispatch boundaries.
#![deny(unsafe_code)]
#![cfg_attr(all(target_os = "macos", not(test)), no_main)]

mod bin_shelf;
mod body_types;
mod boot_image;
mod code_pool;
// The code index over the home's store: run_parent.rs `Lazy` finds and keeps a program's code
// entries there across commands.
mod code_store;
mod compile_stats;
mod item_name;
pub(crate) use blaze_tool_rt::checkout;
mod clean;
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
mod daemon;
mod data_include;
mod env_cmd;
mod fast_run;
mod fetch;
mod fix;
mod front_load;
mod gc;
mod git_replay;
mod grant_spec;
pub(crate) use blaze_tool_rt::guarded;
mod home;
mod jit_exec;
mod job_texts;
mod launcher_stub;
mod lints;
use blaze_tool_rt::monitor as live_slot;
mod macro_files;
mod macros;
mod multi_target;
mod probe_checker;
mod proc_callers;
mod proc_env;
#[cfg(test)]
mod proc_env_pkg_meta_tests;
#[cfg(test)]
mod proc_env_unknown_tests;
mod proc_runner;
mod names;
mod native_image;
mod native_runner_c;
mod native_cc_cache;
mod native_sysroot;
mod script_modules;
mod scripts;
mod sdk;
mod not_checked;
mod par_split;
mod patch_command;
mod peer;
mod pgo_guard;
mod pgo_sketch;
mod pgo_store;
mod phases;
mod prebuilt_run;
mod cap_sandbox;
mod print;
mod producers;
mod profile_cmd;
mod program;
mod pkg_picker;
mod pkg_selector;
mod single_flight;
// Remote GitHub repository checkout cache (`github:owner/repo[@rev]`, `https://github.com/...`).
mod remote_checkout;
// `--grant <parameter>=<scope>` as bstd's host's `(kind, name)` (run.md; D104 lane's finding).
mod host_grants;
// Live incremental hot-reload watcher & atomic slot-patching driver (`blaze run --live` / `--hot`).
mod hot_reload;
// `blaze run` of a Rust-edition program: in its own process, under the run parent (D103).
mod own_process;
// The run parent's sans-IO half; its driver loop waits on the bstd surface its head names.
#[expect(dead_code, reason = "called once the driver loop lands (run_parent.rs head, NOT HERE 1 to 3)")]
mod run_parent;
// A run's records sent inline over descriptor 3 (run wire `Bytes`), chosen at each caller's seam
// line beside the records folder (files stay the default until its tests pass).
mod run_bytes;
// Every folder blaze writes under a home's and a checkout's `.blaze`, and which clean removes it.
mod layout;
// The run parent's driver loop over bstd's run child; `run_program` is called from program.rs `run` next.
#[expect(dead_code, reason = "program.rs `run` calls run_program in the next step (wiring run-parent-io-1, 'Not wired')")]
mod run_loop;
// What a run that died on a fault or a trap says by name: the function's path, the trap's reason.
mod run_fault;
mod run_ids;
// `blaze run`'s live status line on stderr: blaze-screen's `RunStatus` driven by the run's events.
mod run_line;
mod split_pane_driver;
mod run_names;
// `blaze run`'s program: `-p`, `--bin` and the workspace's defaults.
mod run_package;
mod roster;
mod seal;
// `blaze run`'s start list (run.md stage 7): one mutable root a (program, request shape).
mod start_list;
/// A head as a drive task (D114): its name, source and out.
mod signature;
mod single_file;
mod source_io;
mod source_tree;
mod store;
mod store_usage;
mod sweep;
mod sysroot_stream;
// The sweep's change detection from the system's journal of changes (plan row S1).
mod journal_sweep;
// The journal's checkpoint: a certificate's places, so a no-op replays only what came since (D150).
mod journal_checkpoint;
// The checkout's journal helper: a command's ask (journal_ask.rs), wire (journal_wire.rs), and helper (journal_helper.rs).
#[path = "journal_ask.rs"]
mod journal_driver;
mod journal_ask {
    pub(crate) use crate::journal_driver::{HelperStart, Me, ReadFail, ReplayPolicy, SMALL_CHECKOUT_LEAVES, SocketFits, read_frame};
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    pub(crate) use crate::daemon::Shipped;
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    pub(crate) use crate::journal_driver::Shipped;
}
mod journal_helper;
mod journal_wire;
mod graph;
mod graph_payload;
mod doctest;
mod affected_tests;
mod test_args;
mod jit_test_runner;
mod test_bins;
mod test_cache;
mod test_drive;
mod test_loop;
mod test_run;
mod toolchain;
mod unbuilt_stub;
mod units;
mod unused_deps;
mod native_module_compile;
mod work;
mod check_command;
mod ci_command;
mod doctor_command;
mod tool_dispatch;
mod engine_answer;
mod engine_answer_rows;
mod engine_check;
mod engine_dry;
mod build;
mod engine_ready_edit;
mod engine_ready_check;
mod engine_bodies;
mod engine_body_facts;
mod engine_body_plan;
mod engine_plan_cfg;
mod engine_heads;
mod engine_heads_once;
mod engine_head_consts;
mod engine_head_notes;
mod engine_lines;
mod engine_lints;
mod engine_memory;
mod engine_status;
mod engine_why;
mod engine_names;
mod engine_times;
mod engine_pool;
mod engine_phase_mem;
mod engine_records;
mod engine_body_record;
mod engine_listing_record;
mod engine_member_rows;
mod engine_members_record;
mod engine_native;
mod engine_run_answer;
mod engine_scope_reads;
mod engine_start;
mod engine_scripts;
mod engine_script_reads;
mod engine_seeds;
mod engine_shelf_pages;
mod engine_store;
mod engine_tasks;
mod engine_units;

use core::fmt;

use blaze_drive::{Command, WireError};
use blaze_own::Vec;
use blaze_report::frame::Choice;
use blaze_report::frame::plain::View;
use bstd::args::Args;
use bstd::entry::Status;
use bstd::fs::{Dir, FsError, ReadWrite};
use bstd::io::Missing;
use bstd::mem::Frame;
use bstd::out::{Out, OutError};
use bstd::path::{Path, PathError};
use bstd::{Cx, Io, entry::Error};

use crate::phases::Phases;

/// Both halves and the power-of-two scale are exact in binary64. Only the final
/// sum rounds, to the nearest representable value with ties to even.
#[blaze::pure]
pub(crate) fn metric(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let low = u32::from_le_bytes([a, b, c, d]);
    let high = u32::from_le_bytes([e, f, g, h]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// Maximal nonempty runs whose adjacent pairs satisfy `same`.
pub(crate) fn adjacent_runs<'a, T>(
    mut rest: &'a [T],
    mut same: impl FnMut(&T, &T) -> bool + 'a,
) -> impl Iterator<Item = &'a [T]> + 'a {
    core::iter::from_fn(move || {
        rest.first()?;
        let end = rest.windows(2).position(|pair| {
            let [a, b] = pair else { return false };
            !same(a, b)
        }).map_or(rest.len(), |i| i + 1);
        let run = rest.get(..end)?;
        rest = rest.get(end..)?;
        Some(run)
    })
}

/// One-line experimental notice printed on stderr when running on Windows v0.2.
#[cfg_attr(all(not(windows), not(test)), expect(dead_code, reason = "printed on Windows hosts and asserted in tests"))]
pub(crate) const WINDOWS_EXPERIMENTAL_BANNER: &str =
    "note: Windows support is experimental in v0.2 — please report issues on #1389 or https://discord.gg/KWnzdyJpZ3";

/// Whether `subcommand` emits [`WINDOWS_EXPERIMENTAL_BANNER`] on stderr on Windows hosts.
/// Machine-consumed and installer-hook commands (`__complete`, `rpc`, `mcp`, `toolchain`) stay clean.
#[cfg_attr(all(not(windows), not(test)), expect(dead_code, reason = "called on Windows hosts and asserted in tests"))]
pub(crate) fn show_windows_banner(subcommand: &str) -> bool {
    !matches!(subcommand, "__complete" | "rpc" | "mcp" | "toolchain" | "sysroot")
}

/// The variable `name` of the command's environment as read at its edge (rule 75): `None`
/// when there is no environment grant or the variable is unset. A name that is no variable's,
/// or an `Env` narrowed so it may not read it, is the error naming it, never read as unset
/// (rule 3). The one reader of an edge variable (rule 30).
pub(crate) fn env_var<'e>(env: Option<&'e bstd::env::Env>, name: &str) -> Result<Option<&'e str>, CliError> {
    blaze_tool_rt::cli_util::env_var(env, name).map_err(CliError::from)
}

/// Resolves the explicit `BLAZE_HOME` override from the command's environment (rule 75, rule 30):
/// `Some(path)` when set and non-empty (used directly as the `.blaze` root directory, matching
/// `docs/plan/design/caches.md` and `site/install.sh`), else `None` (callers fall back to
/// `<user_home>/.blaze`).
pub(crate) fn blaze_home<'e>(env: Option<&'e bstd::env::Env>) -> Result<Option<&'e str>, CliError> {
    blaze_tool_rt::cli_util::blaze_home(env).map_err(CliError::from)
}

/// Resolves the user's home root from the command's environment:
/// - Unix: `HOME` (exact existing behavior).
/// - Windows: `HOME` (if set and non-empty), else `USERPROFILE` (`%USERPROFILE%\.blaze`),
///   else `LOCALAPPDATA` (`%LOCALAPPDATA%\.blaze`).
pub(crate) fn user_home<'e>(env: Option<&'e bstd::env::Env>) -> Result<Option<&'e str>, CliError> {
    blaze_tool_rt::cli_util::user_home(env).map_err(CliError::from)
}

/// Why a command stopped: each names its thing (rule 19).
#[derive(Debug)]
pub enum CliError {
    Usage(&'static str),
    CpuSlots(blaze_core::cpu_slots::SlotBackendError),
    /// Dynamic usage refusal from `bstd::cli::parse_in` (unknown flag/command,
    /// invalid value, missing value, or disallowed passthrough), kept inline without heap allocation.
    UsageText(blaze_own::fixed::FixedString<160>),
    /// A word that is no command of blaze and never will be: the commands that do its work.
    NoSuchCommand { command: &'static str, instead: &'static str },
    Missing(Missing),
    /// A variable name blaze reads at its edge is no variable's name ([`env_var`]).
    EnvName(bstd::env::VarNameError),
    /// The command's `Env` was narrowed to other variables and may not read this one
    /// ([`env_var`]): a command's grant that misses a variable it reads, never read as unset.
    EnvNotAllowed(bstd::env::NotAllowed),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
    /// Files whose bytes, read by their tasks, were not the sweep's (`Why::Changed`): the answer
    /// is refused naming them, nothing of theirs was put; checkout-relative, one a line.
    Changed { paths: std::string::String },
    /// A member proc-macro crate's files could not be read whole for its module key
    /// (macro_files.rs), named by path.
    MacroFiles(macro_files::MacroFilesError),
    /// The checkout's leaf table is not one.
    Leaves(WireError),
    /// A file the outline cannot read: not UTF-8, or past 4 GiB.
    Text { what: &'static str },
    /// The fetch state machine failed to settle `unit` after `steps` consecutive steps without
    /// any unit settling (rule 18).
    FetchStalled { unit: blaze_own::String<blaze_own::SharedAlloc<'static>>, steps: u64 },
    /// `blaze-fact-shim` beside blaze is there but could not be read to digest it, while the
    /// sweep followed a native build-script probe (sweep.rs): the OS's reason kept.
    FactShim { kind: std::io::ErrorKind },
    /// SDK resolution failed while following a saved `cc-probe` read, preserving the full
    /// `SdkRefused` diagnostic (path, xcrun status, or underlying I/O error).
    Sdk(blaze_own::String<blaze_own::SharedAlloc<'static>>),
    /// The program did not run: the stage and the function it stopped at (program.rs's form;
    /// the request names the command in [`CliError::Ran`]).
    /// Its one form: the program's manifest refused ([`ManifestRefused`]); every constructor is
    /// one (program.rs, graph.rs, run_package.rs).
    Program(ManifestRefused),
    /// The program of the command typed did not run.
    Ran { command: &'static str, error: ManifestRefused },
    /// The run parent could not start or serve the program in its own process (own_process.rs):
    /// blaze's own failure, so [`program::NOT_RUN`] (L6, D103). Boxed in the process heap
    /// ([`CliError`]'s size).
    OwnProcess(blaze_own::Box<own_process::OwnError, blaze_own::Alloc<'static>>),
    /// `blaze run` with no one program to run (run_package.rs: no such package or binary, a
    /// library, or more than one and no `-p` or `--bin`): a failure before any program starts,
    /// so [`program::NOT_RUN`] like every other one of `run` (L6).
    RunPackage(run_package::PickError),
    /// A `--grant` that cannot reach a hosted program (host_grants.rs): before it starts, so
    /// [`program::NOT_RUN`] (L6).
    HostGrant(host_grants::HostGrantError),
    /// Capability grant specification (`--grants` / `--grant`) failed to classify, load, parse,
    /// validate, or encode (grant_spec.rs).
    GrantSpec(grant_spec::GrantSpecError),
    /// Attested prebuilt resolution refused execution (`SecurityRefusal`, `--require-attested`, or
    /// transport error; `prebuilt_run.rs`).
    Prebuilt(blaze_own::fixed::FixedString<256>),
    /// Compiler-enforced capability sandbox (`--allow-read`/`--allow-write`/`--allow-net`/
    /// `--allow-env`/`--allow-run`, `.blzcap` manifest; `cap_sandbox.rs`) refused configuration.
    CapSandbox(blaze_own::fixed::FixedString<256>),
    /// Portable `.blzpgo` profile (`--pgo-profile`) failed to load, verify, or merge (`pgo_store.rs`).
    PgoProfile(blaze_own::fixed::FixedString<256>),
    Profile(blaze_own::Box<profile_cmd::ProfileCliError, blaze_own::Alloc<'static>>),
    /// Zero-tarball streaming Remote CAS (`--remote-cache` / `BLAZE_REMOTE_CACHE`) refused configuration or transport (`store/remote_cas_client.rs`).
    RemoteCas(blaze_own::fixed::FixedString<256>),
    /// Remote GitHub repository checkout preparation failed (remote_checkout.rs). Boxed in the
    /// process heap (`CliError`'s size cap).
    RemoteCheckout(blaze_own::Box<remote_checkout::RemoteCheckoutError, blaze_own::Alloc<'static>>),
    /// A named origin's read path stopped the command (store.rs; a miss is not this).
    Remote(store::RemoteError),
    /// The one store under the home refused (store.rs `StoreFailure`: no `HOME`, the open, a
    /// put, the commit).
    Store(store::StoreFailure),
    /// The running binary carries no linker id, the tool identity every key starts from.
    BuildId(bstd::host::NoBuildId),
    /// The pool could not run or join a batch's tasks (its frame not made, or a wait that
    /// stopped); a task's own panic or refusal is a failed task, never this.
    Pool(bstd::task::TaskError),
    /// `blaze engine-check` stopped (engine_check.rs).
    EngineCheck(engine_check::EngineCheckError),
    /// This command's proc-macro answers could not be written (proc_runner.rs `ProcRunner::keep`).
    ProcAnswers(proc_runner::KeepError),
    /// `blaze clean` refused (clean.rs): the path that is not blaze's, named.
    Clean(clean::CleanError),
    /// `blaze gc` or store budget configuration refused (gc.rs).
    Gc(gc::GcError),
    JournalHelper(journal_helper::HelperError),
    /// A settled input a task needed could not be read (work.rs, `payload`).
    Input { name: blaze_drive::Name, why: work::InputWhy },
    /// A settled input read for the crate `krate` (its build script's run, say) could not be
    /// read (work.rs `crate_payload`): the crate named beside the input (rule 19).
    CrateInput { krate: &'static str, name: blaze_drive::Name, why: work::InputWhy },
    /// The toolchain's shelf, which gives the target's cfg to the dependency graph (graph.rs),
    /// could not be reached.
    Shelf(toolchain::ShelfError),
    /// The pinned toolchain's manifest could not be read from the shelf.
    Toolchain(blaze_toolchain::ToolchainError),
    /// The command's own code panicked outside any task (a task's panic fails that task): its
    /// message is the panic hook's, above this on the error stream; the profile is written.
    Panicked { command: &'static str },
    /// One file's findings could not be placed or drawn (print.rs `Scratch`): the file and the
    /// frames are named.
    Draw(print::DrawError),
    /// The root manifest's lints could not be read (lints.rs `lints_of`): the key, its line and
    /// an unknown rule's word are named.
    Lints(lints::StepError),
    /// `blaze run`'s names rows (run_names.rs): the program's crates, or their record at the
    /// certificate, could not be had.
    RunNames(run_names::RunNamesError),
    /// `blaze test`'s suite stopped in blaze, not in a test (test_drive.rs): its setup, a
    /// test's start, the loop or the output. Boxed in the process heap ([`CliError`]'s size).
    Test(blaze_own::Box<test_drive::DriveError, blaze_own::Alloc<'static>>),
    /// `blaze test`'s words after `--` were refused (test_args.rs): the refusal, which borrows
    /// the words, was printed on the error stream the line above (main.rs's `StartTests` arm).
    TestArgs,
    /// `blaze test`'s words asked for a pool its plan cannot be (blaze-run zygote.rs).
    TestPool(blaze_run::zygote::PoolError),
    /// `blaze run`'s live status line failed (run_line.rs): its thread, or a write of it.
    RunLine(run_line::RunLineError),
    /// `blaze peer` failed (peer.rs).
    Peer(peer::PeerError),
    /// `blaze self` failed (bin_shelf.rs). Boxed in the process heap (`CliError`'s size cap).
    SelfShelf(blaze_own::Box<bin_shelf::BinShelfError, blaze_own::Alloc<'static>>),
    /// `blaze sysroot` failed (sysroot_stream.rs). Boxed in the process heap (`CliError`'s size cap).
    Sysroot(blaze_own::Box<sysroot_stream::SysrootError, blaze_own::Alloc<'static>>),
    /// `run` or `test` could not start from the engine's answer (engine_start.rs).
    Start(engine_start::StartError),
    /// `blaze build` failed to build or write the executable (build/mod.rs).
    /// Boxed in the process heap (`CliError`'s size cap).
    Export(blaze_own::Box<build::ExportCliError, blaze_own::Alloc<'static>>),
    /// Package picker assets could not be loaded.
    PackagePicker(blaze_own::String<blaze_own::Alloc<'static>>),
    /// Pinned clang toolchain shelf fetch/verification/unpack failed (`clang_shelf.rs`).
    /// Boxed in the process heap (`CliError`'s size cap).
    ClangShelf(blaze_own::Box<blaze_proc_macro::clang_shelf::ClangShelfError, blaze_own::Alloc<'static>>),
    /// The command was stopped by `SIGINT` or `SIGTERM` (`bstd::procs::CommandInterrupt`).
    Interrupted(bstd::procs::By),
    /// Installing the process-wide [`bstd::procs::CommandInterrupt`] signal guard failed.
    Signals(bstd::procs::SignalError),
}

// THE ERROR IS SMALL: a debug build reserves a `Result<_, CliError>` and its `?` residual for
// every `?` of a function for its whole call, so each `?` on the check path cost ~2.4 KiB when
// `CliError` was 1200 bytes (wave-1119 t59: `Test` 1200, `OwnProcess` 1088, `Ran` 1040,
// `Program` 1024). The large payloads are boxed in the process heap (`&'static Heap`, never
// reset: the error outlives every request frame to `main`'s print), or kept in their own small
// form ([`ManifestRefused`]). Next to shrink: `CrateInput` (449), `Input` (433), `JournalHelper`
// (408) and `Store` (400). The asserts after the first hold each payload that grew past it once
// at its own type, so the next growth fails where its writer is editing: `Toolchain` was 1568
// (a 1 KiB path inline) and `EngineCheck` 816 (`ListDiffers`'s 768-byte text) until 2026-11-28;
// blaze-toolchain asserts `ToolchainError` (shelf.rs).
const _: () = assert!(core::mem::size_of::<CliError>() <= 512);
// By hand: `ListDiffers` is 88 (count 8; first: crate 24, fact 1, two values of 24 each, 80);
// every other variant <= 96, so the enum is 96 to 104.
const _: () = assert!(core::mem::size_of::<names::NamesError>() <= 128);
// `NamesWorld` (`WorldRefused`: `WorldWhy::Make`'s `NamesError` 104 + tags, 112 to 120) is no
// longer the largest; the rest are <= 216.
const _: () = assert!(core::mem::size_of::<engine_check::EngineCheckError>() <= 256);
const _: () = assert!(core::mem::size_of::<Result<engine_check::Checked, CliError>>() <= core::mem::size_of::<engine_check::Checked>() + 512);

/// A program's manifest refused before it runs: blaze-ladder's `RunError::Manifest` words, the
/// one `RunError` `run` and `test` make before a program starts (program.rs `dev_overflow`,
/// `dev_profile_panic`; graph.rs `target`; run_package.rs `with_layout`), in its own form so
/// [`CliError`] does not carry the 1000-byte `RunError`. The words are owned as `RunError`'s
/// were, by the same box.
#[derive(Debug)]
pub struct ManifestRefused {
    pub why: Box<str>,
}

impl ManifestRefused {
    /// The refusal of `why`, kept past the frame it was said in.
    pub fn of(why: &dyn fmt::Display, frame: &bstd::mem::Frame) -> ManifestRefused {
        ManifestRefused { why: Box::from(bstd::mem::format_in!(frame, "{why}").as_str()) }
    }
}

impl fmt::Display for ManifestRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // `RunError::Manifest`'s words (blaze-ladder run.rs).
        write!(f, "the package's manifest: {}", self.why)
    }
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CliError::Usage(what) => {
                blaze_cli_spec::blaze_app::render_usage(f)?;
                write!(f, ": {what}")
            }
            CliError::UsageText(what) => f.write_str(what.as_str()),
            CliError::NoSuchCommand { command, instead } => write!(f, "blaze has no `{command}` command: {instead}"),
            CliError::Missing(missing) => write!(f, "{missing}"),
            CliError::EnvName(error) => write!(f, "{error} (main.rs `env_var`)"),
            CliError::EnvNotAllowed(error) => write!(f, "{error} (main.rs `env_var`)"),
            CliError::Path(error) => write!(f, "{error}"),
            CliError::Fs(error) => write!(f, "{error}"),
            CliError::Out(error) => write!(f, "{error}"),
            CliError::Changed { paths } => write!(f, "changed while the command ran; run again (nothing of these was kept):\n{paths}"),
            CliError::MacroFiles(error) => write!(f, "{error}"),
            CliError::Leaves(error) => write!(f, "the checkout's leaf table (in a pointer of {}), of this build's form, is malformed: {error}", blaze_paths::checkout::AT),
            CliError::Text { what } => write!(f, "{what}"),
            CliError::FetchStalled { unit, steps } => write!(
                f,
                "the fetch machine did not settle {unit} within {steps} steps without progress (rule 18)"
            ),
            CliError::FactShim { kind } => write!(f, "cannot read blaze-fact-shim beside blaze while following a native build-script probe: {kind} (sweep.rs)"),
            CliError::Sdk(why) => write!(f, "{why}"),
            CliError::Program(error) => write!(f, "the program: {error}"),
            CliError::Ran { command, error } => write!(f, "blaze {command}: {error}"),
            CliError::OwnProcess(error) => write!(f, "{error}"),
            CliError::RunPackage(why) => write!(f, "{why}"),
            CliError::HostGrant(error) => write!(f, "{error}"),
            CliError::GrantSpec(error) => write!(f, "{error}"),
            CliError::Prebuilt(msg) => f.write_str(msg.as_str()),
            CliError::CapSandbox(msg) => f.write_str(msg.as_str()),
            CliError::Profile(error) => fmt::Display::fmt(&**error, f),
            CliError::PgoProfile(msg) => f.write_str(msg.as_str()),
            CliError::RemoteCas(msg) => f.write_str(msg.as_str()),
            CliError::RemoteCheckout(error) => write!(f, "{error}"),
            CliError::Remote(error) => write!(f, "{error}"),
            CliError::Store(failure) => write!(f, "{failure}"),
            CliError::BuildId(error) => write!(f, "{error}: blaze keys every record by its own code and will not run without that id"),
            CliError::Pool(error) => write!(f, "{error}"),
            CliError::EngineCheck(error) => write!(f, "check: {error}"),
            CliError::ProcAnswers(error) => write!(f, "{error}"),
            CliError::Clean(error) => write!(f, "{error}"),
            CliError::Gc(error) => write!(f, "{error}"),
            CliError::JournalHelper(error) => write!(f, "{error}"),
            CliError::Input { name, why } => write!(f, "the input {name} a task needed could not be read: {why}"),
            CliError::CrateInput { krate, name, why } => write!(f, "the input {name} the crate `{krate}` needed could not be read: {why}"),
            CliError::Shelf(error) => write!(f, "{error}"),
            CliError::Toolchain(error) => write!(f, "the pinned toolchain: {error}"),
            CliError::Panicked { command } => write!(f, "blaze {command} panicked (its message is above); what it had done is in {}", blaze_paths::checkout::PROFILE),
            CliError::Draw(error) => write!(f, "{error}"),
            CliError::Lints(error) => write!(f, "{error}"),
            CliError::RunNames(error) => write!(f, "{error}"),
            CliError::Test(error) => write!(f, "{error}"),
            CliError::TestArgs => write!(f, "`blaze test`'s words after `--` were refused (the line above, test_args.rs)"),
            CliError::TestPool(error) => write!(f, "`blaze test`'s pool: {error}"),
            CliError::Start(error) => write!(f, "{error}"),
            CliError::Export(error) => write!(f, "{error}"),
            CliError::PackagePicker(error) => write!(f, "{error}"),
            CliError::ClangShelf(error) => write!(f, "{error}"),
            CliError::RunLine(error) => write!(f, "{error}"),
            CliError::Peer(error) => write!(f, "{error}"),
            CliError::SelfShelf(error) => write!(f, "{error}"),
            CliError::Sysroot(error) => write!(f, "{error}"),
            CliError::CpuSlots(error) => write!(f, "could not reserve CPU slots: {error}"),
            CliError::Interrupted(by) => write!(f, "interrupted by {}", by.name()),
            CliError::Signals(error) => write!(f, "command signal handler: {error}"),
        }
    }
}

/// Checks whether the command's unified [`bstd::procs::CommandInterrupt`] token has been cancelled
/// by `SIGINT` or `SIGTERM`.
#[inline]
pub(crate) fn check_cancelled() -> Result<(), CliError> {
    match bstd::procs::CancelToken::active().reason() {
        Some(by) => Err(CliError::Interrupted(by)),
        None => Ok(()),
    }
}

/// Extracts the stopping signal from any `CliError` variant representing a graceful signal
/// cancellation across all commands (`check`, `build`, `run`, `test`, `warm-toolchain`, `gc`,
/// `store`, `ci`, `prof`, `codemod`).
pub(crate) fn interrupted_by(error: &CliError) -> Option<bstd::procs::By> {
    if let CliError::Interrupted(by) | CliError::EngineCheck(engine_check::EngineCheckError::Stopped { by, .. }) = error {
        return Some(*by);
    }
    if let CliError::Test(err) = error {
        if let test_drive::DriveError::Interrupted { by, .. } = err.as_ref() {
            return Some(*by);
        }
    }
    if let CliError::Export(err) = error {
        if let build::ExportCliError::Interrupted(by) = err.as_ref() {
            return Some(*by);
        }
    }
    None
}

impl core::error::Error for CliError {}

blaze_own::enum_from!(CliError {
    Missing(Missing),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
    BuildId(bstd::host::NoBuildId),
    Lints(lints::StepError),
    JournalHelper(journal_helper::HelperError),
    GrantSpec(grant_spec::GrantSpecError),
});

/// `blaze run` and `test` fail on any finding, lints included (bottom.md 11); `check` reports.
/// A body whose types were not checked (`body_types::TYPES_NOT_CHECKED`) says what the command
/// left out, not what is wrong with the program: it is no error, and the closing line says
/// "incomplete" for it (`check_coverage`).
fn every_rule(rule: u16) -> bool {
    // A names warning (D111's include outside its package; a test marked twice) is never an
    // error.
    !names::warning(rule)
        && rule != unused_deps::UNUSED_DEPENDENCY_WARN
        && rule != body_types::TYPES_NOT_CHECKED
        && rule != body_types::BORROWS_NOT_CHECKED
        // A task that failed only because one it needs failed: its root is the failure.
        && rule != work::WAITED
        && (body_types::BORROWS_ARE_ERRORS || rule != body_types::BORROWS)
        // A lint finding's level is the step's, decided when printed (rule 81): every step's is
        // advice today, never an error, so no lint changes the exit status (lints.rs `level_of`).
        && !lints::is_lint(rule)
}

/// What follows the command word.
pub(crate) struct Flags<'a> {
    dir: Option<&'a str>,
    /// `--manifest-path <path>`: path to `Cargo.toml` relative to the checkout anchor
    /// (e.g. `apps/Cargo.toml`), keeping sibling `../crates/*` path deps inside the anchor.
    pub(crate) manifest_path: Option<&'a str>,
    color: Choice,
    stats: bool,
    /// `--offline`: forbid network access (e.g. on-demand clang shelf fetch fails loudly naming
    /// `blaze warm-toolchain` and the expected shelf path).
    pub(crate) offline: bool,
    /// Resolved before prebuilt selection, reused by the source checkout.
    github_commit: Option<blaze_git::Oid>,
    refresh_github: bool,
    /// `--each`: every consequence finding (a task waiting on a failed one, an item not
    /// checked) drawn one by one as well as counted under its cause (print.rs `Shown::each`).
    each: bool,
    /// `--verbose` / `-v`: print verbose diagnostic notes (including per-file notes for
    /// cfg-excluded modules, `engine_body_plan.rs`).
    verbose: bool,
    origin: Option<&'a str>,
    origin_key: Option<&'a str>,
    /// `--grant name=value` pairs for backward-compatible `bstd` hosted grants (run.md).
    grants: std::vec::Vec<(&'a str, &'a str)>,
    /// Raw `--grants <spec>` arguments (inline `{...}`, `@file.json`, or `@-`).
    pub(crate) grants_specs: std::vec::Vec<&'a str>,
    /// Raw `--grant <spec>` arguments in command-line order (supports bare shorthands like
    /// `all`, `net`, `time`, `env-write`, `fs=ro:.`, as well as `<param>=whole`).
    pub(crate) raw_grants: std::vec::Vec<&'a str>,
    /// The words after `--`: the program's own arguments.
    program: std::vec::Vec<&'a str>,
    /// `--workers N`: at most N of a batch's tasks at once, within the power and CPU slot budget.
    /// It never changes a record.
    workers: Option<core::num::NonZeroU32>,
    pub(crate) power: blaze_core::cores::PowerMode,
    /// `--status-every <seconds>`: `engine-check` writes one line of where it stands to stderr
    /// each interval (engine_status.rs `line`).
    status_every: Option<core::num::NonZeroU32>,
    /// `--view person|agent|json` (D70); none asked: by whether the output is a terminal.
    view: Option<View>,
    /// `--fix <selector>...`: the arguments that are its selectors, `start..end` of the list.
    fix: Option<(usize, usize)>,
    /// `--verify`: explicit verification flag (on by default during `blaze check`).
    verify: bool,
    /// `--no-verify`: opt out of automatic proof-carrying verification during `blaze check`.
    no_verify: bool,
    pub(crate) no_reflect_patches: bool,
    /// Canonical subcommand parsed from argv (`"check"`, `"build"`, `"run"`, `"test"`, ...).
    pub(crate) subcommand: &'a str,
    /// All `-p <pkg>` values in CLI order (for reconstructing invoked commands in fix hints).
    pub(crate) packages: std::vec::Vec<&'a str>,
    /// `-p <package>` and `--bin <name>`: which program `blaze run` or `blaze build` picks (run_package.rs).
    select: run_package::Select<'a>,
    /// `--lib`: check and run only library unit tests (`blaze test`).
    pub(crate) test_lib: bool,
    /// `--doc`: check and run only library documentation tests (`blaze test`).
    pub(crate) test_doc: bool,
    /// `--test <name>`: integration test target(s) to check and run (`blaze test`, repeatable).
    pub(crate) test_targets: std::vec::Vec<&'a str>,
    /// `--bin <name>`: binary target(s) to check and run (`blaze test`, repeatable).
    pub(crate) test_bins: std::vec::Vec<&'a str>,
    /// `--fail-fast` / `--no-fail-fast`: whether `blaze test` stops starting queued tests after the first failure.
    pub(crate) test_fail_fast: Option<blaze_run::plan::FailFast>,
    /// `--open`: opt-in to opening the Explore web page in the browser on `blaze run` (default: off).
    open: blaze_run::viewer::OpenExplore,
    /// `--live` (alias `--hot`): watch workspace sources and atomically hot-patch edited functions
    /// in the already-running child process without restarting it.
    pub(crate) live: bool,
    /// `-q` / `--quiet`: suppress `blaze run`'s persistent status lines and live TUI on stderr.
    quiet: bool,
    /// `-o <path>` / `--output <path>`: where `blaze build` writes the executable.
    output: Option<&'a str>,
    /// `--out-dir <dir>`: the root for `blaze build` outputs.
    out_dir: Option<&'a str>,
    /// The first target's spelling, also used by single-target tools and remedy hints.
    target: Option<&'a str>,
    /// Canonical build/check targets, deduplicated in encounter order.
    targets: blaze_own::FixedVec<graph::TargetTriple, { graph::TargetTriple::ALL.len() }>,
    /// The target selected by the native build/check driver for the current pass.
    pub(crate) active_target: Option<graph::TargetTriple>,
    /// `--release` / `-r`: deprecated alias on `blaze build` (warn and guide toward `--jit` / `--aot-experimental`).
    release: bool,
    /// `--jit`: build a fast slot-based JIT + persisted PGO executable (`blaze build`, primary path).
    pub(crate) jit: bool,
    /// `--aot-experimental`: opt-in experimental standalone AOT native executable export (`blaze build`).
    pub(crate) aot_experimental: bool,
    /// `--incremental-link`: enable padded-slot + GOT incremental AOT linking even with `--release`.
    pub(crate) incremental_link: bool,
    /// `--opt-all`: optimize all functions with the optimizing backend in `blaze build --aot-experimental` (default optimizes hot/PGO paths only).
    pub(crate) opt_all: bool,
    /// `--slots <path>`: explicit baseline `.blaze-slots` sidecar for `blaze patch`.
    pub(crate) patch_slots: Option<&'a str>,
    /// `--overlay-out <path>`: explicit output `.bzov` overlay path for `blaze patch`.
    pub(crate) patch_overlay_out: Option<&'a str>,
    /// `--emit-only`: write the `BZOV01` overlay without launching `<target-bin>` (`blaze patch`).
    pub(crate) patch_emit_only: bool,
    /// `--no-activate-got`: do not activate GOT stubs in `<target-bin>` (`blaze patch`).
    pub(crate) patch_no_activate_got: bool,
    /// `--compile-all`: eagerly compile all reachable functions to CodeRecords in parallel (JIT, no AOT linking).
    pub(crate) compile_all: bool,
    /// `--bundle=<hot|all>`: embed hot functions and entry roots or the full reachable closure.
    pub(crate) bundle: Option<crate::build::BundleScope>,
    /// `--fast-dev`: skip expensive multi-pass optimization on cold/dev functions (`OptTier::FastDev`).
    pub(crate) fast_dev: bool,
    /// `--on-failure=<keep-going|fail-fast>`: explicit abort policy for `blaze build` and `blaze test`.
    pub(crate) failure_policy: Option<crate::code_pool::FailurePolicy>,
    /// `--emit=jit|precompiled|bundle|standalone`: canonical build output mode ADT.
    pub(crate) emit: Option<blaze_api::EmitMode>,
    /// Link mode for `EmitMode::Standalone` (`Full` default on `--release`, `Incremental` on dev).
    pub(crate) link_mode: Option<blaze_api::LinkMode>,
    /// `--lto=thin|full`: LTO mode for `EmitMode::Standalone` (`Thin` default item-incremental,
    /// `Full` whole-program LTO + ICF).
    pub(crate) lto_mode: Option<blaze_api::LtoMode>,
    /// `--allow-unsafe`: allow `unsafe` code in capability-checked builds/runs/tests/checks.
    pub(crate) allow_unsafe: bool,
    /// `--from-source` / `--require-attested`: prebuilt policy for remote `blaze run` (`prebuilt_run.rs`).
    pub(crate) prebuilt_policy: blaze_fetch::attested::PrebuiltPolicy,
    /// `--pgo-profile <path.blzpgo>`: external portable `.blzpgo` profile to lattice-merge (`pgo_store.rs`).
    pub(crate) pgo_profile: Option<&'a str>,
    /// `--emit-stream-bundle <dir>`: emit startup-priority `BZST01` chunks + `monorepo-index.bzmi` (`build/mod.rs`).
    pub(crate) emit_stream_bundle: Option<&'a str>,
    /// `--remote-cache <url>`: zero-tarball streaming Remote CAS endpoint (`store/remote_cas_client.rs`).
    pub(crate) remote_cache: Option<&'a str>,
    /// `--peer <url>`: P2P cryptographic chunk swarm peer URLs (`prebuilt_run.rs`).
    pub(crate) swarm_peers: std::vec::Vec<&'a str>,
    /// `--allow-read=<paths>`: capability sandbox read-path allowlist (`cap_sandbox.rs`).
    pub(crate) cap_allow_read: std::vec::Vec<&'a str>,
    /// `--allow-write=<paths>`: capability sandbox write-path allowlist (`cap_sandbox.rs`).
    pub(crate) cap_allow_write: std::vec::Vec<&'a str>,
    /// `--allow-net=<hosts>`: capability sandbox network allowlist (`cap_sandbox.rs`).
    pub(crate) cap_allow_net: std::vec::Vec<&'a str>,
    /// `--allow-env=<vars>`: capability sandbox environment allowlist (`cap_sandbox.rs`).
    pub(crate) cap_allow_env: std::vec::Vec<&'a str>,
    /// `--allow-run=<exes>`: capability sandbox subprocess allowlist (`cap_sandbox.rs`).
    pub(crate) cap_allow_run: std::vec::Vec<&'a str>,
    /// `--allow-all`: disable capability sandbox restrictions (`cap_sandbox.rs`).
    pub(crate) cap_allow_all: bool,
    /// `--names-oracle`: `check` decides every crate's names twice and compares them (D158 step
    /// 1, engine_names.rs `NamesOracle`).
    names_oracle: engine_names::NamesOracle,
    /// `--driver=ready|phases`: the driver `check` is forced to run an edit on (D187;
    /// engine_ready_edit.rs `Driver`), an error when it cannot serve the edit. `None` (the
    /// default): chosen once, up front, by engine_ready_edit.rs `choose_driver` and named on the
    /// profile's `driver:` line.
    driver: Option<engine_ready_edit::Driver>,
    /// `--block-scopes=bodies|modules` (D189 step 4, rule 78): whether a body's blocks are
    /// modules of the crate solve (`modules`, the default) or each body's own `BodyScope`
    /// (`bodies`). Step 4: `bodies` runs the whole-crate differential inside `--names-oracle`
    /// (engine_names.rs `NamesOracle::Blocks`); the engine's records stay `modules`.
    block_scopes: blaze_scope::surface::BlockScopes,
}

impl<'a> Flags<'a> {
    pub(crate) fn reflect_patches(&self) -> blaze_proc_macro::hook::ComptimePatch {
        use blaze_proc_macro::hook::ComptimePatch;
        if self.no_reflect_patches { ComptimePatch::Off } else { ComptimePatch::On }
    }

    pub(crate) fn empty() -> Flags<'a> {
        Flags {
            view: None,
            fix: None,
            verify: false,
            no_verify: false,
            no_reflect_patches: false,
            dir: None,
            manifest_path: None,
            color: Choice::Auto,
            stats: false,
            offline: false,
            github_commit: None,
            refresh_github: false,
            each: false,
            verbose: false,
            origin: None,
            origin_key: None,
            grants: std::vec::Vec::new(),
            grants_specs: std::vec::Vec::new(),
            raw_grants: std::vec::Vec::new(),
            program: std::vec::Vec::new(),
            workers: None,
            power: blaze_core::cores::PowerMode::Auto,
            status_every: None,
            subcommand: "check",
            packages: std::vec::Vec::new(),
            select: run_package::Select::NONE,
            test_lib: false,
            test_doc: false,
            test_targets: std::vec::Vec::new(),
            test_bins: std::vec::Vec::new(),
            test_fail_fast: None,
            open: blaze_run::viewer::OpenExplore::No,
            live: false,
            quiet: false,
            output: None,
            out_dir: None,
            target: None,
            targets: blaze_own::FixedVec::new(),
            active_target: None,
            release: false,
            jit: false,
            aot_experimental: false,
            incremental_link: false,
            opt_all: false,
            patch_slots: None,
            patch_overlay_out: None,
            patch_emit_only: false,
            patch_no_activate_got: false,
            compile_all: false,
            bundle: None,
            fast_dev: false,
            failure_policy: None,
            emit: None,
            link_mode: None,
            lto_mode: None,
            allow_unsafe: false,
            prebuilt_policy: blaze_fetch::attested::PrebuiltPolicy::PreferPrebuilt,
            pgo_profile: None,
            emit_stream_bundle: None,
            remote_cache: None,
            swarm_peers: std::vec::Vec::new(),
            cap_allow_read: std::vec::Vec::new(),
            cap_allow_write: std::vec::Vec::new(),
            cap_allow_net: std::vec::Vec::new(),
            cap_allow_env: std::vec::Vec::new(),
            cap_allow_run: std::vec::Vec::new(),
            cap_allow_all: false,
            names_oracle: engine_names::NamesOracle::Off,
            driver: None,
            block_scopes: blaze_scope::surface::BlockScopes::Modules,
        }
    }

    /// Resolves `--target <TRIPLE>` (defaulting to the host triple when omitted).
    pub(crate) fn target_triple(&self) -> Result<graph::TargetTriple, CliError> {
        match self.active_target.or_else(|| self.targets.first().copied()) {
            Some(target) => Ok(target),
            None => graph::TargetTriple::resolve(self.target),
        }
    }

    pub(crate) fn targets(&self) -> &[graph::TargetTriple] {
        self.targets.as_slice()
    }

    pub(crate) fn multi_target_count(&self) -> usize {
        self.targets.len().max(1)
    }

    pub(crate) fn validate_offline_origin(&self) -> Result<(), CliError> {
        if self.offline && self.origin.and_then(|raw| raw.split_once("://")).map_or(false, |(scheme, _)| {
            scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https")
        }) {
            return Err(CliError::Usage("--offline requires a local folder for --origin"));
        }
        Ok(())
    }

    fn github_run(&self) -> bool {
        self.subcommand == "run" && self.dir.map_or(false, blaze_fetch::github::is_remote_spec)
    }

    /// Formats the invoked subcommand plus relevant target, safety, and passthrough arguments
    /// (without a leading `"blaze "`) for actionable remedy hints.
    pub(crate) fn rerun_command_in<'f>(&self, frame: &'f Frame) -> &'f str {
        let sub = if self.subcommand.is_empty() { "check" } else { self.subcommand };
        let has_extra = self.dir.is_some()
            || self.offline
            || self.refresh_github
            || self.manifest_path.is_some()
            || !self.packages.is_empty()
            || self.select.package.is_some()
            || self.test_lib
            || self.test_doc
            || self.test_fail_fast.is_some()
            || !self.test_targets.is_empty()
            || !self.test_bins.is_empty()
            || self.select.bin.is_some()
            || self.output.is_some()
            || self.out_dir.is_some()
            || self.target.is_some()
            || self.emit_stream_bundle.is_some()
            || self.remote_cache.is_some()
            || self.jit
            || self.aot_experimental
            || self.lto_mode.is_some()
            || self.opt_all
            || self.compile_all
            || self.bundle.is_some()
            || self.failure_policy.is_some()
            || self.live
            || self.no_reflect_patches
            || !self.program.is_empty();
        if !has_extra {
            return work::held_str(sub, frame);
        }
        let mut out = blaze_own::String::new_in(frame);
        out.push_str(sub);
        if let Some(dir) = self.dir {
            push_shell_arg(&mut out, dir);
        }
        if self.offline {
            out.push_str(" --offline");
        }
        if self.refresh_github {
            out.push_str(" --refresh");
        }
        if let Some(manifest) = self.manifest_path {
            out.push_str(" --manifest-path");
            push_shell_arg(&mut out, manifest);
        }
        if !self.packages.is_empty() {
            for &pkg in &self.packages {
                out.push_str(" -p");
                push_shell_arg(&mut out, pkg);
            }
        } else if let Some(pkg) = self.select.package {
            out.push_str(" -p");
            push_shell_arg(&mut out, pkg);
        }
        if self.test_lib {
            out.push_str(" --lib");
        }
        if self.test_doc {
            out.push_str(" --doc");
        }
        match self.test_fail_fast {
            Some(blaze_run::plan::FailFast::On) => out.push_str(" --fail-fast"),
            Some(blaze_run::plan::FailFast::Off) => out.push_str(" --no-fail-fast"),
            None => {}
        }
        for &target in &self.test_targets {
            out.push_str(" --test");
            push_shell_arg(&mut out, target);
        }
        if !self.test_bins.is_empty() {
            for &bin in &self.test_bins {
                out.push_str(" --bin");
                push_shell_arg(&mut out, bin);
            }
        } else if let Some(bin) = self.select.bin {
            out.push_str(" --bin");
            push_shell_arg(&mut out, bin);
        }
        if let Some(output) = self.output {
            out.push_str(" -o");
            push_shell_arg(&mut out, output);
        }
        if let Some(dir) = self.out_dir {
            out.push_str(" --out-dir");
            push_shell_arg(&mut out, dir);
        }
        if self.targets.len() > 1 {
            for target in &self.targets {
                out.push_str(" --target");
                push_shell_arg(&mut out, target.as_str());
            }
        } else if let Some(target) = self.target {
            out.push_str(" --target");
            push_shell_arg(&mut out, target);
        }
        if let Some(dir) = self.emit_stream_bundle {
            out.push_str(" --emit-stream-bundle");
            push_shell_arg(&mut out, dir);
        }
        if let Some(url) = self.remote_cache {
            out.push_str(" --remote-cache");
            push_shell_arg(&mut out, url);
        }
        if let Some(emit) = self.emit {
            out.push_str(" --emit=");
            out.push_str(emit.cli_str());
        } else {
            if self.jit {
                out.push_str(" --jit");
            }
            if self.aot_experimental {
                out.push_str(" --aot-experimental");
            }
            if self.compile_all {
                out.push_str(" --compile-all");
            }
            if let Some(scope) = self.bundle {
                out.push_str(" --bundle=");
                out.push_str(scope.as_str());
            }
        }
        if let Some(policy) = self.failure_policy {
            out.push_str(" --on-failure=");
            out.push_str(policy.as_str());
        }
        if let Some(lto) = self.lto_mode {
            out.push_str(" --lto=");
            out.push_str(lto.as_str());
        }
        if self.opt_all {
            out.push_str(" --opt-all");
        }
        if self.live {
            out.push_str(" --live");
        }
        if self.no_reflect_patches {
            out.push_str(" --no-reflect-patches");
        }
        if !self.program.is_empty() {
            out.push_str(" --");
            for &arg in &self.program {
                push_shell_arg(&mut out, arg);
            }
        }
        work::held_str(out.as_str(), frame)
    }
}

fn needs_shell_quote(word: &str) -> bool {
    word.is_empty()
        || !word.bytes().all(|b| {
            b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'/' | b':' | b'@' | b'=' | b'+' | b',')
        })
}

fn push_shell_word(out: &mut blaze_own::String<&Frame>, word: &str) {
    if !needs_shell_quote(word) {
        out.push_str(word);
        return;
    }
    out.push('\'');
    for ch in word.chars() {
        if ch == '\'' {
            out.push_str("'\\''");
        } else {
            out.push(ch);
        }
    }
    out.push('\'');
}

fn push_shell_arg(out: &mut blaze_own::String<&Frame>, word: &str) {
    out.push(' ');
    push_shell_word(out, word);
}

pub(crate) use blaze_tool_rt::cli_util::format_usage_text;

pub(crate) fn parse_error_to_cli(error: bstd::cli::CliError<'_>) -> CliError {
    match error {
        bstd::cli::CliError::InvalidValue { opt: "target", value: "" } => {
            CliError::Usage("--target contains an empty triple; supply a triple between commas")
        }
        bstd::cli::CliError::RenamedCommand { old, .. } => {
            if let Some(ren) = blaze_cli_spec::blaze_app::BLAZE_APP.renamed.iter().find(|r| r.old == old) {
                CliError::NoSuchCommand { command: ren.old, instead: ren.message }
            } else {
                CliError::UsageText(format_usage_text(&error))
            }
        }
        other => CliError::UsageText(format_usage_text(&other)),
    }
}

fn flags(args: &Args) -> Result<Flags<'_>, CliError> {
    parse_flags(args, |_| {})
}

pub(crate) fn flags_in<'a>(args: &'a Args, frame: &Frame) -> Result<Flags<'a>, CliError> {
    parse_flags_in(args, frame, |_| {})
}

fn parse_flags<'a>(args: &'a Args, package: impl FnMut(&'a str)) -> Result<Flags<'a>, CliError> {
    let frame = flags_frame(args.len())?;
    parse_flags_in(args, &frame, package)
}

fn flags_frame(words: usize) -> Result<Frame, CliError> {
    // An inline repeatable option needs an argv slice, a name/value pair
    // and an opt_all entry, plus spare capacity as both lists grow.
    let reserve = words.checked_mul(256).ok_or(CliError::Usage("too many CLI arguments"))?.max(1 << 16);
    Frame::with_reserve(reserve, bstd::mem::Tag::Other)
        .map_err(|_| CliError::Text { what: "cannot reserve scratch frame for CLI flags" })
}

pub(crate) fn parse_flags_in<'a>(
    args: &'a Args,
    frame: &Frame,
    package: impl FnMut(&'a str),
) -> Result<Flags<'a>, CliError> {
    if args.len() <= 1 {
        return Ok(Flags::empty());
    }
    let argv = with alloc = frame.arena().alloc() {
        let mut argv = guarded::Scratch::with_capacity(args.len());
        argv.extend_from_iter(args.each().skip(1));
        argv
    };
    parse_command_words(argv.as_slice(), frame, package)
}

fn parse_command_words<'a>(
    words: &[&'a str],
    frame: &Frame,
    mut package: impl FnMut(&'a str),
) -> Result<Flags<'a>, CliError> {
    // A missing option value must never consume the separator and expose guest flags.
    let guest = matches!(words.first().copied(), Some("run" | "test"));
    let mut parts = words.splitn(2, |word| guest && *word == "--");
    let command = parts.next().ok_or(CliError::Usage("expected a command"))?;
    let erased = blaze_own::Erased::new(frame);
    let parsed = match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        command,
        erased.handle(),
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(parsed)) => parsed,
        Ok(bstd::cli::ParseOutcome::Help { .. } | bstd::cli::ParseOutcome::Version { .. }) => return Ok(Flags::empty()),
        Err(error) => return Err(parse_error_to_cli(error)),
    };
    let mut flags = Flags::empty();
    flags.subcommand = parsed.active_command().name;
    if matches!(parsed.opt("stack-protector"), Some("strong" | "all")) {
        return Err(CliError::Usage("--stack-protector=strong and --stack-protector=all require code-generation support that this command does not yet have"));
    }
    let positionals = parsed.pre_passthrough_positionals();
    if positionals.len() > 1 {
        return Err(CliError::Usage("one checkout directory at most"));
    }
    flags.dir = positionals.first().copied();
    if let Some(path) = parsed.opt("manifest-path") {
        flags.manifest_path = Some(path);
    }
    let program = match parts.next() {
        Some(tail) => tail,
        None => parsed.passthrough(),
    };
    flags.program.extend_from_slice(program);
    let mut package_words = command.iter().copied();
    for name in parsed.opt_all("package", frame).map_err(|_| CliError::Text { what: "cannot allocate package list" })? {
        // Only an attached short option owns the '='. A separate value (also
        // emitted by JSON specs) or `--package==foo` must keep its literal '='.
        // opt_all borrows argv suffixes in encounter order, so scan once.
        let name = if let Some(bare) = name.strip_prefix('=') {
            let source = package_words.find(|word| {
                word.len().checked_sub(name.len()).and_then(|at| word.get(at..))
                    .map_or(false, |suffix| core::ptr::eq(suffix, name))
            }).ok_or(CliError::Usage("cannot locate package selector in command arguments"))?;
            if source.starts_with('-') && !source.starts_with("--") { bare } else { name }
        } else {
            name
        };
        if name.is_empty() {
            return Err(CliError::Usage("--package requires a nonempty package selector"));
        }
        package(name);
        flags.packages.push(name);
        flags.select.package = Some(name);
    }
    if parsed.flag("lib") {
        flags.test_lib = true;
    }
    if parsed.flag("doc") {
        flags.test_doc = true;
    }
    match (parsed.flag("fail-fast"), parsed.flag("no-fail-fast")) {
        (true, true) => {
            return Err(CliError::Usage("`blaze test` takes `--fail-fast` or `--no-fail-fast`, not both"));
        }
        (true, false) => flags.test_fail_fast = Some(blaze_run::plan::FailFast::On),
        (false, true) => flags.test_fail_fast = Some(blaze_run::plan::FailFast::Off),
        (false, false) => {}
    }
    if let Some(raw_policy) = parsed.opt("on-failure") {
        let Some(policy) = crate::code_pool::FailurePolicy::parse(raw_policy) else {
            return Err(CliError::Usage("invalid `--on-failure` policy (valid: `keep-going`, `fail-fast`)"));
        };
        if flags.test_fail_fast.map_or(false, |ff| crate::code_pool::FailurePolicy::from_test_fail_fast(ff) != policy) {
            return Err(CliError::Usage(
                "conflicting `--on-failure` and `--fail-fast`/`--no-fail-fast` flags",
            ));
        }
        flags.failure_policy = Some(policy);
    }
    for name in parsed.opt_all("test", frame).map_err(|_| CliError::Text { what: "cannot allocate test target list" })? {
        if name.is_empty() {
            return Err(CliError::Usage("--test requires a nonempty target name"));
        }
        flags.test_targets.push(name);
    }
    for name in parsed.opt_all("bin", frame).map_err(|_| CliError::Text { what: "cannot allocate bin list" })? {
        if name.is_empty() {
            return Err(CliError::Usage("--bin requires a nonempty binary name"));
        }
        flags.test_bins.push(name);
        flags.select.bin = Some(name);
    }
    flags.output = parsed.opt("output").or_else(|| parsed.opt("out"));
    flags.out_dir = parsed.opt("out-dir");
    if flags.out_dir == Some("") {
        return Err(CliError::Usage("--out-dir requires a directory path"));
    }
    let targets = parsed.opt_all("target", frame).map_err(|_| CliError::Text { what: "cannot allocate target list" })?;
    for raw in targets {
        let target = graph::TargetTriple::resolve(Some(raw))?;
        if !flags.targets.contains(&target) {
            flags.targets.push(target).map_err(|_| CliError::Text { what: "too many distinct --target triples" })?;
            if flags.target.is_none() {
                flags.target = Some(raw);
            }
        }
    }
    if flags.targets.len() > 1 && flags.output.is_some() {
        return Err(CliError::Usage(
            "-o / --out / --output requires a single target; use --out-dir <dir> for multiple targets",
        ));
    }
    if flags.output.is_some() && (flags.out_dir.is_some() || (parsed.opt_present("output") && parsed.opt_present("out"))) {
        return Err(CliError::Usage("choose one of -o / --out / --output or --out-dir <dir>"));
    }
    if let Some(word) = parsed.opt("view") {
        flags.view = Some(View::parse(word).ok_or_else(|| CliError::Usage("--view is person, agent or json"))?);
    }
    if let Some(word) = parsed.opt("color") {
        flags.color = color_choice(word).ok_or_else(|| CliError::Usage("--color is auto, always or never"))?;
    }
    if let Some((start, end)) = parsed.opt_span("fix") {
        // `bstd::cli::parse_in` receives `&argv[1..]` (omitting `argv[0]`), while `flags.fix`
        // indexes into `args` (which includes `argv[0]`).
        flags.fix = Some((start + 1, end + 1));
    }
    if parsed.flag("verify") {
        flags.verify = true;
    }
    if parsed.flag("no-verify") {
        flags.no_verify = true;
    }
    if parsed.flag("no-reflect-patches") || parsed.flag("no-patches") {
        flags.no_reflect_patches = true;
    }
    for spec in parsed.opt_all("grants", frame).map_err(|_| CliError::Text { what: "cannot allocate grants list" })? {
        flags.grants_specs.push(spec);
    }
    for grant in parsed.opt_all("grant", frame).map_err(|_| CliError::Text { what: "cannot allocate grant list" })? {
        flags.raw_grants.push(grant);
        if let Some(pair) = grant.split_once('=') {
            flags.grants.push(pair);
        }
    }
    if parsed.flag("stats") {
        flags.stats = true;
    }
    if parsed.flag("offline") {
        flags.offline = true;
    }
    if parsed.flag("refresh") {
        if flags.offline || !flags.github_run() {
            return Err(CliError::Usage("--refresh requires an online GitHub run"));
        }
        flags.refresh_github = true;
    }
    if parsed.flag("each") {
        flags.each = true;
    }
    if parsed.flag("verbose") {
        flags.verbose = true;
    }
    if parsed.flag("open") {
        flags.open = blaze_run::viewer::OpenExplore::Open;
    }
    if parsed.flag("live") || parsed.flag("hot") {
        flags.live = true;
    }
    if parsed.flag("quiet") {
        flags.quiet = true;
    }
    if parsed.flag("release") {
        flags.release = true;
    }
    if parsed.flag("jit") {
        flags.jit = true;
    }
    if parsed.flag("aot-experimental") {
        flags.aot_experimental = true;
    }
    if parsed.flag("incremental-link") {
        flags.incremental_link = true;
    }
    if parsed.flag("opt-all") {
        flags.opt_all = true;
    }
    flags.patch_slots = parsed.opt("slots");
    flags.patch_overlay_out = parsed.opt("overlay-out");
    if parsed.flag("emit-only") {
        flags.patch_emit_only = true;
    }
    if parsed.flag("no-activate-got") {
        flags.patch_no_activate_got = true;
    }
    if parsed.flag("compile-all") {
        flags.compile_all = true;
    }
    if let Some(bundle_raw) = parsed.opt("bundle") {
        let Some(scope) = crate::build::BundleScope::parse(bundle_raw) else {
            return Err(CliError::Usage("invalid `--bundle` scope (valid: `hot`, `all`)"));
        };
        flags.bundle = Some(scope);
    }
    if parsed.flag("fast-dev") {
        flags.fast_dev = true;
    }
    if let Some(lto_raw) = parsed.opt("lto") {
        let Some(lto) = blaze_api::LtoMode::parse(lto_raw) else {
            return Err(CliError::Usage("invalid `--lto` mode (valid: `thin`, `full`)"));
        };
        flags.lto_mode = Some(lto);
    }
    if let Some(emit_raw) = parsed.opt("emit") {
        let profile = if flags.release { blaze_api::Profile::Release } else { blaze_api::Profile::Dev };
        let emit_mode = blaze_api::EmitMode::parse_cli_shorthand(emit_raw, profile)
            .map_err(CliError::Usage)?;
        if flags.jit || flags.compile_all || flags.bundle.is_some() || flags.aot_experimental {
            return Err(CliError::Usage(
                "pass either `--emit=<mode>` or `--jit`/`--compile-all`/`--bundle=<hot|all>`/`--aot-experimental`, not both",
            ));
        }
        let emit_mode = match emit_mode {
            blaze_api::EmitMode::Standalone { link, lto } => {
                let effective_lto = flags.lto_mode.unwrap_or(lto);
                flags.aot_experimental = true;
                flags.link_mode = Some(link);
                flags.lto_mode = Some(effective_lto);
                blaze_api::EmitMode::Standalone { link, lto: effective_lto }
            }
            blaze_api::EmitMode::Jit => {
                flags.jit = true;
                blaze_api::EmitMode::Jit
            }
            blaze_api::EmitMode::Precompiled => {
                flags.jit = true;
                flags.compile_all = true;
                blaze_api::EmitMode::Precompiled
            }
            blaze_api::EmitMode::Bundle => {
                flags.jit = true;
                flags.bundle = Some(crate::build::BundleScope::All);
                blaze_api::EmitMode::Bundle
            }
        };
        flags.emit = Some(emit_mode);
    }
    if parsed.flag("allow-unsafe") {
        flags.allow_unsafe = true;
    }
    let reflect_requires_source = flags.subcommand == "run" && flags.no_reflect_patches;
    let require_attested = parsed.flag("require-attested");
    if reflect_requires_source && require_attested {
        return Err(CliError::Usage("--no-reflect-patches requires a source build and conflicts with --require-attested"));
    }
    match (parsed.flag("from-source") || reflect_requires_source, require_attested) {
        (true, true) => {
            return Err(CliError::Usage("`blaze run` takes `--from-source` or `--require-attested`, not both"));
        }
        (true, false) => flags.prebuilt_policy = blaze_fetch::attested::PrebuiltPolicy::FromSource,
        (false, true) => flags.prebuilt_policy = blaze_fetch::attested::PrebuiltPolicy::RequireAttestedPrebuilt,
        (false, false) => {}
    }
    if let Some(path) = parsed.opt("pgo-profile") {
        flags.pgo_profile = Some(path);
    }
    if let Some(dir) = parsed.opt("emit-stream-bundle") {
        flags.emit_stream_bundle = Some(dir);
    }
    if let Some(url) = parsed.opt("remote-cache") {
        flags.remote_cache = Some(url);
    }
    for peer in parsed.opt_all("peer", frame).map_err(|_| CliError::Text { what: "cannot allocate --peer list" })? {
        flags.swarm_peers.push(peer);
    }
    for paths in parsed.opt_all("allow-read", frame).map_err(|_| CliError::Text { what: "cannot allocate --allow-read list" })? {
        flags.cap_allow_read.push(paths);
    }
    for paths in parsed.opt_all("allow-write", frame).map_err(|_| CliError::Text { what: "cannot allocate --allow-write list" })? {
        flags.cap_allow_write.push(paths);
    }
    for hosts in parsed.opt_all("allow-net", frame).map_err(|_| CliError::Text { what: "cannot allocate --allow-net list" })? {
        flags.cap_allow_net.push(hosts);
    }
    for vars in parsed.opt_all("allow-env", frame).map_err(|_| CliError::Text { what: "cannot allocate --allow-env list" })? {
        flags.cap_allow_env.push(vars);
    }
    for exes in parsed.opt_all("allow-run", frame).map_err(|_| CliError::Text { what: "cannot allocate --allow-run list" })? {
        flags.cap_allow_run.push(exes);
    }
    if parsed.flag("allow-all") {
        flags.cap_allow_all = true;
    }
    if parsed.flag("names-oracle") {
        flags.names_oracle = engine_names::NamesOracle::On;
    }
    if let Some(word) = parsed.opt("driver") {
        flags.driver = Some(engine_ready_edit::Driver::parse(word).ok_or_else(|| CliError::Usage("--driver is ready or phases (unset, the driver is chosen from the edit)"))?);
    }
    if let Some(word) = parsed.opt("block-scopes") {
        flags.block_scopes = blaze_scope::surface::BlockScopes::parse(word).ok_or_else(|| CliError::Usage("--block-scopes is bodies or modules"))?;
    }
    if let Some(word) = parsed.opt("power") {
        flags.power = parse_power(word)?;
    }
    if let Some(word) = parsed.opt("workers") {
        let n = word.parse::<core::num::NonZeroU32>().map_err(|_| CliError::Usage("--workers takes a count of at least 1"))?;
        flags.workers = Some(n);
    }
    if let Some(word) = parsed.opt("status-every") {
        let seconds = word.parse::<core::num::NonZeroU32>().map_err(|_| CliError::Usage("--status-every takes a count of seconds of at least 1"))?;
        flags.status_every = Some(seconds);
    }
    if let Some(origin) = parsed.opt("origin") {
        flags.origin = Some(origin);
    }
    flags.validate_offline_origin()?;
    if let Some(key) = parsed.opt("origin-key") {
        flags.origin_key = Some(key);
    }
    // D189 step 4: the block-scopes differential reports inside the names oracle, so without
    // the oracle it would have no place to report and is refused (rule 3).
    if flags.block_scopes == blaze_scope::surface::BlockScopes::Bodies {
        if flags.names_oracle != engine_names::NamesOracle::On {
            return Err(CliError::Usage("--block-scopes=bodies needs --names-oracle (D189 step 4: its differential reports in the oracle)"));
        }
        flags.names_oracle = engine_names::NamesOracle::Blocks;
    }
    Ok(flags)
}

pub(crate) fn parse_power(word: &str) -> Result<blaze_core::cores::PowerMode, CliError> {
    match blaze_core::cores::PowerMode::parse(word) {
        Some(mode) => Ok(mode),
        None => Err(CliError::Usage("--power takes auto, eco, or max")),
    }
}

pub(crate) struct SwarmWorkerLease {
    pub(crate) workers: core::num::NonZeroU32,
    _slots: Option<blaze_core::cpu_slots::MachineCpuSlots>,
}

pub(crate) fn acquire_swarm_workers(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    flags: &Flags<'_>,
    host: &bstd::host::Host,
    env: Option<&bstd::env::Env>,
    home: Option<crate::store::HomeRoot<'_>>,
) -> Result<SwarmWorkerLease, CliError> {
    use blaze_core::cores;
    use core::num::NonZeroU32;

    if cx.is_simulated() {
        let total = u32::try_from(host.cores().get()).unwrap_or(u32::MAX);
        let workers = flags.workers.unwrap_or(NonZeroU32::new(total).unwrap_or(NonZeroU32::MIN));
        return Ok(SwarmWorkerLease { workers, _slots: None });
    }

    let is_ci = env_var(env, "CI")?.map_or(false, |v| !v.is_empty());
    let has_display = cfg!(target_os = "linux")
        && (env_var(env, "DISPLAY")?.map_or(false, |v| !v.is_empty())
            || env_var(env, "WAYLAND_DISPLAY")?.map_or(false, |v| !v.is_empty()));
    let setting = cores::parse(env_var(env, cores::VAR)?.map(std::ffi::OsStr::new))
        .map_err(|_| CliError::Usage("BLAZE_CORES takes all or a positive integer"))?;
    let host_env = cores::detect_host_environment(host.cores(), is_ci, has_display);
    let plan = blaze_core::cores::Cores::resolve_power(flags.power, host_env, setting);
    let _ = blaze_core::cores::apply_power_plan(&plan);
    let budget = NonZeroU32::new(u32::try_from(plan.budget.get()).unwrap_or(u32::MAX))
        .unwrap_or(NonZeroU32::MIN);
    let requested = flags.workers.unwrap_or(budget).min(budget);
    if !cfg!(any(target_os = "macos", target_os = "linux", windows)) {
        return Ok(SwarmWorkerLease { workers: requested, _slots: None });
    }
    let Some(home) = home else { return Err(CliError::Store(crate::store::StoreFailure::NoHome)) };
    // Use the store's private directory opening before creating any lock files within it.
    let _private_home = crate::store::Home::of(cx, fs, Some(home))?;
    let path = home.format_subpath("", cx.frame());
    let slots = blaze_core::cpu_slots::MachineCpuSlots::acquire_up_to(
        std::path::Path::new(path.as_str()),
        blaze_core::cpu_slots::SlotLimits {
            max_slots: u32::try_from(host_env.total_cores.get()).unwrap_or(u32::MAX),
            max_poll_rounds: 100,
        },
        requested,
    )
    .map_err(CliError::CpuSlots)?;
    Ok(SwarmWorkerLease { workers: slots.count(), _slots: Some(slots) })
}

fn color_choice(word: &str) -> Option<Choice> {
    match word {
        "auto" => Some(Choice::Auto),
        "always" => Some(Choice::Always),
        "never" => Some(Choice::Never),
        _invalid => None,
    }
}

/// The process's entry: the OS root taken here, once, and handed to bstd's entry, which makes
/// the native world over it and runs [`run`] (port27/bstd-capabilities.md P3, `rt::run_with`).
///
/// COUNTED DEBT (decision D104; port27/d104-b1-entries.md, piece 2): `run` still holds a whole
/// world (`Io`) inside. It is no longer asked for as a grant (D104 bars a `main` from naming
/// `Io`), but the end state is `#[bstd::main] fn main(cx: &Cx, args: Args, env: Env, out: Out,
/// err: Out, fs: Fs, net: Net, clock: Clock, host: Host, ..)` with every function below taking
/// only the capabilities it uses. Not through `#[bstd::main]` today, so the command has no
/// manifest static (nobody asks `blaze` for one), no `bstd_hosted_start` (blaze is never
/// hosted) and reads no run spec on file descriptor 3 (no parent in the tree sets
/// `BSTD_RUN_SPEC` for it).
/// Every byte of the command's global heap counted by blaze-mem (rule 50, one memory measure):
/// what `Global` holds is the `memory held` row's "global heap outside tags", and on macOS the
/// malloc zones' committed bytes are "global allocator committed" (blaze-mem counted.rs).
#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

pub(crate) use blaze_tool_rt::BLAZE_VERSION;

/// Formats `blaze-<version>` into a NUL-terminated fixed buffer fitting within `max_bytes`
/// (31 bytes for macOS XNU `pbi_name`, 15 bytes for Linux `TASK_COMM_LEN - 1`).
///
/// When `blaze-<version>` exceeds `max_bytes` (e.g. calver `0.20261128.0` on Linux's 15-byte
/// `comm` limit), compacts a leading `0.20` prefix so `0.20261128.0` becomes `blaze-261128.0`
/// (14 bytes, preserving year, month, day, and patch instead of truncating the day/patch).
const fn build_process_name(version: &str, max_bytes: usize) -> [u8; 64] {
    let mut out = [0u8; 64];
    let limit = if max_bytes < 63 { max_bytes } else { 63 };
    let prefix = b"blaze-";
    let bytes = version.as_bytes();
    let mut start = 0usize;
    let mut end = bytes.len();
    while start < end && matches!(bytes[start], b' ' | b'\t' | b'\r' | b'\n') {
        start += 1;
    }
    while end > start && matches!(bytes[end - 1], b' ' | b'\t' | b'\r' | b'\n') {
        end -= 1;
    }
    // Strip leading `v` if present (`v0.2` -> `0.2`, `v0.20261128.0` -> `0.20261128.0`).
    if end - start >= 2 && bytes[start] == b'v' && bytes[start + 1].is_ascii_digit() {
        start += 1;
    }
    if prefix.len() + (end - start) > limit
        && end - start >= 5
        && bytes[start] == b'0'
        && bytes[start + 1] == b'.'
        && bytes[start + 2] == b'2'
        && bytes[start + 3] == b'0'
        && bytes[start + 4].is_ascii_digit()
    {
        start += 4;
    }
    {
        let mut written = 0usize;
        let mut i = 0usize;
        while i < prefix.len() && written < limit {
            out[written] = prefix[i];
            written += 1;
            i += 1;
        }
        let mut j = start;
        while j < end && written < limit {
            let b = bytes[j];
            j += 1;
            if b != 0 {
                out[written] = b;
                written += 1;
            }
        }
    }
    out
}

#[cfg(target_os = "linux")]
const PROCESS_NAME_MAX: usize = 15;
#[cfg(not(target_os = "linux"))]
const PROCESS_NAME_MAX: usize = 31;

const PROCESS_NAME_BYTES: [u8; 64] = build_process_name(BLAZE_VERSION, PROCESS_NAME_MAX);

fn set_versioned_process_name() {
    if let Ok(name) = core::ffi::CStr::from_bytes_until_nul(&PROCESS_NAME_BYTES) {
        blaze_sys::set_process_name(name);
    }
}

#[cfg(any(not(target_os = "macos"), test))]
fn main() -> bstd::entry::Exit {
    let os = bstd::entry::Os::process();
    cli_main(|| bstd::entry::run_with_heap_at(os, telemetry_level, |cx, io, heap| run(os, cx, io, heap)))
}

/// Take Darwin's entry arguments before libSystem substitutes the host's command line.
///
/// # Safety
/// `argc` must be nonnegative. For this call, `argv` must point to a readable array of
/// `argc` pointers to immutable NUL-terminated strings that remain valid until program exit.
#[cfg(all(target_os = "macos", not(test)))]
#[expect(unsafe_code, reason = "the sole C entry receives the loader's program-lifetime argument vector")]
// SAFETY: the matching no_main configuration disables Rust's entry shim, leaving this
// C ABI function as the binary's sole definition of the main symbol.
#[unsafe(no_mangle)]
unsafe extern "C" fn main(argc: i32, argv: *const *const core::ffi::c_char) -> i32 {
    let os = bstd::entry::Os::process();
    let result = std::panic::catch_unwind(|| {
        cli_main(|| {
            // SAFETY: we forward the caller's count and vector unchanged within this call.
            // The entry contract keeps the immutable C strings alive until exit.
            unsafe { bstd::entry::run_with_argv(os, argc, argv, telemetry_level, |cx, io, heap| run(os, cx, io, heap)) }
        })
    });
    match result {
        Ok(bstd::entry::Exit(Status(code))) => i32::from(code),
        Err(_) => 101,
    }
}

fn cli_main(start: impl FnOnce() -> bstd::entry::Exit) -> bstd::entry::Exit {
    blaze_proc_macro::host::maybe_run_worker_and_exit();
    #[cfg(unix)]
    if let Err(err) = blaze_launch_rt::overlay::maybe_apply_env_overlay() {
        let _ = std::io::Write::write_fmt(
            &mut std::io::stderr(),
            format_args!("error: BLAZE_OVERLAY startup patch refused: {err}\n"),
        );
        return bstd::entry::Exit(bstd::entry::Status(1));
    }
    set_versioned_process_name();
    #[cfg(windows)]
    {
        let _ = blaze_sys::windows::console::enable_virtual_terminal(
            blaze_sys::windows::console::StdStream::Output,
        );
        let _ = blaze_sys::windows::console::enable_virtual_terminal(
            blaze_sys::windows::console::StdStream::Error,
        );
    }
    // The process's heap is a grant bstd's entry hands `main` (D102, D120), never reached for
    // here or below: every allocator under the command is its handle, a frame, or an arena.
    start()
}

#[cfg(test)]
mod process_name_tests {
    use super::build_process_name;

    fn as_str(buf: &[u8; 64]) -> &str {
        core::ffi::CStr::from_bytes_until_nul(buf).expect("nul-terminated").to_str().expect("utf8")
    }

    #[test]
    fn process_name_includes_full_version_on_macos_and_compacts_calver_on_linux() {
        assert_eq!(as_str(&build_process_name("0.2", 31)), "blaze-0.2");
        assert_eq!(as_str(&build_process_name("v0.2", 15)), "blaze-0.2");
        assert_eq!(as_str(&build_process_name("0.2\n", 15)), "blaze-0.2");
        assert_eq!(as_str(&build_process_name("0.2-dev\n", 31)), "blaze-0.2-dev");
        assert_eq!(as_str(&build_process_name("0.20261128.0", 31)), "blaze-0.20261128.0");
        assert_eq!(as_str(&build_process_name("v0.20261128.0", 31)), "blaze-0.20261128.0");
        assert_eq!(as_str(&build_process_name("0.20261128.0", 15)), "blaze-261128.0");
        assert_eq!(as_str(&build_process_name("0.2.0", 15)), "blaze-0.2.0");
    }

    #[test]
    fn interrupted_by_maps_all_command_cancel_errors_to_posix_exit_codes() {
        use bstd::procs::By;
        let heap = blaze_own::testing::heap().alloc();

        fn exit_code(err: crate::CliError) -> Option<u8> {
            let code = crate::interrupted_by(&err).map(|b| 128 + b.number());
            bstd::error::ignored(err, crate::Ignore::Interrupted);
            code
        }

        assert_eq!(exit_code(crate::CliError::Interrupted(By::Interrupt)), Some(130));
        assert_eq!(exit_code(crate::CliError::Interrupted(By::Terminate)), Some(143));
        assert_eq!(
            exit_code(crate::CliError::EngineCheck(
                crate::engine_check::EngineCheckError::Stopped {
                    by: By::Interrupt,
                    stage: None,
                    at_ms: 12,
                },
            )),
            Some(130)
        );
        assert_eq!(
            exit_code(crate::CliError::Test(blaze_own::Box::new_in(
                crate::test_drive::DriveError::Interrupted { by: By::Interrupt, stopped: 2 },
                heap,
            ))),
            Some(130)
        );
        assert_eq!(
            exit_code(crate::CliError::Export(blaze_own::Box::new_in(
                crate::build::ExportCliError::Interrupted(By::Interrupt),
                heap,
            ))),
            Some(130)
        );
        assert_eq!(exit_code(crate::CliError::Usage("bad flag")), None);
    }
}

/// The run's telemetry level, chosen before the runtime starts (D178): `--stats` among the
/// command's flags (the words after the command and before `--`, as `run` parses them) keeps
/// spans and distributions and prints the report on standard error at exit; otherwise only
/// the totals, printed nowhere.
fn telemetry_level(args: &bstd::args::Args) -> bstd::telemetry::Level {
    match args.each().skip(2).take_while(|arg| *arg != "--").any(|arg| arg == "--stats") {
        true => bstd::telemetry::Level::Spans,
        false => bstd::telemetry::Level::Totals,
    }
}

/// Shared reasons for consuming a CLI error through [`bstd::error::ignored`].
#[derive(Clone, Copy)]
enum Ignore {
    /// The next layer receives the full diagnostic in its own error format.
    ReturnedAsText,
    /// A malformed command must pass to the local parser for its diagnostic.
    ParseLocally,
    #[cfg(test)]
    AssertedFailure,
    /// A command's error, written on stderr as its answer.
    SaidOnStderr,
    /// A command's error, written as a structured JSON-RPC error response as its answer.
    SaidInRpc,
    /// A failed stderr write, met while saying an error that is returned instead.
    ErrorReturned,
    /// The command stopped cleanly due to `SIGINT`/`SIGTERM` and exits with `128 + signum`.
    Interrupted,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::ReturnedAsText => "returned-as-text: the returned error includes the original diagnostic",
            Ignore::ParseLocally => "parse-locally: routing refused the command and the local parser reports its error",
            #[cfg(test)]
            Ignore::AssertedFailure => "asserted-failure: the test verified the expected refusal",
            Ignore::SaidOnStderr => "said-on-stderr: the error is written whole on stderr (`error: ` and its words) and the command exits `program::NOT_RUN`, its answer",
            Ignore::SaidInRpc => "said-in-rpc: the error is written whole as a structured JSON-RPC error response and the command exits with its answer",
            Ignore::ErrorReturned => "error-returned: stderr refused the line naming the command's error; that error is returned to the exit path, which names it, and the refused write has nowhere else to be said",
            Ignore::Interrupted => "interrupted: the command stopped cleanly on SIGINT/SIGTERM, tore down terminal state, and exits with 128 + signal number",
        }
    }
}

fn external_candidate(name: &str) -> bool {
    use blaze_cli_spec::blaze_app::{BLAZE_APP, find_subcommand};
    blaze_tool_rt::sibling::valid_subcommand(name)
        && !matches!(name, "help" | "daemon" | "status")
        && find_subcommand(name).is_none()
        && !BLAZE_APP.renamed.iter().any(|renamed| renamed.old == name)
}

// Transport options never reach the command parser or consume guest arguments.
fn transport_args(args: Args, alloc: blaze_own::SharedAlloc<'static>) -> (Args, bool) {
    // An external tool owns all words after its name, including `--no-daemon`.
    if args.get(1).map_or(false, external_candidate) {
        return (args, true);
    }
    if args.get(1) == Some("status") {
        let words = with alloc = alloc.local() {
            let mut words = guarded::Scratch::new();
            words.push("blaze");
            words.push("daemon");
            words.extend_from_iter(args.each().skip(1));
            words
        };
        return (Args::from_list(bstd::args::ArgList::from_slices_in(words.as_slice(), alloc)), true);
    }
    if !args.each().skip(1).take_while(|word| *word != "--").any(|word| word == "--no-daemon") {
        return (args, false);
    }
    let words = with alloc = alloc.local() {
        let mut words = guarded::Scratch::with_capacity(args.len());
        let mut guest = false;
        for (index, word) in args.each().enumerate() {
            if index != 0 && !guest && word == "--no-daemon" {
                continue;
            }
            guest |= index != 0 && word == "--";
            words.push(word);
        }
        words
    };
    (Args::from_list(bstd::args::ArgList::from_slices_in(words.as_slice(), alloc)), true)
}

/// The status: 0 for a check that passed; `blaze run`'s, the status its program's `main` ended with.
fn run(_os: &'static bstd::entry::Os, cx: &Cx, io: Io, heap: bstd::mem::Heap) -> Result<Status, Error> {
    // ONE unified DRY `CommandInterrupt` installed at command entry across ALL `blaze` commands
    // (Rule 30). Restores all signal dispositions and closes its self-pipe on drop.
    let _command_interrupt = bstd::procs::CommandInterrupt::install().map_err(CliError::Signals)?;
    let (args, _local) = transport_args(io.need_args()?, heap.shared());
    // Only the invoking process may replace itself. Never exec from a daemon request.
    if !cx.is_simulated() && args.get(1).map_or(false, external_candidate) {
        let env = io.env();
        let err = io.need_err()?;
        if let Some(status) = tool_dispatch::dispatch_external(cx, &args, env.as_ref(), &err, heap.root())? {
            return Ok(status);
        }
    }
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    if !cx.is_simulated() && (!_local || args.get(1) == Some("daemon")) {
        if let Some(status) = daemon::dispatch(_os, &io, &args, heap, BLAZE_VERSION, run_command)? {
            return Ok(status);
        }
    }
    let out = io.need_out()?;
    let err = io.need_err()?;
    run_command(cx, io, args, heap, (&out, &err))
}

fn run_command(cx: &Cx, io: Io, args: Args, heap: bstd::mem::Heap, (out, err): (&Out, &Out)) -> Result<Status, Error> {
    let heap = heap.root();
    let clock = io.need_clock()?;
    let mut phases = Phases::new(clock.clone());
    let fs = io.need_fs()?;
    let env = io.env();
    let net = io.net();
    let host = io.need_host()?;
    let mut rng = io.need_rng()?;
    // Every capability this command can use has been extracted at the entry edge; drop `Io`
    // immediately so nothing below `run` ever holds the whole world (D104).
    drop(io);
    phases.mark("output handles");
    // `run`, `test`, and `jit-exec` start a program: every error of theirs is returned before it starts
    // (the in-process run returns the program's status as `Ok`), so it is blaze's own.
    let starts_a_program = matches!(args.get(1), Some("run" | "test" | "jit-exec"));
    // A failure of `check` or `explain` is printed in one place, bstd's exit path (`error: `
    // and its message), with status 1.
    // (A `Ran` holding `RunError::Trapped` was matched here: no constructor ever made one, as
    // `Ran` is made only from `Program`, whose every constructor is a manifest refusal; a trap
    // in the program's own process is the run loop's words, run_loop.rs `LoopError`.)
    match command(cx, &args, &fs, env.as_ref(), net.as_ref(), &host, clock, &mut rng, out, err, &mut phases, heap) {
        Err(error) if interrupted_by(&error).is_some() => {
            let by = interrupted_by(&error).unwrap_or(bstd::procs::By::Interrupt);
            if err.is_terminal() {
                let _ = err.write_all(cx, blaze_screen::LEAVE_ALT_EMERGENCY).and_then(|()| err.flush(cx));
            }
            bstd::error::ignored(error, Ignore::Interrupted);
            Ok(Status(128 + by.number()))
        }
        Err(error) if matches!(error, CliError::UsageText(_) | CliError::NoSuchCommand { .. }) => {
            let exit = if starts_a_program { Status(program::NOT_RUN) } else { Status::FAILED };
            match try_write_cli_parse_error(cx, &args, env.as_ref(), err) {
                Ok(true) => {
                    bstd::error::ignored(error, Ignore::SaidOnStderr);
                    Ok(exit)
                }
                Ok(false) if starts_a_program => match write_program_error(cx, &args, env.as_ref(), err, &error) {
                    Ok(()) => {
                        bstd::error::ignored(error, Ignore::SaidOnStderr);
                        Ok(exit)
                    }
                    Err(unsaid) => {
                        bstd::error::ignored(unsaid, Ignore::ErrorReturned);
                        Err(Error::from(error))
                    }
                },
                Ok(false) => Err(Error::from(error)),
                Err(unsaid) => {
                    bstd::error::ignored(unsaid, Ignore::ErrorReturned);
                    Err(Error::from(error))
                }
            }
        }
        // D86 and the ladder's L6: any failure of `run` or `test` before the program starts
        // (manifest, check, build, start, or a stub that stopped it) exits `program::NOT_RUN`,
        // never 1, which a program's `main` returning `Err` also exits with (std's
        // `process.rs`, `Termination for Result`).
        Err(error) if starts_a_program || matches!(error, CliError::Ran { .. }) => {
            let said = write_program_error(cx, &args, env.as_ref(), err, &error);
            match said {
                // Said on stderr: the status is this error's answer.
                Ok(()) => {
                    bstd::error::ignored(error, Ignore::SaidOnStderr);
                    Ok(Status(program::NOT_RUN))
                }
                // Stderr refused the line: the command's own error is returned whole, to the
                // exit path, which names it (status 1) rather than the write that failed.
                Err(unsaid) => {
                    bstd::error::ignored(unsaid, Ignore::ErrorReturned);
                    Err(Error::from(error))
                }
            }
        }
        other => other.map_err(Error::from),
    }
}

/// Render pre-launch failures once, after the live line has been erased. Recover display
/// options from the CLI parser so flags after the guest separator have no effect here.
fn write_program_error(
    cx: &Cx,
    args: &Args,
    env: Option<&bstd::env::Env>,
    err: &Out,
    error: &CliError,
) -> Result<(), CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let argv = with alloc = frame.arena().alloc() {
        let mut argv = guarded::Scratch::with_capacity(args.len());
        argv.extend_from_iter(args.each().skip(1).take_while(|word| *word != "--"));
        argv
    };
    let mut view = None;
    let mut color = Choice::Auto;
    if let Ok(bstd::cli::ParseOutcome::Matched(parsed)) =
        bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, argv.as_slice(), erased.handle())
    {
        view = parsed.opt("view").and_then(View::parse);
        color = parsed.opt("color").and_then(color_choice).unwrap_or(Choice::Auto);
    }
    let words = bstd::mem::format_in!(frame, "{error}");
    write_run_diagnostic(cx, err, env, view, color, words.as_str())
}

fn diagnostic_caps(
    env: Option<&bstd::env::Env>,
    err: &Out,
    color: Choice,
) -> Result<blaze_report::frame::Caps, CliError> {
    if !err.is_terminal()
        || env_var(env, "BLAZE_UI")? == Some("plain")
        || env_var(env, "TF_BUILD")?.map_or(false, |value| !matches!(value, "" | "false" | "0"))
    {
        return Ok(blaze_report::frame::Caps::LINES);
    }
    print::report_caps(env, err, color)
}

fn write_run_diagnostic(
    cx: &Cx,
    err: &Out,
    env: Option<&bstd::env::Env>,
    view: Option<View>,
    color: Choice,
    words: &str,
) -> Result<(), CliError> {
    use blaze_report::frame::{self, plain};

    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let mut drawn = guarded::guard(blaze_own::cap::String::new(), alloc);
    match plain::view(view, err.is_terminal()) {
        View::Json => with alloc = alloc { plain::json_refused(&mut drawn.0, words) },
        mode @ (View::Agent | View::Person) => {
            let caps = if mode == View::Person {
                diagnostic_caps(env, err, color)?
            } else {
                frame::Caps::LINES
            };
            let mut lines = words.lines();
            let headline = lines.next().unwrap_or("");
            with alloc = alloc {
                let mut details = guarded::Scratch::new();
                details.extend_from_iter(lines);
                frame::message(&mut drawn.0, blaze_report::Severity::Error, headline, details.as_slice(), caps);
            }
        }
    }
    err.write_all(cx, drawn.as_bytes())?;
    Ok(())
}

/// Re-parse `args` against `BLAZE_APP` to render a TTY-aware `bstd::cli` diagnostic (emerald/teal
/// `╭─ fix ──╮` callout box on TTYs, clean box-free plain fallback off a TTY or under `NO_COLOR`)
/// directly to `err`.
fn try_write_cli_parse_error(
    cx: &Cx,
    args: &Args,
    env: Option<&bstd::env::Env>,
    err: &Out,
) -> Result<bool, bstd::out::OutError> {
    let frame = cx.frame();
    let argv = with alloc = frame.arena().alloc() {
        let mut argv = guarded::Scratch::with_capacity(args.len());
        let guest = matches!(args.get(1), Some("run" | "test"));
        argv.extend_from_iter(args.each().skip(1).take_while(|word| !guest || *word != "--"));
        argv
    };
    let tail = argv.as_slice();
    let erased = blaze_own::Erased::new(frame);
    let Err(cli_err) = bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, tail, erased.handle()) else {
        return Ok(false);
    };
    bstd::cli::write_error(cx, err, env, &blaze_cli_spec::blaze_app::BLAZE_APP, tail, &cli_err)?;
    Ok(true)
}

/// Where blaze's own words go (findings, notes, the closing line): standard output for `check`
/// and `test`, standard error for `run`, whose standard output is its program's alone
/// (`blaze run | consumer` sees only what the program wrote).
fn words<'o>(command: Command, out: &'o Out, err: &'o Out) -> &'o Out {
    match command {
        Command::Run => err,
        Command::Check | Command::Test => out,
    }
}

/// Prints the single-line `blaze <MAJOR.MINOR> (<date>, <rev>, <toolchain>)` banner to `out`.
pub(crate) fn print_blaze_version(cx: &Cx, out: &Out) -> Result<(), CliError> {
    print_blaze_version_inner(cx, out, None)
}

/// Prints the single-line `blaze <MAJOR.MINOR> (..., on-failure=<keep-going|fail-fast>)` banner
/// for `blaze build` and `blaze test` so the active failure-abort policy is always explicit.
pub(crate) fn print_blaze_version_with_policy(
    cx: &Cx,
    out: &Out,
    policy: crate::code_pool::FailurePolicy,
) -> Result<(), CliError> {
    print_blaze_version_inner(cx, out, Some(policy))
}

fn print_blaze_version_inner(
    cx: &Cx,
    out: &Out,
    policy: Option<crate::code_pool::FailurePolicy>,
) -> Result<(), CliError> {
    let ver = BLAZE_VERSION.trim();
    let tc = include_str!("../../../pins/toolchain").trim();
    let [b0, b1, b2, b3] = crate::producers::compiler_source_tag();
    let date = option_env!("BLAZE_BUILD_DATE").filter(|s| !s.is_empty());
    let sha = option_env!("BLAZE_GIT_SHA").filter(|s| !s.is_empty());
    match (date, sha, policy) {
        (Some(d), Some(s), Some(p)) => {
            out.line(cx, format_args!("blaze {ver} ({d}, {s}, src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc}, on-failure={})", p.as_str()))?;
        }
        (Some(d), None, Some(p)) => {
            out.line(cx, format_args!("blaze {ver} ({d}, src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc}, on-failure={})", p.as_str()))?;
        }
        (None, Some(s), Some(p)) => {
            out.line(cx, format_args!("blaze {ver} ({s}, src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc}, on-failure={})", p.as_str()))?;
        }
        (None, None, Some(p)) => {
            out.line(cx, format_args!("blaze {ver} (src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc}, on-failure={})", p.as_str()))?;
        }
        (Some(d), Some(s), None) => {
            out.line(cx, format_args!("blaze {ver} ({d}, {s}, src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc})"))?;
        }
        (Some(d), None, None) => {
            out.line(cx, format_args!("blaze {ver} ({d}, src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc})"))?;
        }
        (None, Some(s), None) => {
            out.line(cx, format_args!("blaze {ver} ({s}, src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc})"))?;
        }
        (None, None, None) => {
            out.line(cx, format_args!("blaze {ver} (src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}, {tc})"))?;
        }
    }
    Ok(())
}

fn print_help(cx: &Cx, sub: Option<&str>, out: &Out) -> Result<Status, CliError> {
    let buf = blaze_tool_rt::entry::render_help(cx, sub, out.is_terminal())
        .map_err(|what| CliError::Text { what })?;
    out.line(cx, format_args!("{}", buf.as_str().trim_end_matches('\n')))?;
    Ok(Status::OK)
}

#[expect(clippy::too_many_arguments, reason = "top-level command dispatcher: each argument one specific capability extracted at main")]
fn command(
    cx: &Cx,
    args: &Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let Some(sub) = args.get(1) else {
        return print_help(cx, None, out);
    };
    match sub {
        "--help" | "-h" => return print_help(cx, None, out),
        "help" => return print_help(cx, args.get(2), out),
        "--version" | "-V" | "version" => {
            print_blaze_version(cx, out)?;
            return Ok(Status::OK);
        }
        _command => {}
    }
    if let Some(renamed) = blaze_cli_spec::blaze_app::BLAZE_APP.renamed.iter().find(|r| r.old == sub) {
        return Err(CliError::NoSuchCommand { command: renamed.old, instead: renamed.message });
    }
    let Some(spec) = blaze_cli_spec::blaze_app::find_subcommand(sub) else {
        let frame = cx.frame();
        let argv = with alloc = frame.arena().alloc() {
            let mut argv = guarded::Scratch::with_capacity(args.len());
            argv.extend_from_iter(args.each());
            argv
        };
        let erased = blaze_own::Erased::new(frame);
        let cli_err = match bstd::cli::parse_in(
            &blaze_cli_spec::blaze_app::BLAZE_APP,
            argv.as_slice().get(1..).unwrap_or(&[]),
            erased.handle(),
        ) {
            Err(err) => err,
            Ok(_) => bstd::cli::CliError::UnknownSubcommand {
                name: sub,
                suggestion: bstd::cli::suggest_subcommand(&blaze_cli_spec::blaze_app::BLAZE_APP, sub),
            },
        };
        return Err(parse_error_to_cli(cli_err));
    };
    // Thin CLI wrapper for strict JSON specs: `blaze build '{...}'`, `blaze test '{...}'`,
    // `blaze run '{...}'`, `blaze check '{...}'` decode strictly via `blaze-api` (refusing
    // unknown fields with a crisp `FixBox` hint) and lower into the exact same command core.
    let expanded_json_args = if matches!(spec.name, "check" | "build" | "run" | "test") {
        match expand_json_spec_args(cx, spec.name, args, err, env, heap)? {
            JsonSpecExpansion::Passthrough => None,
            JsonSpecExpansion::Expanded(synth) => Some(synth),
            JsonSpecExpansion::ReportedError => {
                return Ok(if matches!(spec.name, "run" | "test") { Status(program::NOT_RUN) } else { Status::FAILED });
            }
        }
    } else {
        None
    };
    if expanded_json_args.is_none()
        && !matches!(spec.name, "warm-toolchain" | "__complete" | "self" | "sysroot" | "profile")
        && args.each().skip(2).take_while(|a| *a != "--").any(|a| matches!(a, "-h" | "--help"))
    {
        return print_help(cx, Some(spec.name), out);
    }
    let effective_args = expanded_json_args.as_ref().unwrap_or(args);
    // Use the same parsed selection for workspace pruning and dispatch. In particular,
    // `test --all` controls cache reuse and must not discard an explicit `-p`.
    let program_flags = if matches!(spec.name, "run" | "test") {
        Some(flags_in(effective_args, cx.frame())?)
    } else {
        None
    };
    if !program_flags.as_ref().map_or(false, Flags::github_run) {
        #[cfg(windows)]
        if show_windows_banner(spec.name) {
            let _ = err.line(cx, WINDOWS_EXPERIMENTAL_BANNER);
        }
        env_cmd::maybe_warn_outdated_blaze(cx, effective_args, fs, env, &clock, err);
    }
    if let Some(tool) = tool_dispatch::SiblingTool::from_subcommand(spec.name) {
        return tool_dispatch::dispatch_sibling_tool(cx, tool, args, env, err, heap);
    }
    let manifest_path = if let Some(flags) = &program_flags {
        flags.manifest_path
    } else if matches!(spec.name, "check" | "build" | "why" | "patch") {
        extract_manifest_path(effective_args)?
    } else {
        None
    };
    if let Some(raw) = manifest_path {
        let _ = units::manifest_start_dir(raw, cx.frame())?;
    }
    let _manifest_guard = units::ActiveManifestGuard::enter(manifest_path, heap.shared());
    let selected_packages = if matches!(spec.name, "check" | "build" | "patch") {
        extract_packages(effective_args, cx.frame())
    } else {
        with alloc = cx.frame().arena().alloc() { guarded::Scratch::new() }
    };
    let packages = match &program_flags {
        Some(flags) => flags.packages.as_slice(),
        None => selected_packages.as_slice(),
    };
    let _packages_guard = units::ActivePackagesGuard::enter(packages, heap.shared());
    drop(program_flags);
    let _live_slot = live_slot::LiveSlotGuard::from_command_args(cx, fs, env, spec.name, effective_args);
    match spec.name {
        // `check` IS the execution engine (check_command.rs over engine_check.rs): one checker
        // (rule 30). `engine-check` is its alias in `BLAZE_APP`.
        "check" => check_command::run(cx, effective_args, fs, env, net, host, &clock, rng, out, err, phases, heap),
        "ci" => ci_command::run(cx, args, fs, env, net, host, &clock, rng, out, err, phases, heap),
        "doctor" => doctor_command::run(cx, args, fs, env, &clock, out),
        "why" => engine_check::why(cx, args, fs, env, net, host, &clock, rng, out, err, phases, heap),
        // Hidden: the edit path's forward wake over the stored answer, dry (D187; engine_dry.rs).
        "engine-dry" => engine_dry::run(cx, args, fs, env, host, rng, out, err, phases, heap, engine_dry::Mode::Dry),
        // Hidden: the stored answer's root and page keys, to compare two drivers' answers.
        "engine-keys" => engine_dry::run(cx, args, fs, env, host, rng, out, err, phases, heap, engine_dry::Mode::Keys),
        // `run` and `test` start from the engine's answer (engine_start.rs, D147): the engine's
        // check, then the program or the tests over what it stored.
        "run" => own_process::with_fleet_origin(cx, effective_args, fs, env, net, heap, || {
            engine_start::command(cx, effective_args, fs, env, net, host, &clock, rng, out, err, phases, heap, Command::Run)
        }),
        "test" => engine_start::command(cx, effective_args, fs, env, net, host, &clock, rng, out, err, phases, heap, Command::Test),
        // The commands are `check`, `build`, `run` and `test` (1:1 with Cargo).
        "build" => build::command(cx, effective_args, fs, env, net, host, &clock, rng, out, err, phases, heap),
        "patch" => patch_command::command(cx, args, fs, env, net, host, rng, out, err, phases, heap),
        "explain" => explain(cx, args.get(2), out),
        // The checkout's state, and with `--store` the home's store, removed (clean.rs).
        "clean" => clean::run(cx, fs, env, args, host, rng, out, heap),
        // Bounded store compaction, root-LRU budget eviction, and stale old-format cleanup (gc.rs).
        "gc" => gc::run(cx, args, fs, env, host, &clock, rng, out, err, heap),
        // Hidden: the checkout's journal helper, run by hand until a command starts one
        // (journal_ask.rs `HelperStart`): one stream held open, asks answered on its socket.
        "journal-helper" => journal_helper::run(cx, fs, &clock, host, rng, env, args, out, heap),
        // Hidden: executes a self-describing JIT-on-call binary produced by default `blaze build`.
        "jit-exec" => jit_exec::command(cx, args, fs, env, host, &clock, rng, out, err, phases, heap),
        "toolchain" => {
            let tc = include_str!("../../../pins/toolchain").trim();
            out.line(cx, format_args!("Rust {tc}"))?;
            Ok(Status::OK)
        }
        "warm-toolchain" => engine_check::warm_toolchain(cx, args, fs, env, net, host, &clock, rng, out, err, phases, heap),
        "install" => profile_cmd::run_install(cx, args, fs, env, host, &clock, rng, out, err, heap),
        "profile" => profile_cmd::run_profile(cx, args, fs, env, out, heap),
        "sysroot" => sysroot_stream::run(cx, args, fs, env, host, &clock, rng, out, err, heap),
        "store" => {
            if args.get(2) == Some("publish") {
                store::publish_command::run(cx, args, fs, env, &clock, host, rng, out, err, heap)
            } else {
                store_usage::run(cx, args, fs, env, out, heap)
            }
        }
        "peer" => peer::run(cx, args, fs, env, net, &clock, rng, out),
        "rpc" => rpc_command(cx, args, fs, env, net, host, &clock, rng, out, err, phases, heap),
        "self" => bin_shelf::run_self_command(cx, args, fs, env, net, host, &clock, rng, out, err, phases, heap),
        _unknown => Err(parse_error_to_cli(bstd::cli::CliError::UnknownSubcommand {
            name: sub,
            suggestion: bstd::cli::suggest_subcommand(&blaze_cli_spec::blaze_app::BLAZE_APP, sub),
        })),
    }
}

enum JsonSpecExpansion {
    Passthrough,
    Expanded(Args),
    ReportedError,
}

/// Thin CLI adapter for strict inline JSON specs (`blaze build '{...}'`, `blaze test '{...}'`,
/// `blaze run '{...}'`, `blaze check '{...}'`).
///
/// If the word immediately after the command starts with `{`, decodes strictly via `blaze-api`
/// (refusing unknown keys and illegal enum combos with a crisp `FixBox` hint) and converts into
/// canonical internal argv over the exact same command core.
fn expand_json_spec_args(
    cx: &Cx,
    sub: &str,
    args: &Args,
    err: &Out,
    env: Option<&bstd::env::Env>,
    heap: &'static blaze_own::Heap,
) -> Result<JsonSpecExpansion, CliError> {
    let Some(first_arg) = args.get(2) else {
        return Ok(JsonSpecExpansion::Passthrough);
    };
    let trimmed = first_arg.trim_start();
    if !trimmed.starts_with('{') {
        return Ok(JsonSpecExpansion::Passthrough);
    }
    if args.len() > 3 {
        emit_json_spec_fix_box(
            cx,
            err,
            env,
            sub,
            "inline JSON spec cannot be mixed with extra CLI flags; put all options inside the JSON object",
            heap,
        )?;
        return Ok(JsonSpecExpansion::ReportedError);
    }
    let alloc = heap.alloc();
    let argv_owned = match sub {
        "build" => match blaze_api::decode_build_spec_json(trimmed, alloc) {
            Ok(spec) => spec.to_cli_argv_in(alloc),
            Err(e) => {
                let msg = bstd::mem::format_in!(cx.frame(), "{e}");
                emit_json_spec_fix_box(cx, err, env, sub, msg.as_str(), heap)?;
                return Ok(JsonSpecExpansion::ReportedError);
            }
        },
        "test" => match blaze_api::decode_test_spec_json(trimmed, alloc) {
            Ok(spec) => spec.to_cli_argv_in(alloc),
            Err(e) => {
                let msg = bstd::mem::format_in!(cx.frame(), "{e}");
                emit_json_spec_fix_box(cx, err, env, sub, msg.as_str(), heap)?;
                return Ok(JsonSpecExpansion::ReportedError);
            }
        },
        "run" => match blaze_api::decode_run_spec_json(trimmed, alloc) {
            Ok(spec) => spec.to_cli_argv_in(alloc),
            Err(e) => {
                let msg = bstd::mem::format_in!(cx.frame(), "{e}");
                emit_json_spec_fix_box(cx, err, env, sub, msg.as_str(), heap)?;
                return Ok(JsonSpecExpansion::ReportedError);
            }
        },
        "check" => match blaze_api::decode_check_spec_json(trimmed, alloc) {
            Ok(spec) => spec.to_cli_argv_in(alloc),
            Err(e) => {
                let msg = bstd::mem::format_in!(cx.frame(), "{e}");
                emit_json_spec_fix_box(cx, err, env, sub, msg.as_str(), heap)?;
                return Ok(JsonSpecExpansion::ReportedError);
            }
        },
        _other => return Ok(JsonSpecExpansion::Passthrough),
    };
    let slices = with alloc = cx.frame().arena().alloc() {
        let mut slices = guarded::Scratch::with_capacity(argv_owned.len());
        for word in argv_owned.iter() {
            if word.as_str().contains('\0') {
                return Err(CliError::Usage("inline JSON arguments cannot contain NUL bytes"));
            }
            slices.push(word.as_str());
        }
        slices
    };
    let arg_list = bstd::args::ArgList::from_slices_in(slices.as_slice(), heap.shared());
    Ok(JsonSpecExpansion::Expanded(Args::from_list(arg_list)))
}

fn emit_json_spec_fix_box(
    cx: &Cx,
    err: &Out,
    env: Option<&bstd::env::Env>,
    sub: &str,
    detail: &str,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    use blaze_report::frame::{FixBox, FixOption, fix_box, message};

    let example_json = match sub {
        "build" => {
            r#"blaze build '{"packages":["blaze-api"],"emit":"precompiled","profile":"release"}'"#
        }
        "test" => r#"blaze test '{"packages":["blaze-api"],"filter":"dst"}'"#,
        "run" => r#"blaze run '{"packages":["demo"],"bin":"app","args":["--help"]}'"#,
        _other => r#"blaze check '{"packages":["blaze-api"]}'"#,
    };
    let example_repl = match sub {
        "build" => {
            r#"blaze eval 'crates.rdeps("blaze-flow").where(|c| !c.is_proc_macro).build(.{ emit: Precompiled, profile: Release })'"#
        }
        "test" => r#"blaze eval 'crates.named("blaze-*").test(.{ filter: "dst" })'"#,
        _other => r#"blaze eval 'crates.named("blaze-*").check()'"#,
    };

    let caps = diagnostic_caps(env, err, Choice::Auto)?;
    let alloc = heap.alloc();
    let mut rendered = guarded::guard(blaze_own::cap::String::new(), alloc);
    let headline = bstd::mem::format_in!(cx.frame(), "invalid `{sub}` JSON spec: {detail}");
    with alloc = alloc { message(&mut rendered.0, blaze_report::Severity::Error, headline.as_str(), &[], caps); }
    let options = [
        FixOption {
            label: "Pass a valid JSON spec",
            file_hint: "",
            command: example_json,
            code_lines: &[],
        },
        FixOption {
            label: if sub == "run" { "Or pass the arguments directly" } else { "Or use `blaze eval`" },
            file_hint: "",
            command: if sub == "run" { "blaze run -p demo --bin app -- --help" } else { example_repl },
            code_lines: &[],
        },
    ];
    with alloc = alloc { fix_box(&mut rendered.0, &FixBox { title: "fix", options: &options }, caps); }
    if !rendered.is_empty() {
        err.write_all(cx, rendered.as_bytes())?;
    }
    Ok(())
}

/// Extracts `--manifest-path <PATH>` or `--manifest-path=<PATH>` from `args` before any `--`
/// passthrough separator so child program arguments are never misinterpreted.
fn extract_manifest_path(args: &Args) -> Result<Option<&str>, CliError> {
    let mut iter = args.each().skip(2).take_while(|a| *a != "--");
    let mut found = None;
    while let Some(arg) = iter.next() {
        if arg == "--manifest-path" {
            let val = iter.next().ok_or_else(|| CliError::Usage("--manifest-path requires a path to a `Cargo.toml` file"))?;
            found = Some(val);
        } else if let Some(val) = arg.strip_prefix("--manifest-path=") {
            found = Some(val);
        }
    }
    Ok(found)
}

/// Extracts explicit `-p` / `--package` values from `args` before any `--` passthrough
/// separator so `units::lay` and `Graph::new` prune unreachable workspace proc-macros and
/// external crate fetches. Returns empty when `--workspace` / `--all` is present.
fn extract_packages<'a, 'f>(args: &'a Args, frame: &'f Frame) -> guarded::Scratch<'f, &'a str> {
    with alloc = frame.arena().alloc() {
        let mut out = guarded::Scratch::new();
        let mut iter = args.each().skip(2).take_while(|a| *a != "--");
        while let Some(arg) = iter.next() {
            if arg == blaze_cli_spec::FLAG_WORKSPACE || arg == "--all" {
                out.clear();
                return out;
            }
            if matches!(arg, "-p" | "--package") {
                if let Some(val) = iter.next().filter(|val| !val.is_empty()).filter(|val| !val.starts_with('-')) {
                    out.push(val);
                }
            } else if let Some(val) = arg.strip_prefix("--package=").or_else(|| arg.strip_prefix("-p=")) {
                if !val.is_empty() {
                    out.push(val);
                }
            }
        }
        out
    }
}

/// Maximum size of a JSON request read from stdin by `blaze rpc` (1 MiB, rule 18).
const MAX_RPC_INPUT_BYTES: usize = 1024 * 1024;
/// Maximum captured stdout/stderr bytes per `blaze rpc` invocation (16 MiB, rule 18).
const MAX_RPC_CAPTURE_BYTES: usize = 16 * 1024 * 1024;

pub(crate) struct RpcCaptureSink {
    pub(crate) buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
}

pub(crate) struct CapturePair {
    out_buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
    err_buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
    pub(crate) out: Out,
    pub(crate) err: Out,
}

impl CapturePair {
    pub(crate) fn new(heap: &'static blaze_own::Heap) -> Self {
        let out_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
        let err_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
        let out = Out::with_sink_in(
            bstd::out::Stream::Out,
            bstd::term::Tty::NotTerminal,
            RpcCaptureSink { buf: std::sync::Arc::clone(&out_buf) },
            heap.shared(),
        );
        let err = Out::with_sink_in(
            bstd::out::Stream::Err,
            bstd::term::Tty::NotTerminal,
            RpcCaptureSink { buf: std::sync::Arc::clone(&err_buf) },
            heap.shared(),
        );
        Self { out_buf, err_buf, out, err }
    }

    pub(crate) fn take_strings<'a>(
        &self,
        alloc: blaze_own::Alloc<'a>,
    ) -> (blaze_own::String<blaze_own::Alloc<'a>>, blaze_own::String<blaze_own::Alloc<'a>>) {
        let out_g = self.out_buf.lock().unwrap_or_else(|e| e.into_inner());
        let out_s = blaze_own::String::from_str_in(&std::string::String::from_utf8_lossy(&out_g), alloc);
        let err_g = self.err_buf.lock().unwrap_or_else(|e| e.into_inner());
        let err_s = blaze_own::String::from_str_in(&std::string::String::from_utf8_lossy(&err_g), alloc);
        (out_s, err_s)
    }
}

impl bstd::out::OutSink for RpcCaptureSink {
    fn write_chunk(&self, _cx: &Cx, bytes: &[u8]) -> Result<(), &'static str> {
        let mut guard = self.buf.lock().map_err(|_| "rpc capture buffer lock poisoned")?;
        let room = MAX_RPC_CAPTURE_BYTES.saturating_sub(guard.len());
        let take = bytes.len().min(room);
        guard.extend_from_slice(&bytes[..take]);
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RpcDispatchKind {
    Check,
    Build,
    Run,
    Test,
    WhyDirect(engine_why::WhyQuery<'static>),
    WhyTarget,
}

struct RpcDispatch<'r, 'a> {
    kind: RpcDispatchKind,
    argv: guarded::Scratch<'a, &'r str>,
    artifact: Option<&'r str>,
    stats: bool,
    plain: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RpcPlanError {
    code: &'static str,
    path: Option<&'static str>,
    message: &'static str,
}

fn rpc_push_safety<'r, 'a>(argv: &mut guarded::Scratch<'a, &'r str>, safety: &'r blaze_api::ASafetyPolicy<'a>) using alloc: blaze_own::Alloc<'a> {
    if safety.allow_all_unsafe {
        argv.push("--allow-unsafe");
    }
}

fn rpc_push_debug<'r, 'a>(argv: &mut guarded::Scratch<'a, &'r str>, debug: blaze_api::DebugOpts) using alloc: blaze_own::Alloc<'a> {
    if debug.stats {
        argv.push("--stats");
    }
    argv.push("--color");
    argv.push("never");
    argv.push("--view");
    argv.push(if debug.plain { "agent" } else { "json" });
}

/// Sans-IO planner translating a canonical [`blaze_api::Request`] into an internal command
/// dispatch plan and canonical argv.
fn rpc_plan<'r, 'a>(req: &'r blaze_api::ARequest<'a>, alloc: blaze_own::Alloc<'a>) -> Result<RpcDispatch<'r, 'a>, RpcPlanError> {
    use blaze_api::{CompileMode, Request, Target, WhyQuery};

    with alloc = alloc {
        let mut argv = guarded::Scratch::new();
        argv.push("blaze");
        match req {
            Request::Check { target, safety, debug } => {
                argv.push("check");
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { .. } => {
                        return Err(RpcPlanError {
                            code: "invalid_target",
                            path: Some("target"),
                            message: "target kind `bin` is not valid for `check`",
                        });
                    }
                    Target::Test { package, filter } => {
                        if filter.is_some() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.filter"),
                                message: "target kind `test` with `filter` is only valid for `test`",
                            });
                        }
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Check,
                    argv,
                    artifact: None,
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Build { target, mode, out, safety, debug } => {
                argv.push("build");
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { package, name } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        argv.push("--bin");
                        argv.push(name.as_str());
                    }
                    Target::Test { .. } => {
                        return Err(RpcPlanError {
                            code: "invalid_target",
                            path: Some("target"),
                            message: "target kind `test` is not valid for `build`",
                        });
                    }
                }
                match *mode {
                    CompileMode::Jit { eager: false } => {
                        argv.push("--jit");
                    }
                    CompileMode::Jit { eager: true } => {
                        argv.push("--jit");
                        argv.push("--compile-all");
                    }
                    CompileMode::ExperimentalAot { opt_all: false } => {
                        argv.push("--aot-experimental");
                    }
                    CompileMode::ExperimentalAot { opt_all: true } => {
                        argv.push("--aot-experimental");
                        argv.push("--opt-all");
                    }
                }
                if let Some(out_path) = out {
                    argv.push("--output");
                    argv.push(out_path.as_str());
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Build,
                    argv,
                    artifact: out.as_ref().map(|s| s.as_str()),
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Run { target, args, safety, debug } => {
                argv.push("run");
                argv.push("--quiet");
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { package, name } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        argv.push("--bin");
                        argv.push(name.as_str());
                    }
                    Target::Test { .. } => {
                        return Err(RpcPlanError {
                            code: "invalid_target",
                            path: Some("target"),
                            message: "target kind `test` is not valid for `run`",
                        });
                    }
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                if !args.is_empty() {
                    argv.push("--");
                    for arg in args.iter() {
                        argv.push(arg.as_str());
                    }
                }
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Run,
                    argv,
                    artifact: None,
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Test { target, safety, debug } => {
                argv.push("test");
                let mut test_filter: Option<&'r str> = None;
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { package, name } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        argv.push("--bin");
                        argv.push(name.as_str());
                    }
                    Target::Test { package, filter } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        test_filter = filter.as_ref().map(|f| f.as_str());
                    }
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                if let Some(flt) = test_filter {
                    argv.push("--");
                    argv.push(flt);
                }
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Test,
                    argv,
                    artifact: None,
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Why { query } => {
                argv.push("why");
                let kind = match query {
                    WhyQuery::Summary { limit } => RpcDispatchKind::WhyDirect(engine_why::WhyQuery::Summary {
                        limit: usize::try_from(*limit).unwrap_or(usize::MAX),
                    }),
                    WhyQuery::Top { limit } => RpcDispatchKind::WhyDirect(engine_why::WhyQuery::Top {
                        limit: usize::try_from(*limit).unwrap_or(usize::MAX),
                    }),
                    WhyQuery::Wasted { limit } => RpcDispatchKind::WhyDirect(engine_why::WhyQuery::Wasted {
                        limit: usize::try_from(*limit).unwrap_or(usize::MAX),
                    }),
                    WhyQuery::Target { target } => {
                        argv.push(target.as_str());
                        RpcDispatchKind::WhyTarget
                    }
                };
                Ok(RpcDispatch { kind, argv, artifact: None, stats: false, plain: false })
            }
        }
    }
}

/// Parses `--view json` finding/note/refused lines emitted by `blaze-report` into canonical
/// [`blaze_api::Diagnostic`] entries.
fn parse_json_diagnostics<'a>(
    text: &str,
    alloc: blaze_own::Alloc<'a>,
) -> Vec<blaze_api::ADiagnostic<'a>, blaze_own::Alloc<'a>> {
    use blaze_api::{Diagnostic, DiagnosticSeverity};
    use bstd::data::Value;

    let mut diags = Vec::new_in(alloc);
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if !line.starts_with('{') {
            continue;
        }
        let Ok(Value::Map(ref map)) = bstd::json::read_in(line.as_bytes(), bstd::json::Limits::SHIPPED, alloc) else {
            continue;
        };
        if let (Some(Value::Text(sev)), Some(Value::Text(msg))) = (map.get("severity"), map.get("message")) {
            let severity = match sev.as_str() {
                "error" => DiagnosticSeverity::Error,
                "warning" | "advice" => DiagnosticSeverity::Warning,
                "help" => DiagnosticSeverity::Help,
                _other => DiagnosticSeverity::Note,
            };
            let text_field = |key: &str| {
                map.get(key).and_then(Value::as_str).filter(|s| !s.is_empty())
                    .map(|s| blaze_own::String::from_str_in(s, alloc))
            };
            let position = |key: &str| map.get(key).and_then(Value::as_u64).and_then(|v| u32::try_from(v).ok());
            diags.push(Diagnostic {
                severity,
                message: blaze_own::String::from_str_in(msg.as_str(), alloc),
                code: text_field("code"),
                file: text_field("path"),
                line: position("line"),
                column: position("col"),
            });
        } else if let Some(Value::Text(note)) = map.get("note") {
            diags.push(Diagnostic {
                severity: DiagnosticSeverity::Note,
                message: blaze_own::String::from_str_in(note.as_str(), alloc),
                code: None,
                file: None,
                line: None,
                column: None,
            });
        } else if let Some(Value::Text(refused)) = map.get("refused") {
            diags.push(Diagnostic {
                severity: DiagnosticSeverity::Error,
                message: blaze_own::String::from_str_in(refused.as_str(), alloc),
                code: None,
                file: None,
                line: None,
                column: None,
            });
        }
    }
    diags
}

fn rpc_error_code(error: &CliError) -> &'static str {
    match error {
        CliError::Usage(_) | CliError::UsageText(_) | CliError::NoSuchCommand { .. } => {
            "invalid_usage"
        }
        CliError::RunPackage(_) => "package_selection",
        CliError::Program(_) | CliError::Ran { .. } => "manifest_refused",
        CliError::GrantSpec(_) | CliError::HostGrant(_) => "grant_error",
        CliError::Export(_) => "build_error",
        CliError::EngineCheck(_) => "check_error",
        CliError::Start(_) | CliError::OwnProcess(_) | CliError::RunNames(_) | CliError::RunLine(_) => "run_error",
        CliError::Test(_) | CliError::TestArgs | CliError::TestPool(_) => "test_error",
        CliError::Fs(_)
        | CliError::Path(_)
        | CliError::Out(_)
        | CliError::Missing(_)
        | CliError::SelfShelf(_)
        | CliError::EnvName(_)
        | CliError::EnvNotAllowed(_) => "io_error",
        CliError::Interrupted(_) => "interrupted",
        CliError::Changed { .. }
        | CliError::MacroFiles(_)
        | CliError::Leaves(_)
        | CliError::Text { .. }
        | CliError::FetchStalled { .. }
        | CliError::FactShim { .. }
        | CliError::Sdk(_)
        | CliError::Sysroot(_)
        | CliError::RemoteCheckout(_)
        | CliError::Remote(_)
        | CliError::Store(_)
        | CliError::BuildId(_)
        | CliError::Pool(_)
        | CliError::CpuSlots(_)
        | CliError::ProcAnswers(_)
        | CliError::Clean(_)
        | CliError::Gc(_)
        | CliError::JournalHelper(_)
        | CliError::Input { .. }
        | CliError::CrateInput { .. }
        | CliError::Shelf(_)
        | CliError::Toolchain(_)
        | CliError::Panicked { .. }
        | CliError::Draw(_)
        | CliError::Lints(_)
        | CliError::Peer(_)
        | CliError::PackagePicker(_)
        | CliError::Prebuilt(_)
        | CliError::CapSandbox(_)
        | CliError::PgoProfile(_)
        | CliError::Profile(_)
        | CliError::RemoteCas(_)
        | CliError::ClangShelf(_)
        | CliError::Signals(_) => "command_error",
    }
}

fn emit_rpc_error<'a>(
    cx: &Cx,
    out: &Out,
    code: &str,
    message: &str,
    path: Option<&str>,
    diagnostics: Vec<blaze_api::ADiagnostic<'a>, blaze_own::Alloc<'a>>,
    alloc: blaze_own::Alloc<'a>,
) -> Result<Status, CliError> {
    let response = blaze_api::Response::Err {
        error: blaze_api::ResponseError {
            code: blaze_own::String::from_str_in(code, alloc),
            message: blaze_own::String::from_str_in(message, alloc),
            path: path.map(|p| blaze_own::String::from_str_in(p, alloc)),
        },
        diagnostics,
    };
    let encoded = blaze_api::encode_response_json(&response, alloc);
    out.line(cx, encoded.as_str())?;
    Ok(Status::FAILED)
}

fn read_rpc_stdin<'f>(frame: &'f Frame) -> Result<&'f str, &'static str> {
    use std::io::Read as _;
    let stdin = std::io::stdin();
    let mut locked = stdin.lock().take(bstd::int::Cast::<usize, u64>::widen(MAX_RPC_INPUT_BYTES) + 1);
    let mut bytes = std::vec::Vec::new();
    if locked.read_to_end(&mut bytes).is_err() {
        return Err("failed to read JSON request from stdin");
    }
    if bytes.len() > MAX_RPC_INPUT_BYTES {
        return Err("JSON request on stdin exceeded 1 MiB limit");
    }
    let text = core::str::from_utf8(&bytes).map_err(|_| "stdin request is not valid UTF-8")?;
    Ok(&*frame.alloc_str(text))
}

/// Top-level `blaze rpc [request-json]` entrypoint: reads a canonical JSON [`blaze_api::Request`]
/// from the optional positional argument or stdin, dispatches to the matching internal command,
/// and writes a single canonical [`blaze_api::Response`] JSON line on stdout.
#[expect(clippy::too_many_arguments, reason = "top-level rpc command: each argument one specific capability")]
fn rpc_command(
    cx: &Cx,
    args: &Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let argv = with alloc = frame.arena().alloc() {
        let mut argv = guarded::Scratch::with_capacity(args.len());
        argv.extend_from_iter(args.each());
        argv
    };
    let parsed = match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        argv.as_slice().get(1..).unwrap_or(&[]),
        alloc,
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(parsed)) => parsed,
        Ok(bstd::cli::ParseOutcome::Help { .. } | bstd::cli::ParseOutcome::Version { .. }) => {
            return Ok(Status::OK);
        }
        Err(error) => {
            let msg = bstd::mem::format_in!(frame, "{error}");
            return emit_rpc_error(cx, out, "invalid_args", msg.as_str(), None, Vec::new_in(alloc), alloc);
        }
    };
    let positionals = parsed.pre_passthrough_positionals();
    let raw_json = match positionals {
        [] => match read_rpc_stdin(frame) {
            Ok(text) => text,
            Err(msg) => {
                return emit_rpc_error(cx, out, "stdin_error", msg, None, Vec::new_in(alloc), alloc);
            }
        },
        [json] => *json,
        [_, _, ..] => {
            return emit_rpc_error(
                cx,
                out,
                "invalid_args",
                "blaze rpc takes at most one positional JSON argument",
                None,
                Vec::new_in(alloc),
                alloc,
            );
        }
    };
    rpc_execute_json(cx, raw_json, fs, env, net, host, clock, rng, out, err, phases, heap)
}

#[expect(clippy::too_many_arguments, reason = "rpc JSON executor: each argument one specific capability")]
fn rpc_execute_json(
    cx: &Cx,
    raw_json: &str,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    _err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let request = match blaze_api::decode_request_json(raw_json, alloc) {
        Ok(req) => req,
        Err(blaze_api::ApiDecodeError::Syntax(error)) => {
            let msg = bstd::mem::format_in!(frame, "{error}");
            return emit_rpc_error(cx, out, "decode_syntax", msg.as_str(), None, Vec::new_in(alloc), alloc);
        }
        Err(blaze_api::ApiDecodeError::Schema(error)) => {
            let msg = bstd::mem::format_in!(frame, "{error}");
            let path = (!error.path.as_str().is_empty()).then_some(error.path.as_str());
            return emit_rpc_error(cx, out, "decode_schema", msg.as_str(), path, Vec::new_in(alloc), alloc);
        }
    };
    let (status, response) = rpc_execute_request(cx, &request, fs, env, net, host, clock, rng, phases, heap, alloc);
    let encoded = blaze_api::encode_response_json(&response, alloc);
    out.line(cx, encoded.as_str())?;
    Ok(status)
}

/// Executes a decoded canonical [`blaze_api::Request`] directly in-process and returns the
/// command exit status alongside the structured [`blaze_api::Response`].
///
/// Shared by both `blaze rpc` and `blaze mcp` (`blaze_rpc` tool) — zero subprocess spawning.
#[expect(clippy::too_many_arguments, reason = "in-process rpc executor: each argument one specific capability")]
pub(crate) fn rpc_execute_request<'a>(
    cx: &Cx,
    request: &blaze_api::ARequest<'a>,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    alloc: blaze_own::Alloc<'a>,
) -> (Status, blaze_api::AResponse<'a>) {
    let frame = cx.frame();
    let plan = match rpc_plan(request, alloc) {
        Ok(plan) => plan,
        Err(error) => {
            return (
                Status::FAILED,
                blaze_api::Response::Err {
                    error: blaze_api::ResponseError {
                        code: blaze_own::String::from_str_in(error.code, alloc),
                        message: blaze_own::String::from_str_in(error.message, alloc),
                        path: error.path.map(|p| blaze_own::String::from_str_in(p, alloc)),
                    },
                    diagnostics: Vec::new_in(alloc),
                },
            );
        }
    };
    let capture = CapturePair::new(heap);
    let cap_out = &capture.out;
    let cap_err = &capture.err;
    let arg_list = bstd::args::ArgList::from_slices_in(plan.argv.as_slice(), heap.shared());
    let synthetic_args = Args::from_list(arg_list);
    let started = phases.now();
    let outcome: Result<Status, CliError> = match plan.kind {
        RpcDispatchKind::Check => {
            check_command::run(cx, &synthetic_args, fs, env, net, host, clock, rng, cap_out, cap_err, phases, heap)
        }
        RpcDispatchKind::Build => {
            build::command(cx, &synthetic_args, fs, env, net, host, clock, rng, cap_out, cap_err, phases, heap)
        }
        RpcDispatchKind::Run => {
            engine_start::command(cx, &synthetic_args, fs, env, net, host, clock, rng, cap_out, cap_err, phases, heap, Command::Run)
        }
        RpcDispatchKind::Test => {
            engine_start::command(cx, &synthetic_args, fs, env, net, host, clock, rng, cap_out, cap_err, phases, heap, Command::Test)
        }
        RpcDispatchKind::WhyDirect(query) => {
            run_package::locate(cx, fs, &checkout::Checkout::Here, frame).and_then(|located| {
                Ok(engine_why::query_causal(cx, &located.root, query, cap_out)?.unwrap_or(Status::FAILED))
            })
        }
        RpcDispatchKind::WhyTarget => {
            engine_check::why(cx, &synthetic_args, fs, env, net, host, clock, rng, cap_out, cap_err, phases, heap)
        }
    };
    let wall_ms = phases.since(started) / 1_000_000;
    let (captured_out, captured_err) = capture.take_strings(alloc);
    let diag_source = match plan.kind {
        RpcDispatchKind::Build | RpcDispatchKind::Run => captured_err.as_str(),
        RpcDispatchKind::Check
        | RpcDispatchKind::Test
        | RpcDispatchKind::WhyDirect(_)
        | RpcDispatchKind::WhyTarget => captured_out.as_str(),
    };
    let diagnostics = if plan.plain || matches!(plan.kind, RpcDispatchKind::WhyDirect(_) | RpcDispatchKind::WhyTarget) {
        Vec::new_in(alloc)
    } else {
        parse_json_diagnostics(diag_source, alloc)
    };
    match outcome {
        Ok(status) => {
            let is_why = matches!(plan.kind, RpcDispatchKind::WhyDirect(_) | RpcDispatchKind::WhyTarget);
            let tab = (is_why && !captured_out.is_empty())
                .then(|| blaze_own::String::from_str_in(captured_out.as_str(), alloc));
            let stdout_field = (!is_why && !captured_out.is_empty())
                .then(|| blaze_own::String::from_str_in(captured_out.as_str(), alloc));
            let stderr_field = (!captured_err.is_empty())
                .then(|| blaze_own::String::from_str_in(captured_err.as_str(), alloc));
            let artifact = (status == Status::OK)
                .then_some(plan.artifact)
                .flatten()
                .map(|path| blaze_own::String::from_str_in(path, alloc));
            let stats = plan.stats.then_some(blaze_api::CommandStats {
                wall_ms,
                tasks_total: 0,
                tasks_cached: 0,
                tasks_executed: 0,
                peak_rss_bytes: None,
            });
            let response = blaze_api::Response::Ok {
                exit_code: i32::from(status.0),
                diagnostics,
                artifact,
                stdout: stdout_field,
                stderr: stderr_field,
                tab,
                stats,
            };
            (status, response)
        }
        Err(error) => {
            let msg = bstd::mem::format_in!(frame, "{error}");
            let code = rpc_error_code(&error);
            bstd::error::ignored(error, Ignore::SaidInRpc);
            (
                Status::FAILED,
                blaze_api::Response::Err {
                    error: blaze_api::ResponseError {
                        code: blaze_own::String::from_str_in(code, alloc),
                        message: blaze_own::String::from_str_in(msg.as_str(), alloc),
                        path: None,
                    },
                    diagnostics,
                },
            )
        }
    }
}

/// What `blaze check --fix` ended with: `R` is the check's answer (engine_check.rs `Checked`).
enum Fixed<'f, R> {
    /// A refusal was printed; nothing was written.
    Refused,
    /// The fixes were written and the check ran again: its answer, and what it printed.
    Checked(R, print::Shown<'f>),
}

/// `blaze check --fix <selector>...` (D70; fix.rs): the check run once with nothing printed, its
/// findings chosen by `selectors` and their fixes written through `W` as one transaction (every
/// refusal decided before a byte is written), then the check run again in the same command,
/// printing what is left in the command's view. `run` is the engine's check as engine_check.rs
/// `serve` makes it (and main.rs's tests `check_in`).
fn fix_then_check<'f, W: fix::Writer + Default, R>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    selectors: &[&str],
    (caps, view, shown_root): (blaze_report::frame::Caps, View, &'f str),
    frame: &'f Frame,
    out: &Out,
    run: &mut dyn FnMut(print::Shown<'f>) -> Result<(R, print::Shown<'f>), CliError>,
) -> Result<Fixed<'f, R>, CliError> {
    let mut first = print::Shown::new(caps, view, shown_root, frame);
    first.quiet = true;
    let (_, first) = run(first)?;
    let shown = print::Shown::new(caps, view, shown_root, frame);
    match fix::apply(cx, root, &W::default(), &first.listed, selectors, frame)? {
        Err(refusal) => {
            let words = bstd::mem::format_in!(frame, "{refusal}");
            print::refused(cx, words.as_str(), &shown, frame, out)?;
            Ok(Fixed::Refused)
        }
        Ok(applied) => {
            let n = applied.fixed.len();
            let mut words = bstd::mem::format_in!(frame, "applied {n} {} in {} {}:", if n == 1 { "fix" } else { "fixes" }, applied.files, if applied.files == 1 { "file" } else { "files" });
            for id in applied.fixed.iter() {
                words.push_str(" ");
                words.push_str(id.as_str());
            }
            print::note(cx, words.as_str(), &shown, frame, out)?;
            let (finished, shown) = run(shown)?;
            Ok(Fixed::Checked(finished, shown))
        }
    }
}

/// The exit status of a `check` that found nothing while a stage it is defined to run did not
/// run: not 0, which only a complete check returns (`blaze explain 3`).
pub(crate) const INCOMPLETE: Status = Status(3);

/// The exit status of a `check` that found no error in the code it checked while it could not
/// check some items (not_checked/items.rs names each, by cause): a failure, but not of the
/// user's code (`blaze explain 4`). An error found wins: status 1, both summary lines printed.
pub(crate) const UNCHECKED_ITEMS: Status = Status(4);

/// The exit statuses `blaze` returns, each with what it means: `blaze explain <status>` prints
/// one, `blaze explain` all.
const STATUSES: [(u8, &str); 5] = [
    (0, "check: every stage `check` is defined to run ran and found nothing (run: the program's own status); clean: each folder it printed was removed, or it printed \"nothing to remove\""),
    (1, "check: an error was found, a task failed, or blaze itself failed (its message says which); run: the program's own status; test: a test failed or was not run, the check found errors, or the filters matched no test; clean: a folder was not blaze's, or the disk refused (named), and nothing after it was removed"),
    (3, "check: incomplete: the stages that ran found nothing, but a stage `check` is defined to run is not built yet or did not run whole (a body's borrow check refused, say); the closing line's \"NOT checked\" names which, and a note before it why; not a pass"),
    (4, "check: blaze could not check some items (each named by its cause in the \"not checked because ..\" lines, counted in \"the check is incomplete: blaze could not check N items\"); the code it did check had no error; not a pass"),
    (125, "run and test: blaze did not start the program (the manifest, a finding, a build or the start failed; its message says which); no program returned it; test: blaze stopped serving the suite (its own fault); the summary of outcomes so far is printed above"),
];

fn explain(cx: &Cx, asked: Option<&str>, out: &Out) -> Result<Status, CliError> {
    let wanted = match asked {
        None => None,
        Some(word) => Some(word.parse::<u8>().map_err(|_| CliError::Usage("`blaze explain` takes an exit status, a number"))?),
    };
    let mut said = false;
    for (status, words) in STATUSES.iter().filter(|(status, _)| wanted.map_or(true, |w| w == *status)) {
        out.line(cx, format_args!("exit status {status}: {words}"))?;
        said = true;
    }
    match said {
        true => Ok(Status::OK),
        false => Err(CliError::Usage("`blaze explain`: blaze returns no such exit status")),
    }
}

/// [`work::CHECK_STAGES`] split: those this command ran, and those it did not: a stage this
/// build does not run, and the names stage when the answer holds no crate's names
/// (`names_held`): never a pass printed over a stage that did not run.
/// `types_whole`: no body said its types were not checked (`print::Shown::types_unchecked`).
/// `borrows_whole`: no body said its borrows were not checked (`print::Shown::borrows_unchecked`);
/// the borrows stage also needs every body's types checked (an ill-typed body is not borrow
/// checked), and is built only with `body_types::BORROWS_ARE_ERRORS` (work.rs `CHECK_STAGES`).
fn check_coverage(names_held: bool, types_whole: bool, borrows_whole: bool, frame: &Frame) -> (guarded::Scratch<'_, &'static str>, guarded::Scratch<'_, &'static str>) {
    with alloc = frame.arena().alloc() {
        let mut ran = guarded::Scratch::new();
        let mut not = guarded::Scratch::new();
        for (stage, built, _) in work::CHECK_STAGES {
            match built
                && (names_held || stage != work::NAMES_STAGE)
                && (types_whole || stage != work::TYPES_STAGE)
                && ((types_whole && borrows_whole) || stage != work::BORROWS_STAGE)
            {
                true => ran.push(stage),
                false => not.push(stage),
            }
        }
        (ran, not)
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;

    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::*;

    const MANIFEST: &str = "[package]\nname = \"wide\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    /// Smaller than the workspace's outlines together, larger than any one but `big.rs`'s. An
    /// outline takes about 2 KiB of scratch a top-level item (blaze-zir walks each part
    /// with vectors of its own, never reused: 1,000 one-line functions passed 2 MiB, measured).
    const SCRATCH: usize = 2 << 20;
    const MODULES: usize = 40;

    /// Run both page job sets in order for fixtures with no previous root.
    pub(crate) fn try_encode_fixture<'a>(
        kept: &blaze_engine::pages::Kept<'_>,
        alloc: blaze_own::SharedAlloc<'a>,
    ) -> Result<blaze_engine::pages::Encoded<'a>, blaze_engine::pages::PagesError> {
        let built = blaze_engine::pages::try_encode_par(
            kept,
            None,
            |_| None,
            alloc,
            |jobs| blaze_own::Vec::from_iter_in(jobs.iter().map(|job| job.run(alloc)), alloc),
            |jobs| blaze_own::Vec::from_iter_in(jobs.iter().map(|job| job.run(alloc)), alloc),
        )?;
        Ok(built.encoded)
    }

    /// `n` functions, about 16 bytes of text each.
    fn functions(n: usize) -> std::string::String {
        let mut text = std::string::String::new();
        for i in 0..n {
            writeln!(text, "fn f{i:05}() {{}}").expect("a string takes text");
        }
        text
    }

    /// One `blaze check` as the tests run it: the engine's (engine_check.rs `check`, as its
    /// `serve` runs it), what it printed counted, and the engine's own counts.
    struct Checked {
        /// The exit status the command returns (`engine_check::Checked::status`): always given;
        /// an `Option` so a test compares it with `Some(n)` as the command's tests do.
        status: Option<u8>,
        /// The errors it found (`Counts.errors`): notes are not counted.
        errors: u32,
        /// The tasks that failed on their own (`Counts.failures`), apart from the errors.
        failures: u32,
        /// `--fix` refused (its line printed) and wrote nothing.
        refused: bool,
        /// Each finding's (code, id), in the order listed.
        ids: std::vec::Vec<(std::string::String, std::string::String)>,
        /// Each finding's words, in the same order: what a failing assertion quotes.
        words: std::vec::Vec<std::string::String>,
        /// The profile the request wrote (print.rs `PROFILE`): what a failing count names.
        profile: std::string::String,
        /// The engine's counts (`None` when `--fix` refused, so no second check ran).
        engine: Option<engine_check::Checked>,
    }

    impl Checked {
        /// The engine's counts of a check that ran (a `--fix` refusal has none).
        fn engine(&self) -> &engine_check::Checked {
            self.engine.as_ref().unwrap_or_else(|| panic!("the --fix was refused: no check ran again"))
        }

        /// The tasks the stage `stage` entered.
        fn entered(&self, stage: blaze_engine::Stage) -> u32 {
            self.engine().stages[stage.index()].entered
        }

        /// Nothing moved: the certificate stood and no task was entered.
        fn stood(&self) -> bool {
            self.engine().certified && self.engine().entered == 0
        }
    }

    // The test modules, one a file under src/tests/ (a new test is a new file, its line here).
    mod check_whole_tests;
    mod draw_tests;
    mod extra_roots_tests;
    mod failed_call_tests;
    mod failed_roots_tests;
    mod fix_tests;
    mod members_tests;
    mod names_records_tests;
    mod names_verified_once_tests;
    mod engine_check_tests;
    mod engine_bases_worktrees_tests;
    mod engine_ready_edit_tests;
    mod names_oracle_tests;
    mod engine_const_macro_body_tests;
    mod engine_body_memory_tests;
    mod engine_body_reads_memory_tests;
    mod engine_body_coverage_tests;
    mod engine_macro_mods_tests;
    mod engine_found_files_tests;
    mod engine_skipped_targets_tests;
    mod engine_script_reads_tests;
    mod engine_script_reads_e2e_tests;
    mod engine_script_hole_tests;
    mod host_tool_facts_tests;
    mod engine_memory_tests;
    mod engine_status_tests;
    mod engine_phase_mem_tests;
    mod engine_tail_mem_tests;
    mod engine_body_frames_tests;
    mod engine_seeds_tests;
    mod engine_answer_rows_tests;
    mod engine_answer_columns_tests;
    mod engine_module_facts_tests;
    mod engine_unnamed_calls_tests;
    mod engine_expansion_tests;
    mod engine_lazy_expansions_tests;
    mod engine_owed_listing_tests;
    mod engine_head_notes_tests;
    mod engine_refusal_causes_tests;
    mod engine_refused_reads_tests;
    mod engine_macro_scope_tests;
    mod engine_builtin_reads_tests;
    mod engine_unit_heads_tests;
    mod engine_unit_files_tests;
    mod engine_member_heads_tests;
    mod engine_body_locals_tests;
    mod engine_borrow_forms_tests;
    mod engine_expansion_heads_tests;
    mod engine_head_cells_tests;
    mod engine_scope_reads_tests;
    mod engine_scope_reads_tables_tests;
    mod engine_edit_rows_tests;
    mod engine_token_keys_tests;
    mod engine_heads_once_tests;
    mod engine_heads_cover_tests;
    mod engine_heads_failed_once_tests;
    mod engine_heads_found_tests;
    mod engine_heads_split_tests;
    mod engine_heads_stop_tests;
    mod engine_body_facts_tests;
    mod engine_run_answer_tests;
    mod world_run;
    mod world_comptime;
    mod engine_listing_record_tests;
    mod engine_owners_once_tests;
    mod engine_plan_answer_tests;
    mod engine_workers_equal_tests;
    mod engine_meter_tests;
    mod include_data_tests;
    mod include_outside_tests;
    mod lint_holes_tests;
    mod lints_tests;
    mod owners_tests;
    mod refused_targets_tests;
    mod run_records_in_place_tests;
    mod script_features_record_tests;
    mod signature_grain_tests;
    mod stale_facts_tests;

    fn write(io: &Io, path: &str, text: &str) {
        write_in(io, WS, path, text);
    }

    /// [`write`] into the checkout `at`.
    fn write_in(io: &Io, at: Checkout, path: &str, text: &str) {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new(at.dir).expect("a path")).expect("open");
        root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
    }

    /// Two worktrees of one repository on one machine, one home (remote-read.md, "Shared across
    /// worktrees (2026-11-16)"): the same files at two paths. Every record is keyed by text alone
    /// (rules 25 and 71), so the second worktree's cold check answers from the records the first
    /// made, entering no task, and its findings are the first's and a fresh home's; a body edit
    /// in the second enters that body alone there (no names), and the first's answer stands.
    /// Ported on 2026-11-19 from store_worktree_tests.rs, which ran the old checker's request
    /// (its planted control, the checkout's path let into the old drive's keys, went with it).
    #[test]
    fn a_second_worktree_answers_from_the_first_ones_records() {
        const ONE: Checkout = Checkout { dir: "one", shown: "/one" };
        const TWO: Checkout = Checkout { dir: "two", shown: "/two" };
        // A crate root with two modules and one unresolved import: an error the answer carries.
        let tree = |io: &Io, at: Checkout| {
            write_in(io, at, "Cargo.toml", MANIFEST);
            write_in(io, at, "src/lib.rs", "mod a;\nmod b;\npub fn f() -> u8 {\n    a::g()\n}\nuse crate::nope::Thing;\n");
            write_in(io, at, "src/a.rs", "pub fn g() -> u8 { 1 }\n");
            write_in(io, at, "src/b.rs", "pub fn h() -> u8 { 2 }\n");
        };
        let at = |io: &Io, checkout: Checkout| {
            let opts = || {
                let mut opts = engine_check_tests::opts(io, 1, false);
                opts.place.checkout = checkout.dir;
                opts
            };
            check_in::<fix::Atomic>(io, checkout, &opts, View::Person, None)
        };
        let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        tree(&io, ONE);
        tree(&io, TWO);
        let one = at(&io, ONE);
        assert!(one.errors > 0, "the fixture's unresolved import is found, or the comparison proves nothing:\n{}", one.profile);
        assert!(one.engine().entered > 0, "the first worktree's cold check enters its tasks:\n{}", one.profile);
        let two = at(&io, TWO);
        assert_eq!(two.engine().entered, 0, "the second worktree entered tasks the first had run:\n{}\n--- the first's:\n{}", two.profile, one.profile);
        assert_eq!((two.errors, two.status, &two.ids), (one.errors, one.status, &one.ids), "the second worktree's answer is the first's");
        let fresh_io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        tree(&fresh_io, TWO);
        let fresh = at(&fresh_io, TWO);
        assert_eq!((two.errors, two.status, &two.ids), (fresh.errors, fresh.status, &fresh.ids), "the second worktree's answer is a fresh home's");
        write_in(&io, TWO, "src/b.rs", "pub fn h() -> u8 { 3 }\n");
        let edited = at(&io, TWO);
        assert_eq!(
            (edited.entered(blaze_engine::Stage::Bodies), edited.entered(blaze_engine::Stage::Names), edited.errors),
            (2, 0, one.errors),
            "a body edit in the second worktree enters that body alone, in its 2 units' rows (D191: \"Every unit that holds a body checks it; the first holder in rank keeps the body's plain name (the base), each other holder's row is the name at its view\": the library and its test build):\n{}",
            edited.profile
        );
        let again = at(&io, ONE);
        assert!(again.stood(), "the first worktree after the second's edit stands:\n{}", again.profile);
        assert_eq!((again.errors, &again.ids), (one.errors, &one.ids), "the first worktree's answer moved");
        let repeat = at(&io, TWO);
        assert!(repeat.stood(), "the second worktree's repeat stands:\n{}", repeat.profile);
    }

    /// A crate root and [`MODULES`] modules of 100 functions each (about 200 KiB of outline
    /// work a file, 8 MiB together), and `big.rs` with `big` functions.
    fn workspace(big: usize) -> Io {
        let io = Io::simulated(SimWorld::new(7, Limits::USUAL));
        let mut lib = std::string::String::from("mod big;\n");
        for m in 0..MODULES {
            writeln!(lib, "mod m{m};").expect("a string takes text");
            write(&io, &format!("src/m{m}.rs"), &functions(100));
        }
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", &lib);
        write(&io, "src/big.rs", &functions(big));
        io
    }

    /// The fixture shelf's cfg row for this machine's triple, as the real cut writes one
    /// (scripts/src/bin/toolchain_cut.rs `target_desc`: rustc's printed cfgs plus the target's
    /// `panic="<strategy>"`, sorted): blaze-world `panic::Cuts::read` refuses a row without the
    /// `panic` atom. The one row every blaze-cli test shelf is cut with.
    pub(crate) const SHELF_CFG: &[(&str, Option<&str>)] = &[("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)];

    /// blaze-world's fixture toolchain, cut for this machine's triple, written on the shelf of
    /// the home `/h` (as `main` would be given `HOME=/h`, started in `/`): its id.
    fn shelf(io: &Io) -> blaze_toolchain::ToolchainId {
        install_shelf(io, blaze_world::fixture::shelf(
            graph::TRIPLE,
            blaze_world::fixture::STD,
            SHELF_CFG,
            blaze_own::testing::heap().alloc(),
        ))
    }

    fn lang_shelf(io: &Io) -> blaze_toolchain::ToolchainId {
        install_shelf(io, blaze_world::fixture::shelf_with_langs(graph::TRIPLE, blaze_world::fixture::STD, SHELF_CFG, blaze_own::testing::heap().alloc()))
    }

    fn install_shelf(io: &Io, (id, files): (blaze_toolchain::ToolchainId, std::vec::Vec<(std::string::String, std::vec::Vec<u8>)>)) -> blaze_toolchain::ToolchainId {
        for (name, bytes) in files {
            let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
            let path = Path::new(&format!("h/{}/{name}", toolchain::SHELF)).expect("a path");
            io.need_fs().expect("files").root().publish(&cx, &path, Content::bytes(&bytes), Durable::No).expect("write");
        }
        id
    }

    /// `blaze check` on the checkout `ws` of the home `/h`, as a person's terminal-less run
    /// draws it: the engine's check (engine_check.rs), one worker, from the stored answer.
    fn check(io: &Io) -> Checked {
        check_view::<fix::Atomic>(io, View::Person, None)
    }

    /// [`check`] in `view`, with `--fix` when `fix` gives its selectors, the fixed files written
    /// through `W`.
    fn check_view<W: fix::Writer + Default>(io: &Io, view: View, fix: Option<&[&str]>) -> Checked {
        check_opts::<W>(io, &|| engine_check_tests::opts(io, 1, false), view, fix)
    }

    /// [`check_view`] with the request's options made by `opts` (engine_check_tests.rs `opts`,
    /// one field changed by a test): called once a check, twice under `--fix`, as
    /// engine_check.rs `serve` makes them through its `Edge::opts`.
    fn check_opts<W: fix::Writer + Default>(io: &Io, opts: &dyn Fn() -> engine_check::Opts<'static>, view: View, fix: Option<&[&str]>) -> Checked {
        check_in::<W>(io, WS, opts, view, fix)
    }

    /// A checkout of the simulated machine: its folder under `/` and the root its paths are
    /// shown under.
    #[derive(Clone, Copy)]
    struct Checkout {
        dir: &'static str,
        shown: &'static str,
    }

    /// The checkout every test but the worktree ones checks.
    const WS: Checkout = Checkout { dir: "ws", shown: "/ws" };

    /// [`check_opts`] on the checkout `at` (its `opts` naming the same checkout).
    fn check_in<W: fix::Writer + Default>(io: &Io, at: Checkout, opts: &dyn Fn() -> engine_check::Opts<'static>, view: View, fix: Option<&[&str]>) -> Checked {
        check_drawn::<W>(io, at, opts, view, fix, false)
    }

    /// [`check_view`] with `--each` (every consequence drawn one by one: print.rs `Shown::each`).
    fn check_each(io: &Io, view: View) -> Checked {
        check_drawn::<fix::Atomic>(io, WS, &|| engine_check_tests::opts(io, 1, false), view, None, true)
    }

    /// [`check_in`], with `--each` when `each`, as engine_check.rs `serve` sets it from the flag.
    fn check_drawn<W: fix::Writer + Default>(io: &Io, at: Checkout, opts: &dyn Fn() -> engine_check::Opts<'static>, view: View, fix: Option<&[&str]>, each: bool) -> Checked {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new(at.dir).expect("a path")).expect("open");
        let (out, err) = (io.need_out().expect("out"), io.need_err().expect("err"));
        // Boxed in a call of its own (engine_check_tests.rs `boxed`): by value the 143 KiB meter
        // sat in this frame under the whole check.
        let mut phases = crate::tests::engine_check_tests::boxed(|| Phases::new(io.need_clock().expect("a clock")));
        let mut shown = print::Shown::new(blaze_report::frame::Caps::LINES, view, at.shown, frame);
        shown.each = each;
        let fs = io.need_fs().expect("files");
        let host = io.need_host().expect("host");
        let mut rng = io.need_rng().expect("rng");
        let args = io.args();
        let net = io.net();
        let mut ask = |mut shown| engine_check::check(&cx, &fs, &host, &mut rng, args.as_ref(), net.as_ref(), &root, opts(), &mut shown, &mut phases, &out, &err).map(|checked| (checked, shown));
        let (checked, shown) = match fix {
            None => match ask(shown) {
                Ok(answered) => answered,
                Err(error) => panic!("the check answers: {error:?}"),
            },
            Some(selectors) => match fix_then_check::<W, engine_check::Checked>(&cx, &root, selectors, (blaze_report::frame::Caps::LINES, view, at.shown), frame, &out, &mut ask) {
                Ok(Fixed::Checked(checked, shown)) => (checked, shown),
                // As `serve` answers a refusal: status 1, nothing written, no second check.
                Ok(Fixed::Refused) => {
                    return Checked {
                        status: Some(Status::FAILED.0),
                        errors: 0,
                        failures: 0,
                        refused: true,
                        ids: std::vec::Vec::new(),
                        words: std::vec::Vec::new(),
                        profile: std::string::String::new(),
                        engine: None,
                    };
                }
                Err(error) => panic!("check --fix answers: {error:?}"),
            },
        };
        Checked {
            status: Some(checked.status.0),
            // The errors as the closing line counts them: a note (a stage that did not run, its
            // why) is listed but is no error.
            errors: shown.counts.errors,
            failures: shown.counts.failures,
            refused: false,
            ids: shown.listed.iter().map(|l| (l.code().to_owned(), l.id.as_str().to_owned())).collect(),
            words: shown.listed.iter().map(|l| std::string::String::from_utf8_lossy(l.words).into_owned()).collect(),
            profile: engine_check_tests::profile_in(io, at.dir),
            engine: Some(checked),
        }
    }

    /// A module file looked for and not found is an absence the crate's names read: creating
    /// it reruns the crate, and the error the missing file made is gone. Control: a names
    /// record that lists no absence keeps standing, and the error with it.
    #[test]
    fn creating_a_missing_module_file_clears_its_error() {
        let io = Io::simulated(SimWorld::new(5, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "mod x;\npub use x::f;\n");
        let missing = check(&io);
        assert!(missing.errors > 0, "a missing module file is an error:\n{}", missing.profile);
        write(&io, "src/x.rs", "pub fn f() {}\n");
        let created = check(&io);
        assert_eq!(created.failures, 0, "{}", created.profile);
        assert_eq!(created.errors, 0, "the created file clears the error: findings {:?} {:?}\n{}", created.ids, created.words, created.profile);
        // Nor a note: a fresh home on these files checks the bodies against the unit graph (the
        // members' own lock), so the edited home must too (rule 26), never say it has no graph.
        assert!(created.words.is_empty(), "the edited home lists what a fresh one does not: {:?}\n{}", created.words, created.profile);
    }

    /// An answer with errors is certified: a task's typed failure is kept with what it read, so
    /// the repeat stands on its certificate with the same errors, and fixing the cause asks
    /// again and clears them. Here member `a`'s root is not UTF-8, so it is an error at that
    /// file, and `b` depends on it: `b`'s key holds none of `a`'s text, so only its read of `a`
    /// asks it again. CONTROL: the fixed tree checked in a fresh home says the same as the
    /// edited home (rule 26), so a failure that outlived its input is caught as a difference.
    #[test]
    fn an_answer_with_errors_is_certified_and_asked_again_when_its_input_moves() {
        let tree = |io: &Io| {
            write(io, "Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\nresolver = \"2\"\n");
            write(io, "a/Cargo.toml", "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
            write(io, "b/Cargo.toml", "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\na = { path = \"../a\" }\n");
            write(io, "b/src/lib.rs", "pub fn h() -> u8 {\n    a::f()\n}\n");
        };
        let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        tree(&io);
        {
            let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("ws").expect("a path")).expect("open");
            root.publish(&cx, &Path::new("a/src/lib.rs").expect("a path"), Content::bytes(b"pub fn f() -> u8 {\n    1\n}\n// \xff\xfe\n"), Durable::No).expect("write");
        }
        let first = check(&io);
        assert!(first.errors > 0, "a module file that is not UTF-8 is no error:\n{}", first.profile);
        let repeat = check(&io);
        assert!(repeat.stood() && (repeat.errors, repeat.failures) == (first.errors, first.failures), "the repeat: {} errors {} failures (first {} {}):\n{}", repeat.errors, repeat.failures, first.errors, first.failures, repeat.profile);
        write(&io, "a/src/lib.rs", "pub fn f() -> u8 {\n    1\n}\n");
        let fixed = check(&io);
        assert_eq!((fixed.errors, fixed.failures), (0, 0), "after the fix:\n{}", fixed.profile);
        let fresh_io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        tree(&fresh_io);
        write(&fresh_io, "a/src/lib.rs", "pub fn f() -> u8 {\n    1\n}\n");
        let fresh = check(&fresh_io);
        assert_eq!((fixed.status, &fixed.words), (fresh.status, &fresh.words), "the fixed home answers as a fresh one");
    }

    /// The findings lines of the last command: what it printed since `before` bytes of stdout.
    fn findings_since(io: &Io, before: usize) -> std::vec::Vec<std::string::String> {
        let out = stdout(io);
        let mut lines: std::vec::Vec<std::string::String> = out[before..].lines().filter(|line| line.contains("error[") || line.contains("warning[")).map(std::string::String::from).collect();
        lines.sort_unstable();
        lines
    }

    /// One step of [`edits_answer_as_a_fresh_home`]: an edit the tape draws, on the model `files`
    /// (path, text) and on the home's checkout.
    fn edit_step(tape: &blaze_sim::Tape, io: &Io, files: &mut std::vec::Vec<(&'static str, std::string::String)>) -> Result<(), blaze_sim::Broke> {
        let harness = |what: &str| blaze_sim::Broke::Harness(std::string::String::from(what));
        let cx = io.cx(BUDGET, TASK_FRAME).map_err(|_| harness("a root context"))?;
        let root = io.need_fs().map_err(|_| harness("files"))?.open_dir(&cx, &Path::new("ws").map_err(|_| harness("a path"))?).map_err(|_| harness("open"))?;
        let put = |files: &mut std::vec::Vec<(&'static str, std::string::String)>, path: &'static str, text: std::string::String| -> Result<(), blaze_sim::Broke> {
            root.publish(&cx, &Path::new(path).map_err(|_| harness("a path"))?, Content::bytes(text.as_bytes()), Durable::No).map_err(|_| harness("a write"))?;
            files.retain(|(p, _)| *p != path);
            files.push((path, text));
            Ok(())
        };
        let remove = |files: &mut std::vec::Vec<(&'static str, std::string::String)>, path: &'static str| -> Result<(), blaze_sim::Broke> {
            if files.iter().any(|(p, _)| *p == path) {
                root.remove(&cx, &Path::new(path).map_err(|_| harness("a path"))?, Durable::No).map_err(|_| harness("a remove"))?;
                files.retain(|(p, _)| *p != path);
            }
            Ok(())
        };
        let name = if tape.coin("f or g") { "f" } else { "g" };
        let text_of = |files: &std::vec::Vec<(&'static str, std::string::String)>, path: &str| files.iter().find(|(p, _)| *p == path).map(|(_, t)| t.clone());
        // Debt: a module at both places is kept out (drive.md: the home and a fresh
        // home answer it differently, tape '0 1 0 2' before this guard).
        match tape.below(8, "an edit") {
            0 => {
                remove(files, "src/x/mod.rs")?;
                put(files, "src/x.rs", format!("pub fn {name}() {{}}\n"))?;
            }
            1 => remove(files, "src/x.rs")?,
            2 => {
                remove(files, "src/x.rs")?;
                put(files, "src/x/mod.rs", format!("pub fn {name}() {{}}\n"))?;
            }
            3 => remove(files, "src/x/mod.rs")?,
            // A rename: `x.rs` moves to `x/mod.rs`.
            4 => {
                if let Some(text) = text_of(files, "src/x.rs") {
                    remove(files, "src/x.rs")?;
                    put(files, "src/x/mod.rs", text)?;
                }
            }
            // A touch: the same text written again.
            5 => {
                let text = text_of(files, "src/lib.rs").ok_or_else(|| harness("lib.rs in the model"))?;
                put(files, "src/lib.rs", text)?;
            }
            6 => put(files, "src/lib.rs", format!("mod x;\npub use x::{name};\n"))?,
            7.. => {}
        }
        Ok(())
    }

    /// After every edit (a module file created, deleted, created at `x/mod.rs` instead, renamed,
    /// touched without change, its user edited, all within the clock's same tick), `check`
    /// answers as a fresh home on the same tree does (rule 26: a restore equals a fresh build),
    /// and an unchanged repeat runs no task.
    fn edits_answer_as_a_fresh_home(tape: &blaze_sim::Tape) -> Result<(), blaze_sim::Broke> {
        let io = Io::simulated(SimWorld::new(tape.next_u64("sim seed"), Limits::USUAL));
        let mut files: std::vec::Vec<(&'static str, std::string::String)> = std::vec::Vec::new();
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "mod x;\npub use x::f;\n");
        files.push(("Cargo.toml", std::string::String::from(MANIFEST)));
        files.push(("src/lib.rs", std::string::String::from("mod x;\npub use x::f;\n")));
        let ask_now = |io: &Io| -> Result<(Checked, std::vec::Vec<std::string::String>), blaze_sim::Broke> {
            let before = stdout(io).len();
            let checked = check(io);
            let lines = findings_since(io, before);
            Ok((checked, lines))
        };
        ask_now(&io)?;
        for step in 0..tape.range(1..6, "steps") {
            edit_step(tape, &io, &mut files)?;
            let (home, home_lines) = ask_now(&io)?;
            let fresh_io = Io::simulated(SimWorld::new(3, Limits::USUAL));
            for (path, text) in files.iter() {
                write(&fresh_io, path, text);
            }
            let (fresh, fresh_lines) = ask_now(&fresh_io)?;
            // Every finding's words too, notes included: `errors` counts no note, and a note one
            // home gives and a fresh one does not is the same history dependence (rule 26).
            if (home.errors, home.status, &home_lines, &home.words) != (fresh.errors, fresh.status, &fresh_lines, &fresh.words) {
                let tree: std::vec::Vec<&str> = files.iter().map(|(p, _)| *p).collect();
                return Err(blaze_sim::Broke::Oracle(format!(
                    "differs from a fresh home at step {step} on {tree:?}: fresh {:?} {:?} {:?} {fresh_lines:?}, home {:?} {:?} {:?} {home_lines:?}; the files {files:?}\nFRESH\n{}\nHOME\n{}",
                    fresh.errors, fresh.status, fresh.words, home.errors, home.status, home.words, fresh.profile, home.profile
                )));
            }
            let (again, _) = ask_now(&io)?;
            if !again.stood() {
                return Err(blaze_sim::Broke::Oracle(format!("an unchanged repeat entered {} tasks at step {step}:\n{}", again.engine().entered, again.profile)));
            }
        }
        Ok(())
    }

    /// On the engine's check since 2026-11-19. The two controls of the old checker planted its
    /// own bugs (blaze-drive `Plant::ForgetAbsentReaders`, `Plant::HintAbsentReads`) and went
    /// with it; the oracle's own control is [`the_fresh_home_oracle_sees_a_missing_file`].
    #[test]
    fn edits_of_module_files_answer_as_a_fresh_home() {
        blaze_sim::check(blaze_sim::Config::cases(40), edits_answer_as_a_fresh_home);
    }

    /// The control of the oracle above (rule 23): a home whose module file is gone answers
    /// otherwise than a fresh home on the tree WITH the file, by the words the oracle compares.
    #[test]
    fn the_fresh_home_oracle_sees_a_missing_file() {
        let home = Io::simulated(SimWorld::new(4, Limits::USUAL));
        write(&home, "Cargo.toml", MANIFEST);
        write(&home, "src/lib.rs", "mod x;\npub use x::f;\n");
        let missing = check(&home);
        let fresh = Io::simulated(SimWorld::new(3, Limits::USUAL));
        write(&fresh, "Cargo.toml", MANIFEST);
        write(&fresh, "src/lib.rs", "mod x;\npub use x::f;\n");
        write(&fresh, "src/x.rs", "pub fn f() {}\n");
        let whole = check(&fresh);
        assert_ne!((missing.errors, &missing.words), (whole.errors, &whole.words), "the oracle's comparison sees a missing module file");
    }

    /// A missing module file is one finding at its `mod` line, naming both places; the rest of
    /// the crate is still checked (the request answers, nothing fails).
    #[test]
    fn a_missing_module_file_is_one_finding_at_its_mod_line() {
        let io = Io::simulated(SimWorld::new(5, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() {}\nmod x;\n");
        let missing = check(&io);
        assert_eq!(missing.failures, 0, "{}", missing.profile);
        assert_eq!((missing.errors, missing.status), (1, Some(1)), "{}", missing.profile);
        let out = stdout(&io);
        assert!(out.contains("src/x.rs") && out.contains("src/x/mod.rs") && out.contains("lib.rs:2"), "{out}");
    }

    /// A syntax error inside a body is one error at its line and column, from the body's own
    /// `BodyCheck` task; the item-level outline does not say it again.
    #[test]
    fn a_syntax_error_inside_a_body_is_one_error_at_its_line() {
        let io = Io::simulated(SimWorld::new(7, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u8 { 1 }\npub fn g() {\n    let x = ;\n}\n");
        let broken = check(&io);
        assert_eq!(broken.failures, 0, "{}", broken.profile);
        assert_eq!((broken.errors, broken.status), (1, Some(1)), "stdout {:?}", stdout(&io));
        let out = stdout(&io);
        assert!(out.contains("lib.rs:3:12"), "{out}");
    }

    /// A `use` of nothing in the project's own crate is one error at the failing segment's
    /// line and column, exit 1; its record holds the place relative to the `use` item, so a body
    /// edit above it moves the printed line with the file; the import fixed,
    /// no error is left.
    #[test]
    fn a_bad_import_is_one_error_at_its_segment() {
        let io = Io::simulated(SimWorld::new(9, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u8 { 1 }\nuse crate::nope::Thing;\n");
        let bad = check(&io);
        assert_eq!(bad.failures, 0, "{}", bad.profile);
        let out = stdout(&io);
        assert_eq!((bad.errors, bad.status), (1, Some(1)), "{out}\n{}", bad.profile);
        assert!(out.contains("lib.rs:2:12: error[unresolved]: no `nope` in `crate`"), "{out}");
        let seen = out.len();
        write(&io, "src/lib.rs", "pub fn f() -> u8 {\n    1\n}\nuse crate::nope::Thing;\n");
        let moved = check(&io);
        let out = stdout(&io);
        assert_eq!((moved.errors, moved.status), (1, Some(1)), "{out}\n{}", moved.profile);
        assert!(out[seen..].contains("lib.rs:4:12: error[unresolved]: no `nope` in `crate`"), "{}", &out[seen..]);
        write(&io, "src/lib.rs", "pub fn f() -> u8 {\n    1\n}\nmod nope { pub struct Thing; }\nuse crate::nope::Thing;\n");
        let fixed = check(&io);
        assert_eq!((fixed.errors, fixed.status), (0, Some(0)), "{}", &stdout(&io)[seen..]);
    }

    /// One task per body, keyed by its item's text: an edit inside one body checks that body
    /// alone, while the other stands. CONTROL: the first check entered both.
    #[test]
    fn an_edit_of_one_body_reparses_that_body_alone() {
        let io = Io::simulated(SimWorld::new(8, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u8 { 1 }\npub fn g() -> u8 { 2 }\n");
        let first = check(&io);
        assert!(first.status == Some(0) && first.entered(blaze_engine::Stage::Bodies) >= 2, "{}", first.profile);
        write(&io, "src/lib.rs", "pub fn f() -> u8 { 1 }\npub fn g() -> u8 { 3 }\n");
        let edited = check(&io);
        assert_eq!((edited.status, edited.entered(blaze_engine::Stage::Bodies)), (Some(0), 2), "one body, in its 2 units' rows (D191: \"every holder checks\": the library's and its test build's)\n{}", edited.profile);
    }

    /// A body's types are checked in its own task over the crates' records. `fn f() -> u32 {
    /// "x" }` is one `types` error (the Reference, "Function body": the block's type must be
    /// the declared return type), `g` beside it clean; the repeat stands on its certificate with
    /// the error; a signature edit of `g` in the same file re-checks `g`'s body alone (its key
    /// is its item's text; `f` reads no head of `g`, D114). CONTROL: the repeat entered no body,
    /// so the edit's one is the edit's.
    /// Prints `body types: cold 1 error, repeat entered 0, signature edit entered 1`.
    #[test]
    fn a_body_type_error_is_found_over_records_and_kept() {
        let io = Io::simulated(SimWorld::new(8, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u32 { \"x\" }\npub fn g() -> u32 { 1 }\n");
        let cold = check(&io);
        let out = stdout(&io);
        assert_eq!((cold.errors, cold.status), (1, Some(1)), "{out}\n{}", cold.profile);
        assert!(cold.ids.iter().any(|(code, _)| code == "types"), "{:?}\n{out}", cold.ids);
        let repeat = check(&io);
        assert!(repeat.errors == 1 && repeat.stood(), "{}", repeat.profile);
        write(&io, "src/lib.rs", "pub fn f() -> u32 { \"x\" }\npub fn g() -> u64 { 1 }\n");
        let edited = check(&io);
        let bodies = edited.entered(blaze_engine::Stage::Bodies);
        assert_eq!(bodies, 2, "one body, in its 2 units' rows (D191: \"every holder checks\": the library's and its test build's)\n{}", edited.profile);
        std::println!("body types: cold {} error, repeat entered {}, signature edit entered {bodies}", cold.errors, repeat.engine().entered);
    }

    /// [`engine_check_tests::opts`] with the producers' table planted: `row`'s producer is
    /// `older`'s bytes, as a blaze built from other code for that kind would be (D105).
    fn planted(io: &Io, row: Option<(blaze_ids::producer::Row, &'static str)>) -> engine_check::Opts<'static> {
        let mut opts = engine_check_tests::opts(io, 1, false);
        let producers = match row {
            Some((row, older)) => blaze_ids::producer::Producers::for_tests(b"test").planted_for_tests(row, older.as_bytes()),
            None => blaze_ids::producer::Producers::for_tests(b"test"),
        };
        opts.tools = engine_store::tools(&home::tools(&producers, lints::Lints::NONE.rules));
        opts
    }

    /// A body's record made by an older body checker is never read after a checker fix
    /// (`Row::BodyChecker` of the producers' table, in the tool, D105): the same text, checked by
    /// the older producer and then by today's, enters every body again; today's twice enters
    /// none. Without the producer in the key the second check enters none and the older answer
    /// is served.
    #[test]
    fn a_body_record_of_an_older_checker_is_made_again() {
        let io = Io::simulated(SimWorld::new(9, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u32 { \"x\" }\npub fn g() -> u32 { 1 }\n");
        let older = check_opts::<fix::Atomic>(&io, &|| planted(&io, Some((blaze_ids::producer::Row::BodyChecker, "an older body checker"))), View::Person, None);
        let first = older.entered(blaze_engine::Stage::Bodies);
        assert!(first >= 2, "{}", older.profile);
        let today = check_opts::<fix::Atomic>(&io, &|| planted(&io, None), View::Person, None);
        assert!(today.entered(blaze_engine::Stage::Bodies) >= 2, "an older checker's body records were read\n{}", today.profile);
        let again = check_opts::<fix::Atomic>(&io, &|| planted(&io, None), View::Person, None);
        assert_eq!(again.entered(blaze_engine::Stage::Bodies), 0, "{}", again.profile);
    }

    /// Each kind's key holds its own producer (D105, home.rs `tools`): a names solver built from
    /// other code enters the names again and leaves every body record standing (its key holds
    /// the body checker's row, which did not move, and the scopes it read came out the same).
    /// The control (rule 23): the body checker's row moved instead enters every body again.
    #[test]
    fn a_moved_names_producer_leaves_body_records_standing() {
        let io = Io::simulated(SimWorld::new(9, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u32 { \"x\" }\npub fn g() -> u32 { 1 }\n");
        let today = check_opts::<fix::Atomic>(&io, &|| planted(&io, None), View::Person, None);
        assert!(today.entered(blaze_engine::Stage::Bodies) >= 2, "{}", today.profile);
        let by_names = check_opts::<fix::Atomic>(&io, &|| planted(&io, Some((blaze_ids::producer::Row::Names, "an older names solver"))), View::Person, None);
        let scopes = by_names.entered(blaze_engine::Stage::Names);
        assert!(scopes > 0, "a moved names solver entered no names again\n{}", by_names.profile);
        assert_eq!(by_names.entered(blaze_engine::Stage::Bodies), 0, "a moved names solver entered bodies again\n{}", by_names.profile);
        let by_checker = check_opts::<fix::Atomic>(&io, &|| planted(&io, Some((blaze_ids::producer::Row::BodyChecker, "an older body checker"))), View::Person, None);
        let bodies = by_checker.entered(blaze_engine::Stage::Bodies);
        assert!(bodies >= 2, "the control: a moved body checker\n{}", by_checker.profile);
        std::println!("producers: a moved names solver entered {scopes} names and 0 bodies; a moved checker entered {bodies} bodies");
    }

    /// THE TOOLS (engine_answer.rs): the checkout's answer is one whichever blaze wrote it, so
    /// after ONE kind's producer moved (the body checker's, `Kind::BodyCheck` alone, home.rs
    /// `tools`) the phase path over the stored answer enters exactly that kind's tasks: every
    /// body, and nothing their answers did not move (their answers are the same bytes: no names,
    /// no heads, no outline, no unit, no script, no lint). The certificate does not stand on an
    /// answer of other tools. CONTROL (rule 23): with the root keyed by the tools again
    /// (`RootPlant::PerTools`, as BEL6 named it), the same check starts from no answer and
    /// enters everything: a whole check per new blaze (tempo, before 2026-11-21).
    #[test]
    fn a_moved_body_checker_enters_its_bodies_alone() {
        use blaze_engine::Stage;
        let fixture = || {
            let io = Io::simulated(SimWorld::new(9, Limits::USUAL));
            write(&io, "Cargo.toml", MANIFEST);
            write(&io, "src/lib.rs", "pub fn f() -> u32 { \"x\" }\npub fn g() -> u32 { 1 }\n");
            io
        };
        let older = |io: &Io| planted(io, Some((blaze_ids::producer::Row::BodyChecker, "an older body checker")));
        let io = fixture();
        let today = check_opts::<fix::Atomic>(&io, &|| planted(&io, None), View::Person, None);
        assert!(today.entered(Stage::Bodies) >= 2 && today.entered(Stage::Names) > 0, "{}", today.profile);
        let moved = check_opts::<fix::Atomic>(&io, &|| older(&io), View::Person, None);
        assert!(moved.engine().from_last && !moved.engine().certified, "THE TOOLS: the stored answer is read under other tools, never as the certificate\n{}", moved.profile);
        let bodies = moved.entered(Stage::Bodies);
        assert!(bodies >= 2, "every body's key moved with its checker\n{}", moved.profile);
        for stage in Stage::ALL.iter().filter(|stage| **stage != Stage::Bodies) {
            assert_eq!(moved.entered(*stage), 0, "{stage:?}: only the moved kind's tasks enter (names and heads 0)\n{}", moved.profile);
        }
        assert_eq!((moved.errors, moved.status), (today.errors, today.status), "the answer is today's");
        let control_io = fixture();
        let _ = check_opts::<fix::Atomic>(&control_io, &|| planted(&control_io, None), View::Person, None);
        crate::engine_answer::ROOT_PLANT.with(|cell| cell.set(crate::engine_answer::RootPlant::PerTools));
        let control = check_opts::<fix::Atomic>(&control_io, &|| older(&control_io), View::Person, None);
        crate::engine_answer::ROOT_PLANT.with(|cell| cell.set(crate::engine_answer::RootPlant::None));
        assert!(!control.engine().from_last, "CONTROL: the root keyed by the tools starts from no answer\n{}", control.profile);
        assert!(control.entered(Stage::Names) > 0 && control.entered(Stage::Bodies) >= 2, "CONTROL: it enters everything, names too\n{}", control.profile);
        std::println!("tools: a moved body checker entered {bodies} bodies and 0 else; the root keyed by the tools entered {} names, {} bodies", control.entered(Stage::Names), control.entered(Stage::Bodies));
    }

    /// What the simulated host's standard output holds.
    fn stdout(io: &Io) -> std::string::String {
        let out = io.script(|host| host.out.clone()).expect("a simulated host");
        std::string::String::from_utf8(out).expect("UTF-8")
    }

    /// `check` of a clean project says `incomplete`, names what it did and did not check, and
    /// exits 3; an item-level syntax error exits 1 with the error; `blaze explain 3` says what
    /// "incomplete" means.
    #[test]
    fn a_clean_check_says_incomplete_and_exits_3() {
        let io = Io::simulated(SimWorld::new(6, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u8 { 1 }\n");
        let clean = check(&io);
        assert_eq!(clean.status, Some(0), "{}", clean.profile);
        let out = stdout(&io);
        assert!(!out.contains("NOT checked: borrows"), "{out}");
        assert!(!out.contains("incomplete"), "{out}");
        let io = Io::simulated(SimWorld::new(6, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "pub fn f() -> u8 { 1 }\nfn fn\n");
        let broken = check(&io);
        assert!(broken.status == Some(1) && broken.errors >= 1, "status {:?}, {} errors", broken.status, broken.errors);
        assert!(stdout(&io).contains("error"), "{}", stdout(&io));
        let io = Io::simulated(SimWorld::new(6, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let said = explain(&cx, Some("3"), &io.need_out().expect("out")).expect("explain 3");
        assert_eq!(said.0, 0);
        assert!(stdout(&io).starts_with("exit status 3: check: incomplete"), "{}", stdout(&io));
    }

    // A clean `blaze run` saying nothing of its own on either stream is tests/run_output.rs
    // `a_clean_run_prints_only_its_program`: the program runs by the launcher in its own
    // process (own_process.rs), which a simulated host under `cargo test` has not beside it.
    // `run` of a library answering `NoBinary` by the package's name is run_package.rs's own
    // test (`picked(&lib, ..)`) and tests/engine_start.rs's process case.

    /// The store keeps every request's records: after twelve edits, each its own answer, every
    /// record still answers (a repeat stands with no task entered, and an undo to the first
    /// tree is a fresh run's answer). CONTROL: each edit entered at least one task.
    #[test]
    fn records_outlive_the_packs_merge() {
        let io = workspace(10);
        let cold = check(&io);
        assert_eq!(cold.failures, 0, "{}", cold.profile);
        for edit in 0..12 {
            write(&io, "src/m3.rs", &format!("{}fn more{edit}() {{}}\n", functions(100)));
            let edited = check(&io);
            assert!(edited.failures == 0 && edited.engine().entered >= 1, "edit {edit}: {} entered\n{}", edited.engine().entered, edited.profile);
        }
        let again = check(&io);
        assert!(again.stood(), "a repeat after the edits:\n{}", again.profile);
        write(&io, "src/m3.rs", &functions(100));
        let undone = check(&io);
        assert!(undone.failures == 0 && (undone.status, &undone.words) == (cold.status, &cold.words), "the undo answers as the cold tree did:\n{}", undone.profile);
    }

    /// An undo back to a checked tree answers as the cold check did, and the next request (a
    /// manifest edit, which re-makes the units that list the crate root) finds each file a part
    /// names. The old checker's leaf table lost the undone file there and stopped with `NoFile`
    /// (tempo, 2026-11-16). CONTROL: the edit between them entered a task.
    #[test]
    fn an_undo_keeps_every_file_for_the_next_edit() {
        let io = workspace(10);
        let cold = check(&io);
        write(&io, "src/m3.rs", &format!("{}fn more() {{}}\n", functions(100)));
        let edited = check(&io);
        assert!(edited.engine().entered >= 1, "{}", edited.profile);
        write(&io, "src/m3.rs", &functions(100));
        let undone = check(&io);
        assert_eq!((undone.status, &undone.words), (cold.status, &cold.words), "the undo:\n{}", undone.profile);
        write(&io, "Cargo.toml", &format!("{MANIFEST}\n[dependencies]\nfar = \"1\"\n"));
        let after = check(&io);
        assert!(after.failures == 0 && !stdout(&io).contains("NoFile"), "{}", after.profile);
    }

    /// A body edit enters no crate's names: what name resolution reads of each entry is its
    /// name, visibility, attributes and form, never a body; nor does a parameter added to a
    /// function ("an edit to a parameter's, a field's or a return type [..] leaves a file's
    /// surface equal and its crate's names are not solved again"). A new item enters the names
    /// again. CONTROL: the new item's check entered names, so the zeroes are the edits'.
    #[test]
    fn a_body_edit_reruns_no_surface_and_a_signature_edit_one() {
        let io = workspace(10);
        let first = check(&io);
        assert_eq!(first.failures, 0, "{}", first.profile);
        write(&io, "src/m3.rs", &functions(100).replace("fn f00003() {}", "fn f00003() { let _x = 1; }"));
        let body = check(&io);
        assert_eq!(body.failures, 0, "{}", body.profile);
        assert_eq!((body.entered(blaze_engine::Stage::Names), body.entered(blaze_engine::Stage::Bodies)), (0, 2), "a body edit enters that one body, in its 2 units' rows (D191: \"every holder checks\"), and no names:\n{}", body.profile);
        write(&io, "src/m3.rs", &functions(100).replace("fn f00003() {}", "fn f00003(_x: u8) { let _x = 1; }"));
        let signature = check(&io);
        assert_eq!(signature.entered(blaze_engine::Stage::Names), 0, "a parameter edit enters no names:\n{}", signature.profile);
        let added = functions(100).replace("fn f00003() {}", "fn f00003(_x: u8) { let _x = 1; }") + "pub fn added() {}\n";
        write(&io, "src/m3.rs", &added);
        let item = check(&io);
        assert!(item.entered(blaze_engine::Stage::Names) > 0, "a new item enters its crate's names:\n{}", item.profile);
    }

    /// The project's own BINARY reruns its names after a signature edit (the stale answer of
    /// 2026-11-16: blaze-world's `held` kept only libraries and proc macros, so a binary had no
    /// `CrateScope` and an added `pub fn` was never seen). Cold: every crate's names (the
    /// fixture toolchain's and the binary's); a body edit: none; an added `pub fn`: the
    /// binary's and its test unit's, no other crate's (1 until 2026-11-16, when `check` took
    /// the test targets: blaze-unit-graph's `TestBin` is the same file as a crate of its own;
    /// owed: `test` as a variable of one crate's condition, drive.md "One check covers every
    /// configuration", which makes it 1 again). Control: `held` put back to libraries makes
    /// the third count 0.
    #[test]
    fn a_signature_edit_in_a_binary_reruns_its_names() {
        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        write(&io, "Cargo.toml", "[package]\nname = \"hello\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
        write(&io, "src/main.rs", "fn main() {}\n");
        let cold = check(&io);
        assert_eq!(cold.failures, 0, "{}", cold.profile);
        let names = cold.entered(blaze_engine::Stage::Names);
        assert!(names > 1, "cold resolves the toolchain's crates and the binary: {names}");
        write(&io, "src/main.rs", "fn main() { let _x = 1; }\n");
        let body = check(&io);
        assert_eq!(body.entered(blaze_engine::Stage::Names), 0, "a body edit resolves no crate's names\n{}", body.profile);
        write(&io, "src/main.rs", "fn main() { let _x = 1; }\npub fn extra(_x: u8) {}\n");
        let signature = check(&io);
        let again = signature.entered(blaze_engine::Stage::Names);
        assert!(again > 0 && again < names, "an added `pub fn` reruns the binary's names (and its test unit's), not every crate's: {again} of {names}\n{}", signature.profile);
    }

    /// A stage that did not run is named, never passed over: a package that depends on a
    /// registry crate and has no `Cargo.lock` has no dependency graph, so no crate's names are
    /// resolved; the closing line says "NOT checked: names, .." and the status is 4 (an item left unchecked). (Before:
    /// "NOT checked: types, borrows" alone, as if the names had been checked.) Control: the
    /// same package without the dependency names no `names` there.
    #[test]
    fn a_check_without_names_says_names_were_not_checked() {
        let io = Io::simulated(SimWorld::new(14, Limits::USUAL));
        write(&io, "Cargo.toml", "[package]\nname = \"lockless\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nserde = \"1\"\n");
        write(&io, "src/lib.rs", "pub fn f() -> u8 { 1 }\n");
        let hollow = check(&io);
        let out = stdout(&io);
        assert_eq!(hollow.failures, 0, "{}", hollow.profile);
        assert!(
            out.contains("NOT checked: names:") && out.contains("NOT checked: types:") && out.contains("NOT checked: borrows:"),
            "{out}\n{}",
            hollow.profile
        );
        // `f` is an item left unchecked (its crate has no unit graph), so the status is
        // `UNCHECKED_ITEMS` (4), which `close` puts before `INCOMPLETE` (3).
        assert_eq!(hollow.status, Some(4), "{out}");
        let seen = out.len();
        write(&io, "Cargo.toml", "[package]\nname = \"lockless\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
        let whole = check(&io);
        let out = stdout(&io);
        assert_eq!(whole.failures, 0, "{}", whole.profile);
        // The body's record of the first run said "no unit graph" and read the root's units:
        // the manifest edit moves them, so the body is checked again, not left standing with
        // the old note (rule 21; the read in body_types.rs `TypesJob::units`).
        assert_eq!(whole.status, Some(0), "{}\n{}", &out[seen..], whole.profile);
        assert!(!out[seen..].contains("NOT checked:"), "{}\n{}", &out[seen..], whole.profile);
    }

    /// A module whose items come from `include!("file")` (blaze-diff's `mod rules_gen {
    /// include!("rules_gen.rs"); }`): the included file is a part of the file that includes it
    /// (core's `include`: "the file is located relative to the current file"), so the crate's
    /// names read a listed file: the file is outlined and each of its bodies is a part.
    /// Without the `MacroCall` arm in work.rs's outline task only `src/lib.rs` is outlined
    /// ("FileItems .. made 1"), and on a project with `core` the request stops: "the names of
    /// package `blaze-diff` read `crates/blaze-diff/src/rules_gen.rs`, which no manifest's
    /// targets and no file's `mod` lines list" (blaze's checkout, 2026-11-16). This project
    /// has no `core`, so its names cannot expand `include!` ("no `include` in this scope"):
    /// what is shown here is the listing; the names' side is the real run's.
    #[test]
    fn an_included_file_is_a_part_of_the_file_that_includes_it() {
        let io = Io::simulated(SimWorld::new(15, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", "mod rules {\n    include!(\"rules.rs\");\n}\npub fn f() -> u8 { 1 }\n");
        write(&io, "src/rules.rs", "pub struct A;\npub fn g() -> A { A }\npub fn h() -> A { A }\n");
        let whole = check(&io);
        let out = stdout(&io);
        assert_eq!(whole.failures, 0, "{out}\n{}", whole.profile);
        assert!(!out.contains("which no manifest's targets"), "the included file is listed:\n{out}");
        assert!(whole.entered(blaze_engine::Stage::Outlines) >= 2, "both files are outlined:\n{out}\n{}", whole.profile);
    }

    /// A crate root at `<dir>/mod.rs` (`[lib] path = "lib/mod.rs"`; blaze's `hir-ty-codegen`)
    /// is listed, and read by the names step, under its own path, while its module
    /// `lib/inner/mod.rs`, found through `mod inner;`, is the slot `lib/inner.rs`. Without
    /// `probed` in names.rs `slot_of` the request stops: "the names of package `rooted` read
    /// `lib.rs`, which no manifest's targets and no file's `mod` lines list".
    #[test]
    fn a_crate_root_named_mod_rs_is_read_under_its_own_path() {
        let io = Io::simulated(SimWorld::new(16, Limits::USUAL));
        write(&io, "Cargo.toml", "[package]\nname = \"rooted\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\npath = \"lib/mod.rs\"\n");
        write(&io, "lib/mod.rs", "mod inner;\npub use inner::A;\npub fn f() -> u8 { 1 }\n");
        write(&io, "lib/inner/mod.rs", "pub struct A;\n");
        let whole = check(&io);
        assert_eq!(whole.failures, 0, "{}", whole.profile);
        assert_eq!(
            (whole.errors, whole.entered(blaze_engine::Stage::Outlines) >= 2, whole.entered(blaze_engine::Stage::Names) > 0),
            (0, true, true),
            "{}\n{}",
            stdout(&io),
            whole.profile
        );
    }

    /// `--open` is opt-in on `blaze run`: default is `OpenExplore::No`, `--open` sets
    /// `OpenExplore::Open`, and `blaze check --open` is refused by name.
    #[test]
    fn open_flag_is_opt_in_for_run_and_refused_on_check() {
        use blaze_run::viewer::OpenExplore;
        let args_of = |words: &[&str]| {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = words.iter().map(|&s| s.into()).collect();
            Io::simulated(world).need_args().expect("args")
        };
        let default_run = args_of(&["blaze", "run"]);
        assert_eq!(flags(&default_run).expect("default run flags").open, OpenExplore::No);

        let open_run = args_of(&["blaze", "run", "--open", "--", "--open"]);
        let parsed = flags(&open_run).expect("--open run flags");
        assert_eq!(parsed.open, OpenExplore::Open);
        assert_eq!(parsed.program, ["--open"]);

        let live_run = args_of(&["blaze", "run", "--live"]);
        assert!(flags(&live_run).expect("--live run flags").live);

        let hot_run = args_of(&["blaze", "run", "--hot", "--", "--hot"]);
        let parsed_hot = flags(&hot_run).expect("--hot run flags");
        assert!(parsed_hot.live);
        assert_eq!(parsed_hot.program, ["--hot"]);

        let check_live = args_of(&["blaze", "check", "--live"]);
        bstd::test::assert_err(flags(&check_live));

        let open_check = args_of(&["blaze", "check", "--open"]);
        match flags(&open_check) {
            Err(CliError::Usage(_) | CliError::UsageText(_)) => {}
            other => panic!("check refuses --open directly via BLAZE_APP, not {:?}", other.map(|flags| flags.open)),
        }
        let manual_open = Flags { open: OpenExplore::Open, ..Flags::empty() };
        match check_command::refuse_not_taken(&manual_open) {
            Err(CliError::Usage(_)) => {}
            other => panic!("a manual --open is refused as usage, not {other:?}"),
        }
    }

    /// `blaze-cli-spec::blaze_app::BLAZE_APP` is the single source of truth for help, `export -> build`
    /// refusal, flag tokenization, `--fix` span, and multi-`-p` package selection.
    #[test]
    fn cli_spec_wires_help_build_rename_and_flags() {
        let args_of = |words: &[&str]| {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = words.iter().map(|&s| s.into()).collect();
            Io::simulated(world).need_args().expect("args")
        };

        let empty = args_of(&[]);
        assert!(flags(&empty).expect("empty args").dir.is_none());

        for origin in ["http://example.org", "https://example.org", "HTTPS://example.org"] {
            let offline = args_of(&["blaze", "run", "--origin", origin, "--offline"]);
            match flags(&offline) {
                Err(CliError::Usage(why)) => assert_eq!(why, "--offline requires a local folder for --origin"),
                Err(error) => panic!("unexpected error for {origin}: {error}"),
                Ok(_) => panic!("accepted remote origin {origin} offline"),
            }
        }
        let local = args_of(&["blaze", "run", "--offline", "--origin", "./cache"]);
        assert_eq!(flags(&local).expect("local origin").origin, Some("./cache"));
        let option = args_of(&["blaze", "run", "--origin", "https://github.com/a/b", "--", "github:a/b"]);
        assert!(!flags(&option).expect("option and passthrough").github_run());
        let positional = args_of(&["blaze", "run", "--bin", "rg", "github:BurntSushi/ripgrep"]);
        assert!(flags(&positional).expect("GitHub positional").github_run());

        let build = args_of(&["blaze", "build", "app_dir", "-p", "a", "--package=b", "--bin", "main", "-o", "./out", "--workers", "4", "--stats"]);
        let mut pkgs = std::vec::Vec::new();
        let parsed = parse_flags(&build, |name| pkgs.push(name)).expect("build flags");
        assert_eq!(parsed.dir, Some("app_dir"));
        assert_eq!(pkgs, ["a", "b"]);
        assert_eq!(parsed.select.package, Some("b"));
        assert_eq!(parsed.select.bin, Some("main"));
        assert_eq!(parsed.output, Some("./out"));
        assert_eq!(parsed.workers.map(core::num::NonZeroU32::get), Some(4));
        assert!(parsed.stats);

        let check = args_of(&["blaze", "check", "--fix", "id1", "id2", "--view=json", "--color=never", "--driver=ready", "--names-oracle", "--block-scopes=bodies"]);
        let parsed = flags(&check).expect("check flags");
        assert_eq!(parsed.fix, Some((3, 5)));
        assert_eq!(parsed.view, Some(View::Json));
        assert_eq!(parsed.color, Choice::Never);
        assert_eq!(parsed.driver, Some(engine_ready_edit::Driver::Ready));
        assert_eq!(parsed.names_oracle, engine_names::NamesOracle::Blocks);

        let export = args_of(&["blaze", "export"]);
        match flags(&export) {
            Err(CliError::NoSuchCommand { command: "export", instead }) if instead.contains("blaze build") => {}
            other => panic!("export maps to NoSuchCommand pointing to blaze build, not {:?}", other.map(|flags| flags.dir)),
        }

        let io = Io::simulated(SimWorld::new(2, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let out = io.need_out().expect("out");
        assert_eq!(print_help(&cx, None, &out).expect("top help"), Status::OK);
        assert_eq!(print_help(&cx, Some("build"), &out).expect("build help"), Status::OK);
        let rendered = stdout(&io);
        assert!(rendered.contains("build"), "help lists build:\n{rendered}");

        let jit_build = args_of(&["blaze", "build", "--jit", "--allow-unsafe", "--grants", "{\"net\":true}", "--grant", "fs=ro:."]);
        let parsed = flags(&jit_build).expect("build --jit flags");
        assert!(parsed.jit);
        assert!(!parsed.aot_experimental);
        assert!(parsed.allow_unsafe);
        assert_eq!(parsed.grants_specs, ["{\"net\":true}"]);
        assert_eq!(parsed.raw_grants, ["fs=ro:."]);
        assert_eq!(parsed.grants, [("fs", "ro:.")]);

        let aot_build = args_of(&["blaze", "build", "--aot-experimental"]);
        let parsed = flags(&aot_build).expect("build --aot-experimental flags");
        assert!(parsed.aot_experimental);
        assert!(!parsed.jit);

        let legacy_aot = args_of(&["blaze", "build", "--aot"]);
        match bstd::test::expect_err(flags(&legacy_aot)) {
            CliError::UsageText(_) => {}
            other => panic!("expected UsageText, got {other:?}"),
        }

        let bare_grants = args_of(&["blaze", "run", "--grant", "all", "--grant", "net", "--grant", "time", "--grant", "env-write", "--grant", "fs=ro:.", "--grant", "files=whole"]);
        let parsed = flags(&bare_grants).expect("run bare grants");
        assert_eq!(parsed.raw_grants, ["all", "net", "time", "env-write", "fs=ro:.", "files=whole"]);
        assert_eq!(parsed.grants, [("fs", "ro:."), ("files", "whole")]);

        let standalone = args_of(&["blaze", "build", "--standalone"]);
        match bstd::test::expect_err(flags(&standalone)) {
            CliError::UsageText(_) => {}
            other => panic!("expected UsageText, got {other:?}"),
        }

        let compile_all = args_of(&["blaze", "build", "--compile-all"]);
        let parsed = flags(&compile_all).expect("build --compile-all flags");
        assert!(parsed.compile_all);

        let legacy_deny_stubs = args_of(&["blaze", "build", "--deny-stubs"]);
        match bstd::test::expect_err(flags(&legacy_deny_stubs)) {
            CliError::UsageText(_) => {}
            other => panic!("expected UsageText, got {other:?}"),
        }

        for sub in ["build", "check", "run", "test"] {
            let removed = args_of(&["blaze", sub, "--allow-unsafe-script=cc"]);
            match bstd::test::expect_err(flags(&removed)) {
                CliError::UsageText(_) => {}
                other => panic!("{sub} must reject removed --allow-unsafe-script flag, got {other:?}"),
            }
        }

        let version_io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let vcx = version_io.cx(BUDGET, TASK_FRAME).expect("root context");
        let vout = version_io.need_out().expect("out");
        print_blaze_version(&vcx, &vout).expect("print_blaze_version");
        let banner = stdout(&version_io);
        assert!(banner.starts_with("blaze "), "version banner starts with `blaze `: {banner:?}");
        assert!(banner.contains('(') && banner.contains(')'), "version banner includes toolchain: {banner:?}");
    }

    #[test]
    fn reflect_patch_flag_parses_across_core_commands() {
        use blaze_proc_macro::hook::ComptimePatch;

        for sub in ["check", "build", "run", "test"] {
            for (extra, expected) in [
                (None, ComptimePatch::On),
                (Some("--no-reflect-patches"), ComptimePatch::Off),
                (Some("--no-patches"), ComptimePatch::Off),
            ] {
                let mut world = SimWorld::new(1, Limits::USUAL);
                world.args = ["blaze", sub].into_iter().chain(extra).map(Into::into).collect();
                let args = Io::simulated(world).need_args().expect("args");
                let parsed = flags(&args).expect("parsed command");
                assert_eq!(parsed.reflect_patches(), expected, "{sub}");
                if sub == "run" && expected == ComptimePatch::Off {
                    assert!(parsed.prebuilt_policy == blaze_fetch::attested::PrebuiltPolicy::FromSource);
                }
            }
        }
        let mut world = SimWorld::new(1, Limits::USUAL);
        world.args = ["blaze", "run", "--no-reflect-patches", "--require-attested"].into_iter().map(Into::into).collect();
        let args = Io::simulated(world).need_args().expect("args");
        match bstd::test::expect_err(flags(&args)) {
            CliError::Usage(message) => assert!(message.contains("--no-reflect-patches")),
            other => panic!("expected Usage, got {other:?}"),
        }
    }

    fn target_args(words: &[&str]) -> Args {
        let mut world = SimWorld::new(1, Limits::USUAL);
        world.args = words.iter().map(|&word| word.into()).collect();
        Io::simulated(world).need_args().expect("target arguments")
    }

    #[test]
    fn github_run_stays_lazy_and_preserves_guest_flags() {
        for guest in ["--version", "--emit=bundle"] {
            let args = target_args(&["blaze", "run", "github:BurntSushi/ripgrep", "--", guest]);
            let parsed = flags(&args).expect("GitHub run with guest argument");
            assert!(parsed.github_run());
            assert_eq!(parsed.bundle, None);
            assert_eq!(parsed.program.as_slice(), &[guest]);
        }
    }

    #[test]
    fn github_run_rejects_build_only_bundle_flags() {
        for option in ["--bundle=all", "--emit=bundle"] {
            let args = target_args(&["blaze", "run", option, "github:BurntSushi/ripgrep"]);
            let Err(error) = flags(&args) else { panic!("accepted {option}") };
            assert!(matches!(&error, CliError::Usage(_) | CliError::UsageText(_)), "{option}");
            bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        }
    }

    #[test]
    fn directory_read_hint_parses_without_consuming_program_arguments() {
        let args = target_args(&[
            "blaze", "run", "--grant", "fs-read=.", "github:BurntSushi/ripgrep", "--", "ends up underfull",
        ]);
        let parsed = flags(&args).expect("parse directory grant");
        assert_eq!(parsed.program.as_slice(), &["ends up underfull"]);
        let wire = program::encode_grants_wire(&parsed, true, blaze_own::testing::heap().alloc())
            .expect("encode grants")
            .expect("remote grant wire");
        assert_eq!(wire.0.as_str(), "1:fs-read=.");
    }

    #[test]
    fn invalid_inline_specs_respect_plain_terminals_and_program_exit_codes() {
        use bstd::term::{Size, Tty};

        for sub in ["run", "test", "build", "check"] {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = ["blaze", sub, "{"].into_iter().map(Into::into).collect();
            world.env.push(("BLAZE_UI".into(), "plain".into()));
            world.ttys[1] = Tty::Terminal(Some(Size { cols: 80, rows: 24 }));
            let io = Io::simulated(world);
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let clock = io.need_clock().expect("clock");
            let mut phases = crate::tests::engine_check_tests::boxed(|| Phases::new(clock.clone()));
            let status = command(
                &cx, &io.need_args().expect("args"), &io.need_fs().expect("fs"), io.env().as_ref(),
                io.net().as_ref(), &io.need_host().expect("host"), clock, &mut io.need_rng().expect("rng"),
                &io.need_out().expect("stdout"), &io.need_err().expect("stderr"), &mut phases,
                blaze_own::testing::heap(),
            ).expect("report invalid JSON");
            let expected = if matches!(sub, "run" | "test") { program::NOT_RUN } else { Status::FAILED.0 };
            assert_eq!(status.0, expected);
            let text = std::string::String::from_utf8(io.script(|host| host.err.clone()).expect("host")).expect("UTF-8");
            assert!(text.starts_with("error: invalid ") && !text.contains('\x1b') && !text.contains('╭'), "{text:?}");
            if sub == "run" {
                assert!(text.contains("blaze run -p demo --bin app -- --help"), "{text:?}");
            }
        }
    }

    #[test]
    fn program_errors_use_the_stderr_view_and_ignore_guest_options() {
        use bstd::term::{Size, Tty};

        let render = |view: &str, tty: bool| {
            let args = target_args(&[
                "blaze", "run", "--view", view, "github:BurntSushi/ripgrep", "--", "--color=never",
            ]);
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            if tty {
                io.script(|host| host.ttys[1] = Tty::Terminal(Some(Size { cols: 80, rows: 24 })))
                    .expect("terminal");
            }
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let err = io.need_err().expect("stderr");
            let error = CliError::Text {
                what: "no attested prebuilt for `rg`\nRemove `--require-attested` to build from source.",
            };
            write_program_error(&cx, &args, None, &err, &error).expect("write");
            std::string::String::from_utf8(io.script(|host| host.err.clone()).expect("host")).expect("UTF-8")
        };
        let rich = render("person", true);
        assert!(rich.contains('\x1b') && !rich.contains('`'), "{rich:?}");
        let plain = render("person", false);
        assert_eq!(plain, "error: no attested prebuilt for `rg`\n  Remove `--require-attested` to build from source.\n");
        assert_eq!(render("agent", true), plain);
        let json = render("json", true);
        assert!(json.starts_with("{\"refused\":") && !json.contains('\x1b'));
        assert_eq!(json.lines().count(), 1);
    }

    #[test]
    fn build_and_check_parse_repeated_and_comma_separated_targets() {
        use graph::TargetTriple::{Aarch64UnknownLinuxGnu, X86_64UnknownLinuxGnu};

        for sub in ["build", "check"] {
            let repeated = target_args(&[
                "blaze", sub, "--target", "x86_64-unknown-linux-gnu", "--target", "aarch64-unknown-linux-gnu",
                "--target", "x86_64-unknown-linux-gnu",
            ]);
            let comma = target_args(&[
                "blaze", sub, "--target= x86_64-unknown-linux-gnu , aarch64-unknown-linux-gnu , x86_64-unknown-linux-gnu ",
            ]);
            for args in [&repeated, &comma] {
                let parsed = flags(args).expect("valid targets");
                assert!(parsed.targets() == &[X86_64UnknownLinuxGnu, Aarch64UnknownLinuxGnu]);
            }
            for bad in ["", ",x86_64-unknown-linux-gnu", "x86_64-unknown-linux-gnu, ,aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu,"] {
                let args = target_args(&["blaze", sub, "--target", bad]);
                match bstd::test::expect_err(flags(&args)) {
                    CliError::Usage(message) => assert!(message.contains("--target") && message.contains("empty triple")),
                    other => panic!("expected Usage, got {other:?}"),
                }
            }
        }
        if let Some(host) = graph::TargetTriple::host() {
            let args = target_args(&["blaze", "build", "--target", "native", "--target", host.as_str()]);
            assert!(flags(&args).expect("host aliases").targets() == &[host]);
        }
    }

    #[test]
    fn build_routes_binaries_under_their_target_directories() {
        let targets = "x86_64-unknown-linux-gnu,aarch64-unknown-linux-gnu";
        for option in ["-o", "--out", "--output"] {
            let args = target_args(&["blaze", "build", "--target", targets, option, "app"]);
            match bstd::test::expect_err(flags(&args)) {
                CliError::Usage(message) => assert!(message.contains("-o") && message.contains("--out") && message.contains("--out-dir")),
                other => panic!("expected Usage, got {other:?}"),
            }
        }

        let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("output paths frame");
        let args = target_args(&["blaze", "build", "--target", targets, "--out-dir", "target/release/"]);
        let parsed = flags(&args).expect("multi-target build with directory");
        let [first, second] = parsed.targets() else { panic!("two targets") };
        assert_eq!(build::output_path_in(&parsed, *first, "app", &frame), Some("target/release/x86_64-unknown-linux-gnu/app"));
        assert_eq!(build::output_path_in(&parsed, *second, "app", &frame), Some("target/release/aarch64-unknown-linux-gnu/app"));

        let args = target_args(&["blaze", "build", "--target", targets]);
        let parsed = flags(&args).expect("multi-target build without directory");
        assert_eq!(build::output_path_in(&parsed, *first, "app", &frame), Some("target/blaze/x86_64-unknown-linux-gnu/app"));

        let args = target_args(&["blaze", "build", "--target", "x86_64-unknown-linux-gnu,x86_64-unknown-linux-gnu"]);
        let parsed = flags(&args).expect("one distinct target");
        assert_eq!(build::output_path_in(&parsed, *first, "app", &frame), None);

        let args = target_args(&["blaze", "build", "--target", "x86_64-unknown-linux-gnu", "-o", "./existing"]);
        let parsed = flags(&args).expect("single-target explicit output");
        assert_eq!(build::output_path_in(&parsed, *first, "app", &frame), Some("./existing"));

        let args = target_args(&["blaze", "build", "--out-dir", "./artifacts"]);
        let parsed = flags(&args).expect("single-target output directory");
        assert_eq!(build::output_path_in(&parsed, *first, "app", &frame), Some("./artifacts/app"));
    }

    #[test]
    fn manifest_path_flag_parses_across_core_commands_and_ignores_passthrough() {
        let args_of = |words: &[&str]| {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = words.iter().map(|&s| s.into()).collect();
            Io::simulated(world).need_args().expect("args")
        };

        for sub in ["check", "build", "run", "test"] {
            let spaced = args_of(&["blaze", sub, "--manifest-path", "apps/Cargo.toml"]);
            assert_eq!(flags(&spaced).expect("spaced manifest-path").manifest_path, Some("apps/Cargo.toml"));
            assert_eq!(extract_manifest_path(&spaced).expect("extract spaced"), Some("apps/Cargo.toml"));

            let eq = args_of(&["blaze", sub, "--manifest-path=apps/Cargo.toml"]);
            assert_eq!(flags(&eq).expect("eq manifest-path").manifest_path, Some("apps/Cargo.toml"));
            assert_eq!(extract_manifest_path(&eq).expect("extract eq"), Some("apps/Cargo.toml"));

            let bad_alias = args_of(&["blaze", sub, "--manifest", "apps/Cargo.toml"]);
            match bstd::test::expect_err(flags(&bad_alias)) {
                CliError::UsageText(_) => {}
                other => panic!("expected UsageText, got {other:?}"),
            }
        }

        let after_passthrough = args_of(&["blaze", "run", "--", "--manifest-path", "child/Cargo.toml"]);
        assert_eq!(extract_manifest_path(&after_passthrough).expect("ignore after --"), None);
        let parsed = flags(&after_passthrough).expect("run passthrough");
        assert_eq!(parsed.manifest_path, None);
        assert_eq!(parsed.program, ["--manifest-path", "child/Cargo.toml"]);
    }

    #[test]
    fn extract_packages_handles_all_forms_and_passthrough() {
        let args_of = |words: &[&str]| {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = words.iter().map(|&s| s.into()).collect();
            Io::simulated(world).need_args().expect("args")
        };
        let frame = Frame::new(bstd::mem::Tag::Other).expect("frame");
        let a = args_of(&["blaze", "check", "-p", "blaze-own", "--package", "blaze-int", "--package=blaze-sim", "-p=blaze-rng", "--", "-p", "ignored"]);
        bstd::test::assert_eq!(extract_packages(&a, &frame).as_slice(), &["blaze-own", "blaze-int", "blaze-sim", "blaze-rng"]);
        let ws = args_of(&["blaze", "check", "-p", "blaze-own", "--workspace"]);
        assert!(extract_packages(&ws, &frame).is_empty(), "--workspace overrides -p");
        let none = args_of(&["blaze", "check"]);
        assert!(extract_packages(&none, &frame).is_empty());
    }

    #[test]
    fn rpc_plan_dispatches_all_request_variants_and_rejects_invalid_targets() {
        let alloc = blaze_own::testing::heap().alloc();

        let check_req = blaze_api::decode_request_json(
            r#"{"cmd":"check","target":{"kind":"package","name":"demo"},"safety":{"allow_all_unsafe":true},"debug":{"stats":true,"causal_parquet":false,"plain":false}}"#,
            alloc,
        )
        .expect("decode check");
        let plan = rpc_plan(&check_req, alloc).expect("plan check");
        assert_eq!(plan.kind, RpcDispatchKind::Check);
        assert_eq!(
            plan.argv.as_slice(),
            &["blaze", "check", "-p", "demo", "--allow-unsafe", "--stats", "--color", "never", "--view", "json"]
        );
        assert!(matches!(
            bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, &plan.argv.as_slice()[1..], alloc),
            Ok(bstd::cli::ParseOutcome::Matched(_))
        ));

        let build_jit = blaze_api::decode_request_json(
            r#"{"cmd":"build","target":{"kind":"bin","package":"demo","name":"app"},"mode":{"kind":"jit","eager":true},"out":"./app"}"#,
            alloc,
        )
        .expect("decode build jit");
        let plan = rpc_plan(&build_jit, alloc).expect("plan build jit");
        assert_eq!(plan.kind, RpcDispatchKind::Build);
        assert_eq!(plan.artifact, Some("./app"));
        assert!(plan.argv.as_slice().contains(&"--jit"));
        assert!(plan.argv.as_slice().contains(&"--compile-all"));
        assert!(plan.argv.as_slice().contains(&"--output"));
        assert!(matches!(
            bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, &plan.argv.as_slice()[1..], alloc),
            Ok(bstd::cli::ParseOutcome::Matched(_))
        ));

        let build_aot = blaze_api::decode_request_json(
            r#"{"cmd":"build","target":{"kind":"workspace"},"mode":{"kind":"experimental_aot","opt_all":true}}"#,
            alloc,
        )
        .expect("decode build aot");
        let plan = rpc_plan(&build_aot, alloc).expect("plan build aot");
        assert_eq!(plan.kind, RpcDispatchKind::Build);
        assert!(plan.argv.as_slice().contains(&"--aot-experimental"));
        assert!(plan.argv.as_slice().contains(&"--opt-all"));
        assert!(matches!(
            bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, &plan.argv.as_slice()[1..], alloc),
            Ok(bstd::cli::ParseOutcome::Matched(_))
        ));

        let run_req = blaze_api::decode_request_json(
            r#"{"cmd":"run","target":{"kind":"bin","name":"tool"},"args":["--flag","42"]}"#,
            alloc,
        )
        .expect("decode run");
        let plan = rpc_plan(&run_req, alloc).expect("plan run");
        assert_eq!(plan.kind, RpcDispatchKind::Run);
        assert!(plan.argv.as_slice().ends_with(&["--", "--flag", "42"]));
        assert!(matches!(
            bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, &plan.argv.as_slice()[1..], alloc),
            Ok(bstd::cli::ParseOutcome::Matched(_))
        ));

        let test_req = blaze_api::decode_request_json(
            r#"{"cmd":"test","target":{"kind":"test","package":"demo","filter":"smoke"}}"#,
            alloc,
        )
        .expect("decode test");
        let plan = rpc_plan(&test_req, alloc).expect("plan test");
        assert_eq!(plan.kind, RpcDispatchKind::Test);
        assert!(plan.argv.as_slice().ends_with(&["--", "smoke"]));
        assert!(matches!(
            bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, &plan.argv.as_slice()[1..], alloc),
            Ok(bstd::cli::ParseOutcome::Matched(_))
        ));

        let why_summary = blaze_api::decode_request_json(
            r#"{"cmd":"why","query":{"kind":"summary","limit":7}}"#,
            alloc,
        )
        .expect("decode why summary");
        let plan = rpc_plan(&why_summary, alloc).expect("plan why summary");
        assert_eq!(plan.kind, RpcDispatchKind::WhyDirect(engine_why::WhyQuery::Summary { limit: 7 }));

        let why_target = blaze_api::decode_request_json(
            r#"{"cmd":"why","query":{"kind":"target","target":"src/lib.rs::f"}}"#,
            alloc,
        )
        .expect("decode why target");
        let plan = rpc_plan(&why_target, alloc).expect("plan why target");
        assert_eq!(plan.kind, RpcDispatchKind::WhyTarget);
        assert_eq!(plan.argv.as_slice(), &["blaze", "why", "src/lib.rs::f"]);

        // Invalid target/command pairs fail cleanly with `invalid_target`.
        let check_bin = blaze_api::decode_request_json(
            r#"{"cmd":"check","target":{"kind":"bin","name":"app"}}"#,
            alloc,
        )
        .expect("decode check bin");
        assert_eq!(rpc_plan(&check_bin, alloc).err().map(|e| e.code), Some("invalid_target"));

        let build_test = blaze_api::decode_request_json(
            r#"{"cmd":"build","target":{"kind":"test"},"mode":{"kind":"jit","eager":false}}"#,
            alloc,
        )
        .expect("decode build test");
        assert_eq!(rpc_plan(&build_test, alloc).err().map(|e| e.code), Some("invalid_target"));
    }

    #[test]
    fn rpc_command_emits_canonical_response_json_for_decode_errors_why_and_diagnostics() {
        let alloc = blaze_own::testing::heap().alloc();

        let run_rpc = |argv: &[&str], write_manifest: bool| -> (Status, blaze_api::AResponse<'static>) {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = argv.iter().map(|&s| s.into()).collect();
            let io = Io::simulated(world);
            let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
            let fs = io.need_fs().expect("fs");
            if write_manifest {
                fs.root()
                    .publish(&cx, &Path::new("Cargo.toml").expect("path"), Content::bytes(MANIFEST.as_bytes()), Durable::No)
                    .expect("write Cargo.toml");
            }
            let args = io.need_args().expect("args");
            let env = io.env();
            let net = io.net();
            let host = io.need_host().expect("host");
            let clock = io.need_clock().expect("clock");
            let mut rng = io.need_rng().expect("rng");
            let out = io.need_out().expect("out");
            let err = io.need_err().expect("err");
            let mut phases = crate::tests::engine_check_tests::boxed(|| Phases::new(clock.clone()));
            let status = command(
                &cx,
                &args,
                &fs,
                env.as_ref(),
                net.as_ref(),
                &host,
                clock,
                &mut rng,
                &out,
                &err,
                &mut phases,
                blaze_own::testing::heap(),
            )
            .expect("rpc command returns Ok(Status)");
            let raw = stdout(&io);
            let decoded = blaze_api::decode_response_json(raw.trim(), alloc)
                .unwrap_or_else(|e| panic!("rpc stdout must be canonical Response JSON: {e}\nraw={raw:?}"));
            (status, decoded)
        };

        // 1. JSON syntax error -> Response::Err with code "decode_syntax"
        let (st, resp) = run_rpc(&["blaze", "rpc", "{not valid json"], false);
        assert_eq!(st, Status::FAILED);
        match resp {
            blaze_api::Response::Err { error, diagnostics } => {
                assert_eq!(error.code.as_str(), "decode_syntax");
                assert!(diagnostics.is_empty());
            }
            blaze_api::Response::Ok { .. } => panic!("expected Response::Err for syntax error"),
        }

        // 2. Schema error (missing required `mode` on `build`) -> Response::Err with code "decode_schema" and path "mode"
        let (st, resp) = run_rpc(&["blaze", "rpc", r#"{"cmd":"build"}"#], false);
        assert_eq!(st, Status::FAILED);
        match resp {
            blaze_api::Response::Err { error, .. } => {
                assert_eq!(error.code.as_str(), "decode_schema");
                assert_eq!(error.path.as_ref().map(|p| p.as_str()), Some("mode"));
            }
            blaze_api::Response::Ok { .. } => panic!("expected Response::Err for missing build mode"),
        }

        // 3. Invalid CLI flag on `blaze rpc` -> Response::Err with code "invalid_args"
        let (st, resp) = run_rpc(&["blaze", "rpc", "--bogus"], false);
        assert_eq!(st, Status::FAILED);
        match resp {
            blaze_api::Response::Err { error, .. } => assert_eq!(error.code.as_str(), "invalid_args"),
            blaze_api::Response::Ok { .. } => panic!("expected Response::Err for unknown flag"),
        }

        // 4. `why` summary dispatch against checkout with no causal.parquet yet -> canonical Response::Ok with tab text
        let (st, resp) = run_rpc(&["blaze", "rpc", r#"{"cmd":"why","query":{"kind":"summary","limit":5}}"#], true);
        assert_eq!(st, Status::FAILED);
        match resp {
            blaze_api::Response::Ok { exit_code, tab, .. } => {
                assert_eq!(exit_code, 1);
                let tab = tab.expect("why summary populates tab");
                assert!(tab.as_str().contains("causal"), "{tab:?}");
            }
            blaze_api::Response::Err { error, .. } => panic!("expected Response::Ok from why summary, got {error:?}"),
        }

        // 5. Structured diagnostic parsing from `--view json` output lines
        let sample = concat!(
            "blaze 0.1-dev (src-00000000, nightly)\n",
            "{\"id\":\"1\",\"severity\":\"error\",\"code\":\"types\",\"path\":\"src/lib.rs\",\"line\":3,\"col\":5,\"end_line\":3,\"end_col\":8,\"message\":\"mismatched types\",\"fix\":null}\n",
            "{\"note\":\"checked 1 crate\"}\n",
        );
        let diags = parse_json_diagnostics(sample, alloc);
        assert_eq!(diags.len(), 2);
        assert_eq!(diags[0].severity, blaze_api::DiagnosticSeverity::Error);
        assert_eq!(diags[0].code.as_ref().map(|s| s.as_str()), Some("types"));
        assert_eq!(diags[0].file.as_ref().map(|s| s.as_str()), Some("src/lib.rs"));
        assert_eq!((diags[0].line, diags[0].column), (Some(3), Some(5)));
        assert_eq!(diags[0].message.as_str(), "mismatched types");
        assert_eq!(diags[1].severity, blaze_api::DiagnosticSeverity::Note);
        assert_eq!(diags[1].message.as_str(), "checked 1 crate");
    }

    #[test]
    fn cli_did_you_mean_suggestions_and_tty_vs_plain_rendering() {
        let alloc = blaze_own::testing::heap().alloc();
        let app = &blaze_cli_spec::blaze_app::BLAZE_APP;

        // 1. Subcommand typos against real BLAZE_APP (`tun -> run`, `chek -> check`, `clena -> clean`).
        for (typo, expected) in [("tun", "run"), ("chek", "check"), ("clena", "clean")] {
            assert_eq!(
                bstd::cli::parse_in(app, &[typo], alloc),
                Err(bstd::cli::CliError::UnknownSubcommand { name: typo, suggestion: Some(expected) }),
                "expected `{typo}` -> `{expected}`"
            );
        }

        // 2. Flag typos against real BLAZE_APP (`--alow-unsafe`, `--verbos`).
        assert_eq!(
            bstd::cli::parse_in(app, &["check", "--alow-unsafe"], alloc),
            Err(bstd::cli::CliError::UnknownFlag { flag: "alow-unsafe", suggestion: Some("allow-unsafe") })
        );
        assert_eq!(
            bstd::cli::parse_in(app, &["check", "--verbos"], alloc),
            Err(bstd::cli::CliError::UnknownFlag { flag: "verbos", suggestion: Some("verbose") })
        );

        // 3. Gibberish omits `Did you mean` cleanly.
        assert_eq!(
            bstd::cli::parse_in(app, &["zzzzzz"], alloc),
            Err(bstd::cli::CliError::UnknownSubcommand { name: "zzzzzz", suggestion: None })
        );

        // 4. `blaze tun -- seize` renders the emerald/teal `╭─ fix ──╮` box on TTY and clean
        //    box-free plain text off a TTY, preserving `-- seize`.
        let tun_args = &["tun", "--", "seize"];
        let tun_err = bstd::cli::parse_in(app, tun_args, alloc).expect_err("tun unknown");
        let rich = bstd::cli::format_error_in(app, tun_args, &tun_err, bstd::cli::ErrorRenderOpts::RICH, alloc)
            .expect("rich render");
        assert!(bstd::ansi::has_ansi(rich.as_str()));
        let rich_plain = bstd::ansi::strip_in(rich.as_str(), alloc).expect("strip");
        assert!(rich_plain.as_str().contains("╭─ fix ─"), "\n{}", rich_plain.as_str());
        assert!(rich_plain.as_str().contains("Did you mean   blaze run -- seize"), "\n{}", rich_plain.as_str());
        assert!(!rich_plain.as_str().contains("bstd::cli:"), "\n{}", rich_plain.as_str());
        assert!(!rich_plain.as_str().contains('`'), "\n{}", rich_plain.as_str());

        let plain = bstd::cli::format_error_in(app, tun_args, &tun_err, bstd::cli::ErrorRenderOpts::PLAIN, alloc)
            .expect("plain render");
        assert!(!bstd::ansi::has_ansi(plain.as_str()));
        assert!(!plain.as_str().contains('╭') && !plain.as_str().contains('│'));
        assert!(plain.as_str().contains("error: unknown command `tun`"), "\n{}", plain.as_str());
        assert!(plain.as_str().contains("fix: Did you mean `blaze run -- seize`"), "\n{}", plain.as_str());
        assert!(!plain.as_str().contains("bstd::cli:"), "\n{}", plain.as_str());

        // 5. End-to-end `try_write_cli_parse_error` in a simulated non-TTY world writes the clean
        //    plain diagnostic with `Did you mean` directly to stderr.
        let mut world = SimWorld::new(1, Limits::USUAL);
        world.args = ["blaze", "tun", "--", "seize"].into_iter().map(Into::into).collect();
        let io = Io::simulated(world);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let args = io.need_args().expect("args");
        let env = io.env();
        let err = io.need_err().expect("err");
        assert!(try_write_cli_parse_error(&cx, &args, env.as_ref(), &err).expect("write"));
        let stderr_bytes = io.script(|host| host.err.clone()).expect("a simulated host");
        let stderr_out = std::string::String::from_utf8(stderr_bytes).expect("UTF-8");
        assert!(!bstd::ansi::has_ansi(&stderr_out), "{stderr_out:?}");
        assert!(stderr_out.contains("error: unknown command `tun`"), "{stderr_out:?}");
        assert!(stderr_out.contains("fix: Did you mean `blaze run -- seize`"), "{stderr_out:?}");
        assert!(!stderr_out.contains("bstd::cli:"), "{stderr_out:?}");
    }

    #[test]
    fn flags_rerun_command_preserves_subcommand_flags_and_passthrough() {
        let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("frame");
        let parse_rerun = |argv: &[&str]| -> std::string::String {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = argv.iter().map(|&s| s.into()).collect();
            let args = Io::simulated(world).need_args().expect("args");
            let parsed = match flags_in(&args, &frame) {
                Ok(p) => p,
                Err(e) => panic!("parse flags failed: {e}"),
            };
            std::string::String::from(parsed.rerun_command_in(&frame))
        };

        assert_eq!(parse_rerun(&["blaze", "check"]), "check");
        assert_eq!(parse_rerun(&["blaze", "build"]), "build");
        assert_eq!(parse_rerun(&["blaze", "run"]), "run");
        assert_eq!(parse_rerun(&["blaze", "run", "--offline"]), "run --offline");
        assert_eq!(
            parse_rerun(&["blaze", "run", "--refresh", "github:a/b", "--", "--offline"]),
            "run github:a/b --refresh -- --offline"
        );
        assert_eq!(parse_rerun(&["blaze", "test"]), "test");
        assert_eq!(parse_rerun(&["blaze", "run", "--", "seize"]), "run -- seize");
        assert_eq!(parse_rerun(&["blaze", "check", "--no-reflect-patches"]), "check --no-reflect-patches");
        assert_eq!(parse_rerun(&["blaze", "check", "--no-patches"]), "check --no-reflect-patches");
        assert_eq!(
            parse_rerun(&["blaze", "test", "-p", "grep", "-p", "ignore", "--", "my_test"]),
            "test -p grep -p ignore -- my_test"
        );
        assert_eq!(
            parse_rerun(&["blaze", "run", "-p", "rg", "--bin", "rg", "--", "hello world"]),
            "run -p rg --bin rg -- 'hello world'"
        );
    }

    #[test]
    fn windows_banner_suppression_and_user_home_resolution() {
        assert!(WINDOWS_EXPERIMENTAL_BANNER.contains("Windows support is experimental in v0.2"));
        assert!(WINDOWS_EXPERIMENTAL_BANNER.contains("#1389"));
        assert!(!show_windows_banner("__complete"));
        assert!(!show_windows_banner("rpc"));
        assert!(!show_windows_banner("mcp"));
        assert!(!show_windows_banner("toolchain"));
        assert!(show_windows_banner("check"));
        assert!(show_windows_banner("build"));
        assert!(show_windows_banner("run"));
        assert!(show_windows_banner("test"));

        let mut world = SimWorld::new(1, Limits::USUAL);
        world.env = vec![
            ("HOME".into(), "".into()),
            ("USERPROFILE".into(), r"C:\Users\runneradmin".into()),
        ];
        let io = Io::simulated(world);
        let env = io.env();
        let resolved = user_home(env.as_ref()).expect("user_home");
        if cfg!(windows) {
            assert_eq!(resolved, Some(r"C:\Users\runneradmin"));
        } else {
            assert_eq!(resolved, Some(""));
        }
    }

    #[test]
    fn cli_emit_shorthand_and_inline_json_build_spec_with_fix_box() {
        let heap = blaze_own::testing::heap();
        let make_args = |argv: &[&str]| -> Args {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = argv.iter().map(|&s| s.into()).collect();
            Io::simulated(world).need_args().expect("args")
        };

        // 1. `--emit=jit|precompiled|bundle|standalone` maps 1-to-1 into Flags without flag soup.
        let pre_args = make_args(&["blaze", "build", "--emit=precompiled", "-p", "blaze-api"]);
        let pre = flags(&pre_args).expect("--emit=precompiled");
        assert_eq!(pre.emit, Some(blaze_api::EmitMode::Precompiled));
        assert!(pre.jit && pre.compile_all && !pre.aot_experimental && pre.bundle.is_none());
        let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("frame");
        let pre_rerun = pre.rerun_command_in(&frame);
        assert!(pre_rerun.contains("--emit=precompiled"), "{pre_rerun}");
        assert!(!pre_rerun.contains("--compile-all"), "{pre_rerun}");

        let bdl_args = make_args(&["blaze", "build", "--emit=bundle", "-p", "blaze-cli"]);
        let bdl = flags(&bdl_args).expect("--emit=bundle");
        assert_eq!(bdl.emit, Some(blaze_api::EmitMode::Bundle));
        assert!(bdl.jit && bdl.bundle == Some(crate::build::BundleScope::All) && !bdl.aot_experimental);

        let hot_args = make_args(&["blaze", "build", "--bundle", "--on-failure=keep-going", "-p", "blaze-cli"]);
        let hot = flags(&hot_args).expect("bare --bundle defaults to hot");
        assert_eq!(hot.bundle, Some(crate::build::BundleScope::Hot));
        assert_eq!(hot.failure_policy, Some(crate::code_pool::FailurePolicy::KeepGoing));
        let hot_rerun = hot.rerun_command_in(&frame);
        assert!(hot_rerun.contains("--bundle=hot"), "{hot_rerun}");
        assert!(hot_rerun.contains("--on-failure=keep-going"), "{hot_rerun}");

        let conflict_args = make_args(&["blaze", "test", "--on-failure=keep-going", "--fail-fast"]);
        match bstd::test::expect_err(flags(&conflict_args)) {
            CliError::UsageText(_) => {}
            other => panic!("conflicting --on-failure and --fail-fast must fail loudly with UsageText, got {other:?}"),
        }

        let sa_dev_args = make_args(&["blaze", "build", "--emit=standalone"]);
        let sa_dev = flags(&sa_dev_args).expect("--emit=standalone dev");
        assert_eq!(
            sa_dev.emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Incremental,
                lto: blaze_api::LtoMode::Thin,
            })
        );
        assert!(sa_dev.aot_experimental);
        assert_eq!(sa_dev.link_mode, Some(blaze_api::LinkMode::Incremental));
        assert_eq!(sa_dev.lto_mode, Some(blaze_api::LtoMode::Thin));

        let sa_rel_args = make_args(&["blaze", "build", "--emit=standalone", "--release"]);
        let sa_rel = flags(&sa_rel_args).expect("--emit=standalone --release");
        assert_eq!(
            sa_rel.emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Thin,
            })
        );
        assert_eq!(sa_rel.link_mode, Some(blaze_api::LinkMode::Full));
        assert_eq!(sa_rel.lto_mode, Some(blaze_api::LtoMode::Thin));

        let sa_full_lto_args = make_args(&["blaze", "build", "--emit=standalone", "--release", "--lto=full"]);
        let sa_full_lto = flags(&sa_full_lto_args).expect("--emit=standalone --release --lto=full");
        assert_eq!(
            sa_full_lto.emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Full,
            })
        );
        assert_eq!(sa_full_lto.lto_mode, Some(blaze_api::LtoMode::Full));
        let sa_full_rerun = sa_full_lto.rerun_command_in(&frame);
        assert!(sa_full_rerun.contains("--lto=full"), "{sa_full_rerun}");

        let bad_lto_args = make_args(&["blaze", "build", "--emit=standalone", "--lto=ultra"]);
        match flags(&bad_lto_args) {
            Err(CliError::Usage(_)) => {}
            Ok(_) => panic!("invalid --lto must be refused strictly"),
            Err(err) => panic!("unexpected error for invalid --lto: {err}"),
        }

        // Mixing `--emit=...` with legacy `--aot-experimental` / `--compile-all` is refused!
        let mix1 = make_args(&["blaze", "build", "--emit=jit", "--aot-experimental"]);
        match flags(&mix1) {
            Err(CliError::Usage(_)) => {}
            Ok(_) => panic!("mixing --emit=jit and --aot-experimental must be refused"),
            Err(err) => panic!("unexpected error for mix1: {err}"),
        }
        let mix2 = make_args(&["blaze", "build", "--emit=standalone", "--compile-all"]);
        match flags(&mix2) {
            Err(CliError::Usage(_)) => {}
            Ok(_) => panic!("mixing --emit=standalone and --compile-all must be refused"),
            Err(err) => panic!("unexpected error for mix2: {err}"),
        }

        // 2. Positional `{...}` strict JSON spec expansion + FixBox rejection on unknown keys.
        let world = SimWorld::new(1, Limits::USUAL);
        let io = Io::simulated(world);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let err_out = io.need_err().expect("err");

        let valid_args = make_args(&[
            "blaze",
            "build",
            r#"{"packages":["blaze-api","blaze-repl"],"emit":"precompiled","profile":"release"}"#,
        ]);
        match expand_json_spec_args(&cx, "build", &valid_args, &err_out, None, heap).expect("expand valid") {
            JsonSpecExpansion::Expanded(synth) => {
                let parsed = flags(&synth).expect("expanded BuildSpec args must parse cleanly");
                assert_eq!(parsed.emit, Some(blaze_api::EmitMode::Precompiled));
                assert!(parsed.release);
                assert_eq!(parsed.packages, vec!["blaze-api", "blaze-repl"]);
            }
            JsonSpecExpansion::Passthrough | JsonSpecExpansion::ReportedError => panic!("expected Expanded for valid BuildSpec JSON"),
        }

        let standalone_full_json = make_args(&[
            "blaze",
            "build",
            r#"{"emit":{"standalone":{"link":"full","lto":"full"}},"profile":"release"}"#,
        ]);
        match expand_json_spec_args(&cx, "build", &standalone_full_json, &err_out, None, heap)
            .expect("expand standalone full json")
        {
            JsonSpecExpansion::Expanded(synth) => {
                let parsed = flags(&synth).expect("expanded standalone full args must parse cleanly");
                assert_eq!(
                    parsed.emit,
                    Some(blaze_api::EmitMode::Standalone {
                        link: blaze_api::LinkMode::Full,
                        lto: blaze_api::LtoMode::Full,
                    })
                );
                assert_eq!(parsed.lto_mode, Some(blaze_api::LtoMode::Full));
                assert!(parsed.release);
            }
            JsonSpecExpansion::Passthrough | JsonSpecExpansion::ReportedError => panic!("expected Expanded for valid standalone full BuildSpec JSON"),
        }

        let bad_args = make_args(&["blaze", "build", r#"{"emit":"lazy","bogus":1}"#]);
        let outcome = expand_json_spec_args(&cx, "build", &bad_args, &err_out, None, heap).expect("bad json");
        assert!(matches!(outcome, JsonSpecExpansion::ReportedError));
        let rendered_err = std::string::String::from_utf8(
            io.script(|host| host.err.clone()).expect("a simulated host"),
        )
        .expect("UTF-8");
        assert!(rendered_err.contains("invalid `build` JSON spec"), "{rendered_err}");
        assert!(rendered_err.contains("blaze eval"), "{rendered_err}");

        // 3. `Target::Packages` in `rpc_plan` dispatches ONE batched invocation with multiple `-p`.
        let alloc = heap.alloc();
        let multi = blaze_api::decode_request_json(
            r#"{"cmd":"check","target":{"kind":"packages","names":["blaze-api","blaze-repl"]}}"#,
            alloc,
        )
        .expect("decode multi-package check");
        let plan = rpc_plan(&multi, alloc).expect("plan multi-package check");
        assert!(plan.argv.as_slice().windows(2).any(|w| w == ["-p", "blaze-api"]));
        assert!(plan.argv.as_slice().windows(2).any(|w| w == ["-p", "blaze-repl"]));
    }
}
