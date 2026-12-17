//! `blaze build [dir] [-p pkg] [--bin name] [-o output_path] [--jit | --aot-experimental]`:
//! builds a slot-based JIT + persisted PGO launcher binary or a standalone native executable.
//! Cross-target and Windows ARM64 builds default to standalone export (`--emit=standalone`).
//!
//! Lifecycle & CAS-root map:
//! ```text
//! command() -> check_for_start() -> run_package::pick()
//!   |
//!   +-> BuildMode::JitOnCall (default / --jit)  [jit.rs]
//!   |     probe RunIds + cached NativeImage + BPG1 PGO
//!   |     -> JitRootBudget::commit_boot_only (linear 1x keep_program under JIT_BUILD_SHAPE:
//!   |          ids_table, native_cas, pgo)
//!   |     -> pin_jit_cert_roots (.answer/.reach*) + O(1) renew_program(launch descriptor) + keep_toolchain
//!   |     -> clone/patch blaze-launcher binary + fast Mach-O ad-hoc re-sign
//!   |
//!   +-> BuildMode::StandaloneAot (--aot-experimental)
//!         standing.map_all -> StoreMapped -> body_ids -> ReadableRunIds
//!         -> WalkInputs/WalkState -> run_export_walk_phase [walk.rs, walk_cache.rs]
//!         -> run_export_lto_phase [lto.rs] -> emit_tls_specials_if_row_present
//!         -> checkpoint_export_roots (BUILD_SHAPE + toolchain roots)
//!         -> assemble_export_rows [assemble.rs] (fused parallel TLS detection) -> link_export_program [link.rs] -> atomic publish
//! ```

mod assemble;
mod bundle;
pub(crate) use blaze_cli_pgo::bundle_hot;
mod completeness;
mod error;
mod jit;
mod link;
mod lto;
mod walk;
pub(crate) mod walk_cache;
#[cfg(test)]
mod tests;

pub use error::{ExportCliError, OutputPathIssue};
pub(crate) use bundle_hot::BundleScope;
pub(crate) use error::owned_fmt as owned_fmt_err;
pub(crate) use walk_cache::build_program_shape;

use core::fmt;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_export::{ExportError, ExportLinkTimes, Exported, Panic, Profile, RecordsProgramIn, RunnerError, RunnerErrorKind};
use blaze_ladder::body_ids::Scratch;
use blaze_ladder::front2::program::lazy::{SharedLazyFrontHandle, SharedLazyFrontStats};
use blaze_ladder::run::closure::SharedTyping;
use blaze_ladder::run::make_one::EmitMode;
use blaze_ladder::run::make_one::export_lto::ExportLtoTimes;
use blaze_ladder::run::special::run_roots;
use blaze_manifest::layout::profile::BuiltinProfile;
use blaze_own::{Erased, SharedAlloc, String, Vec};
use blaze_text::{PutDisplay as _, Writes as _, show_with};
use bstd::Cx;
use bstd::entry::Status;
use bstd::fs::Fs;
use bstd::mem::Frame;
use bstd::out::Out;
use bstd::task::{Task, TaskError, TaskWhy};

use crate::body_types::{SyncPackDirs, TreesSeen};
use crate::code_pool::{CodePool, DepBodyIrPool, DepBodyIrRecord, MAX_WORKERS};
use blaze_cli_store_ops::code_store::HomeCodeStore;
use crate::compile_stats::{CompileTopStats, format_top_fn_tables};
use crate::engine_check::{Standing, StoreMapped, check_for_start};
use crate::engine_records::EngineRecords;
use crate::engine_start::{RunProcs, StartError, body_ids, end_procs, start_facts, write_start_profile};
use crate::git_replay::{CommandReplay, ReplayCommandKind, ReplayVerdict};
use crate::guarded::format_into;
use crate::graph::TargetTriple;
use crate::job_texts::ProcsByNeed as _;
use crate::phases::Phases;
use crate::{CliError, run_names, run_package};

use assemble::{assemble_export_rows, emit_tls_specials_if_row_present};
use error::{Ignore, box_err, owned_fmt};
use jit::{build_jit_program, print_jit_summary};
use link::{
    DeltaLinkReport, EmittedOverlay, OutputIoWorkerError, emit_bzov01_overlay_for_program,
    link_export_program, select_incremental_layout, write_export_outputs,
    write_export_outputs_slices_send,
};
pub(crate) use link::SLOTS_SIDECAR_SUFFIX;
use lto::{ResolvedBpg1, run_export_lto_phase};
use walk::{
    ExportWalkCounts, WalkInputs, WalkState, entry_of_roots, report_unbuilt_stubs,
    run_export_walk_phase, seed_export_walk_roots,
};
use walk_cache::{
    EXPORT_VERIFIED_DOMAIN, RowOutcome, WALK_ROW_SCRATCH_FRAME,
    WalkEdgeRecorder, build_program_shape_for_target, checkpoint_export_roots, export_lto_machine,
};

/// Virtual reservation for the export bump frame (native C image layout and long-lived
/// `ProgramIn` slices: symbol names, materialized positionless records, and datum word/outside
/// tables). On 64-bit platforms `Frame::with_reserve` reserves virtual address space only (zero
/// physical pages / zero RSS until touched), so 16 GiB prevents premature bump exhaustion on
/// 100k+ function binaries (`blaze-cli`, `reth`, `tempo`) while transient walk, LTO, assemble,
/// and delta-link buffers live on resettable scratch frames or `Heap`/`SharedAlloc`.
const EXPORT_FRAME_RESERVE: usize = 16 << 30;

/// A specified executable path, or a binary name under the requested output directory.
/// Derive the executable suffix from the target even when cross-compiling. Preserve explicit `-o`.
pub(crate) fn output_path_in<'f>(
    flags: &crate::Flags<'_>,
    target: TargetTriple,
    bin: &str,
    frame: &'f Frame,
) -> Option<&'f str> {
    if let Some(path) = flags.output {
        return Some(frame.alloc_str(path));
    }
    let suffix = if matches!(target.object_format(), crate::graph::ObjectFormat::CoffPe32Plus)
        && !bin.rsplit_once('.').is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("exe"))
    {
        ".exe"
    } else {
        ""
    };
    let out_dir = flags.out_dir.map(|dir| {
        if cfg!(windows) { dir.trim_end_matches(['/', '\\']) } else { dir.trim_end_matches('/') }
    });
    if flags.multi_target_count() > 1 {
        let dir = out_dir.unwrap_or("target/blaze");
        let triple = target.as_str();
        return Some(blaze_own::text::format(frame, core::format_args!("{dir}/{triple}/{bin}{suffix}")).into_bump_str());
    }
    if let Some(dir) = out_dir {
        return Some(blaze_own::text::format(frame, core::format_args!("{dir}/{bin}{suffix}")).into_bump_str());
    }
    if suffix.is_empty() {
        return None;
    }
    Some(blaze_own::text::format(frame, core::format_args!("{bin}{suffix}")).into_bump_str())
}

/// Validates CLI flags specific to `blaze export`.
fn check_export_flags(flags: &crate::Flags<'_>) -> Result<(), CliError> {
    if flags.fix.is_some() {
        return Err(CliError::Usage("--fix is `blaze check`'s"));
    }
    if flags.each {
        return Err(CliError::Usage("--each is `blaze check`'s"));
    }
    if !flags.grants.is_empty() || !flags.raw_grants.is_empty() || !flags.grants_specs.is_empty() || !flags.program.is_empty() {
        return Err(CliError::Usage("--grant/--grants and the words after `--` are `blaze run`'s"));
    }
    if flags.open == blaze_run::viewer::OpenExplore::Open {
        return Err(CliError::Usage("--open is `blaze run`'s"));
    }
    if flags.compile_all && flags.aot_experimental {
        return Err(CliError::Usage(
            "pass either --compile-all or --aot-experimental, not both (`--compile-all` eagerly compiles JIT code records without AOT linking)",
        ));
    }
    if flags.compile_all
        && (flags.target_triple()? == TargetTriple::Aarch64PcWindowsMsvc
            || flags.targets().contains(&TargetTriple::Aarch64PcWindowsMsvc))
    {
        return Err(CliError::Usage(
            "Windows ARM64 has no JIT launcher for `--compile-all` or `--emit=precompiled`; use `--emit=standalone`",
        ));
    }
    if flags.bundle.is_some() && flags.aot_experimental {
        return Err(CliError::Usage(
            "pass either --bundle=<hot|all> or --aot-experimental, not both",
        ));
    }
    if flags.opt_all && flags.fast_dev {
        return Err(CliError::Usage("pass either --opt-all or --fast-dev, not both"));
    }
    if flags.opt_all && !flags.aot_experimental {
        return Err(CliError::Usage("--opt-all requires --aot-experimental"));
    }
    Ok(())
}

/// Build output mode selected for `blaze build`:
/// - default / `--jit` host build (primary): fast slot-based JIT + persisted PGO launcher binary (no whole-program walk/LTO/link).
/// - `--emit=standalone`, cross-target, or Windows ARM64: native Mach-O/ELF/PE export with LTO + persisted PGO.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BuildMode {
    JitOnCall,
    StandaloneAot,
}

/// Windows ARM64 needs the PE loader for static TLS. Use standalone export for the
/// default build and diagnose explicit launcher requests before starting compilation.
fn select_build_mode(target: TargetTriple, jit: bool, aot_experimental: bool, release: bool) -> Result<BuildMode, CliError> {
    if jit && aot_experimental {
        return Err(CliError::Usage("pass either --jit or --aot-experimental, not both"));
    }
    if !jit && !aot_experimental && release {
        return Err(CliError::Usage(
            "`--release` alone is deprecated on `blaze build`: pass `--emit=standalone` or `--aot-experimental` for standalone AOT export",
        ));
    }
    if jit && !target.is_host() {
        return Err(CliError::Usage(
            "`--jit` runs on the host launcher and cannot cross-compile; omit `--jit` or pass `--aot-experimental` with `--target <TRIPLE>`",
        ));
    }
    if jit && target == TargetTriple::Aarch64PcWindowsMsvc {
        return Err(CliError::Usage(
            "Windows ARM64 has no launcher for `--jit`; use `--emit=standalone`",
        ));
    }
    if aot_experimental || !target.is_host() || target == TargetTriple::Aarch64PcWindowsMsvc {
        Ok(BuildMode::StandaloneAot)
    } else {
        Ok(BuildMode::JitOnCall)
    }
}

/// Reports one live progress snapshot for `blaze build`'s compiling / LTO / linking stages
/// without allocating (stack arrays only).
fn report_build_activity(
    watch: &dyn blaze_screen::Watch,
    verb: &'static str,
    bin: &str,
    progress: Option<(usize, usize)>,
    active: usize,
    hint: &'static str,
    elapsed_ms: u64,
) {
    let items = [blaze_screen::ActiveItemRef { label: bin, elapsed_ms }];
    let groups = [blaze_screen::ActiveGroupRef {
        kind: blaze_screen::WorkKind::Blaze,
        items: &items,
        extra: 0,
    }];
    let progress = progress.map(|(done, total)| {
        (
            u32::try_from(done).unwrap_or(u32::MAX),
            u32::try_from(total).unwrap_or(u32::MAX),
        )
    });
    watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
        verb,
        progress,
        active: u32::try_from(active.max(1)).unwrap_or(u32::MAX),
        hint: Some(hint),
        groups: &groups,
    }));
}

/// Top-level `blaze build` command entry point, dispatched from `main.rs`.
#[expect(clippy::too_many_arguments, reason = "top-level command entry: each argument one capability extracted at main")]
pub(crate) fn command(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &Fs,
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
    let mut packages = blaze_run::guarded::GuardedVec::new_in(cx.frame().arena().alloc());
    let mut flags = crate::parse_flags(args, |name| packages.push(name))?;
    check_export_flags(&flags)?;
    let target = flags.target_triple()?;
    if flags.bundle.is_some()
        && (flags.aot_experimental || !target.is_host() || flags.multi_target_count() > 1 || !cfg!(unix))
    {
        return Err(CliError::Usage(
            "--bundle=<hot|all> requires the Unix host launcher and cannot be combined with --aot-experimental",
        ));
    }
    let mode = select_build_mode(target, flags.jit, flags.aot_experimental, flags.release)?;
    if mode == BuildMode::JitOnCall && flags.lto_mode.is_some() {
        return Err(CliError::Usage(
            "`--lto` requires standalone AOT mode (`--emit=standalone` or `--aot-experimental`)",
        ));
    }
    for &target in flags.targets().iter().skip(1) {
        let m = select_build_mode(target, flags.jit, flags.aot_experimental, flags.release)?;
        if m == BuildMode::JitOnCall && flags.lto_mode.is_some() {
            return Err(CliError::Usage(
                "`--lto` requires standalone AOT mode (`--emit=standalone` or `--aot-experimental`)",
            ));
        }
    }
    let failure_policy = flags
        .failure_policy
        .unwrap_or(crate::code_pool::FailurePolicy::KeepGoing);
    if !flags.quiet {
        crate::print_blaze_version_with_policy(cx, out, failure_policy)?;
        if target == TargetTriple::Aarch64PcWindowsMsvc && target.is_host() && !flags.aot_experimental {
            err.line(cx, "note: Windows ARM64 builds a standalone executable by default")?;
        }
        if flags.emit.is_none()
            && (flags.aot_experimental
                || flags.compile_all
                || flags.bundle == Some(BundleScope::All))
        {
            let preferred = if flags.aot_experimental {
                "--emit=standalone"
            } else if flags.compile_all {
                "--emit=precompiled"
            } else {
                "--emit=bundle"
            };
            err.line(
                cx,
                format_args!(
                    "note: prefer `blaze build {preferred}` (or `blaze eval 'crates...build(.{{ emit: ... }})'` for multi-crate pipelines)"
                ),
            )?;
        }
        if flags.aot_experimental && flags.release && flags.emit.is_none() {
            err.line(
                cx,
                "warning: `--release` is redundant with `--aot-experimental` (use `--emit=standalone --release` or `emit: Standalone { link: Full }`)",
            )?;
        }
        if flags.aot_experimental
            && flags.release
            && !flags.incremental_link
            && !matches!(flags.link_mode, Some(blaze_api::LinkMode::Incremental))
        {
            err.line(
                cx,
                "note: `--release` selects compact zero-overhead direct-call AOT layout (pass `--incremental-link` or `--emit=standalone:incremental` to retain padded-slot incremental patching)",
            )?;
        }
    }
    let select = run_package::Select { test_packages: packages.as_slice(), ..flags.select };
    if flags.multi_target_count() == 1 {
        return build_target(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap, &flags, select, target, mode, failure_policy, None);
    }

    let mut session = crate::multi_target::Session::new(flags.multi_target_count(), heap, clock);
    let result: Result<Status, CliError> = (|| {
        for (index, &target) in flags.targets.as_slice().iter().enumerate() {
            if index > 0 {
                phases.reset();
            }
            flags.active_target = Some(target);
            let mode = select_build_mode(target, flags.jit, flags.aot_experimental, flags.release)?;
            let _target = session.enter_target(index);
            let status = build_target(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap, &flags, select, target, mode, failure_policy, Some(&mut session.store))?;
            if status != Status::OK {
                return Ok(status);
            }
        }
        Ok(Status::OK)
    })();
    let finished = session.finish(cx, phases, err);
    let status = match (result, finished) {
        (Ok(status), Ok(())) => status,
        (Err(error), Ok(())) | (Ok(_), Err(error)) => return Err(error),
        (Err(error), Err(finish_error)) => {
            #[derive(Clone, Copy)]
            struct BuildAlreadyFailed;

            impl bstd::error::Why for BuildAlreadyFailed {
                fn id(self) -> &'static str {
                    "build-already-failed: the build error takes precedence over the store teardown error"
                }
            }

            bstd::error::ignored(finish_error, BuildAlreadyFailed);
            return Err(error);
        }
    };
    if flags.stats {
        phases.write_multi_target_stats(cx, err)?;
    }
    Ok(status)
}

#[expect(clippy::too_many_arguments, reason = "one target's build with the same capabilities as the command edge")]
fn build_target(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &crate::Flags<'_>,
    select: run_package::Select<'_>,
    target: TargetTriple,
    mode: BuildMode,
    failure_policy: crate::code_pool::FailurePolicy,
    shared_store: Option<&mut Option<crate::store::Opened>>,
) -> Result<Status, CliError> {
    let started_ns = phases.now();
    let stats = flags.stats;
    let multi = shared_store.is_some();
    // A standalone artifact carries no live launcher/store references. Its PGO and checked
    // inputs are included after standing has opened and validated their current snapshots.
    let replay = if mode == BuildMode::StandaloneAot
        && flags.emit_stream_bundle.is_none()
        && !multi
        && flags.output.is_some()
    {
        CommandReplay::open(cx, args, fs, env, host, rng, flags, ReplayCommandKind::Build)
    } else {
        None
    };
    let view = flags.view.unwrap_or(blaze_report::frame::plain::View::Person);
    let status_every = flags.status_every.map(|s| core::time::Duration::from_secs(u64::from(s.get())));
    let line = crate::run_line::LineOpts::from_env(env, err, flags.color, blaze_screen::Command::Build, view, status_every.is_some())?;
    let line = crate::run_line::LineOpts { live: line.live && !flags.quiet, ..line };
    let profile_tag = match mode {
        BuildMode::StandaloneAot => "aot",
        BuildMode::JitOnCall => "jit",
    };
    let init_target_name = select.bin.or(select.package);
    let lined = crate::run_line::watched_build(cx, err, clock, line, status_every, flags.quiet, |watch, bg| {
        let init_target = match init_target_name {
            Some(name) => blaze_own::text::format(cx.frame(), core::format_args!("{name} ({profile_tag})")),
            None => blaze_own::text::format(cx.frame(), core::format_args!("({profile_tag})")),
        };
        watch.see(blaze_screen::Step::Target(init_target.as_str()));
        watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Checking));
        let bg_live = if status_every.is_none() && bg.paths() { Some(bg) } else { None };
        let scope = match mode {
            BuildMode::JitOnCall => crate::engine_check::StartScope::Bin(select),
            BuildMode::StandaloneAot => crate::engine_check::StartScope::Export(select),
        };
        let check_phase = crate::code_pool::enter_active_phase(
            crate::code_pool::BuildPhase::Check,
            1,
            "engine_check",
        );
        check_for_start(cx, Some(args), fs, env, net, host, rng, err, err, phases, heap, flags, true, scope, bg_live, shared_store, |standing, phases, _rng| {
            drop(check_phase);
            let (root, frame) = (standing.checkout, standing.frame);
            if let Some(status) = crate::engine_check::check_blocks_start(standing.errors, standing.failures, standing.status, true) {
                write_start_profile(cx, root, phases, frame)?;
                watch.see(blaze_screen::Step::Says);
                return Ok(status);
            }
            let select = run_package::Select { member: standing.member, ..select };
            let picked = match standing.picked {
                Some(picked) => picked,
                None => run_package::pick(cx, root, select, frame)?,
            };
            crate::check_cancelled()?;
            let picked_target = if multi {
                blaze_own::text::format(frame, core::format_args!("{} ({profile_tag}, {})", picked.bin, target.as_str()))
            } else {
                blaze_own::text::format(frame, core::format_args!("{} ({profile_tag})", picked.bin))
            };
            watch.see(blaze_screen::Step::Target(picked_target.as_str()));
            let output_flag = output_path_in(flags, target, picked.bin, frame);
            let bundle_dir = flags.emit_stream_bundle.map(|dir| {
                if multi {
                    blaze_own::text::format(frame, core::format_args!("{}/{}", dir.trim_end_matches('/'), target.as_str())).into_bump_str()
                } else {
                    dir
                }
            });
            match mode {
                BuildMode::JitOnCall => {
                    // build_jit_program doesn't lock internally. Even without a stream bundle,
                    // launcher reuse, direct cloning and write_executable must exclude AOT
                    // and replay writers. The call is the narrowest publication boundary here.
                    let output = link::LockedOutput::acquire(cx, fs, output_flag.unwrap_or(picked.bin), heap)?;
                    let summary = build_jit_program(
                        cx,
                        standing,
                        &picked,
                        fs,
                        host,
                        Some(output.path()),
                        flags.compile_all,
                        flags.bundle,
                        flags.fast_dev,
                        failure_policy,
                        flags.pgo_profile,
                        phases,
                        watch,
                    )?;
                    let stream = match bundle_dir {
                        Some(dir) => Some((dir, output.snapshot(cx, fs, frame, heap)?)),
                        None => None,
                    };
                    drop(output);
                    if let Some((bundle_dir, artifact)) = stream {
                        emit_built_stream_bundle(cx, fs, bundle_dir, &picked, target, artifact.as_slice(), flags.quiet, out, frame)?;
                    }
                    phases.multi_target = crate::multi_target::active_stats();
                    write_start_profile(cx, root, phases, frame)?;
                    watch.see(blaze_screen::Step::Says);
                    let wall_ns = phases.since(started_ns);
                    print_jit_summary(cx, &summary, wall_ns, stats, out, err)?;
                    Ok(Status::OK)
                }
                BuildMode::StandaloneAot => {
                    let link_mode = if flags.incremental_link {
                        blaze_api::LinkMode::Incremental
                    } else {
                        flags.link_mode.unwrap_or_else(|| {
                            blaze_api::LinkMode::default_for_profile(if flags.release {
                                blaze_api::Profile::Release
                            } else {
                                blaze_api::Profile::Dev
                            })
                        })
                    };
                    let incremental_layout = match link_mode {
                        blaze_api::LinkMode::Incremental => select_incremental_layout(false, true),
                        blaze_api::LinkMode::Full => select_incremental_layout(true, false),
                    };
                    let lto_mode = flags.lto_mode.unwrap_or(blaze_api::LtoMode::Thin);
                    let replay = replay.map(|replay| replay.with_workers(standing.workers));
                    let capture = match bundle_dir {
                        Some(dir) => Some(ExportCapture::Stream(dir)),
                        None => replay.as_ref().map(ExportCapture::Replay),
                    };
                    let Some(mut summary) = export_program(
                        cx, standing, &picked, fs, output_flag, target, flags.opt_all, flags.fast_dev,
                        failure_policy, incremental_layout, link_mode, lto_mode, flags.pgo_profile,
                        started_ns, phases, bg, capture,
                    )? else {
                        write_start_profile(cx, root, phases, frame)?;
                        watch.see(blaze_screen::Step::Says);
                        if let (false, Some(output)) = (flags.quiet, output_flag) {
                            out.line(cx, format_args!("built {output} (replayed)"))?;
                        }
                        return Ok(Status::OK);
                    };
                    if let Some((bundle_dir, artifact)) = summary.stream.take() {
                        emit_built_stream_bundle(cx, fs, bundle_dir, &picked, target, artifact.as_slice(), flags.quiet, out, frame)?;
                    }
                    phases.multi_target = crate::multi_target::active_stats();
                    write_start_profile(cx, root, phases, frame)?;
                    watch.see(blaze_screen::Step::Says);
                    let wall_ns = phases.since(started_ns);
                    print_summary(cx, &summary, phases.top_compile.as_ref(), wall_ns, stats, out, err, frame)?;
                    Ok(Status::OK)
                }
            }
        })
    });
    lined.map_err(CliError::RunLine)?
}

/// Emits a canonical `BZST01` streaming bundle from the completed executable snapshot and writes
/// `monorepo-index.bzmi` into `bundle_dir` (`blaze build --emit-stream-bundle <DIR>`).
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and build metadata at command edge (rule 75)")]
fn emit_built_stream_bundle(
    cx: &Cx,
    fs: &Fs,
    bundle_dir: &str,
    picked: &run_package::Program<'_>,
    target: TargetTriple,
    artifact_bytes: &[u8],
    quiet: bool,
    out: &Out,
    frame: &Frame,
) -> Result<(), CliError> {
    let target_triple = target.as_str();
    let emitted = crate::prebuilt_run::emit_stream_bundle_to_dir(
        cx,
        fs,
        bundle_dir,
        picked.package,
        picked.bin,
        target_triple,
        artifact_bytes,
        &[],
        frame,
    )?;
    if !quiet {
        let mut msg = blaze_own::fixed::FixedString::<256>::new();
        use blaze_text::Writes as _;
        let _ = msg
            .str("emitted BZST01 stream bundle ")
            .str(picked.bin)
            .str("-")
            .str(target_triple)
            .str(" (")
            .int(emitted.chunk_count)
            .str(" chunks, startup=")
            .int(emitted.startup_bytes)
            .str("B, total=")
            .int(emitted.total_bytes)
            .str("B) -> ")
            .str(bundle_dir)
            .str("\n");
        out.write_all(cx, msg.as_bytes()).map_err(CliError::Out)?;
    }
    Ok(())
}

/// Wall-clock phase durations (in nanoseconds) recorded across one `blaze build` / `blaze export`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct ExportPhaseTimes {
    front_ns: u64,
    verify_ns: u64,
    walk_ns: u64,
    lto_ns: u64,
    link_ns: u64,
    lto_times: ExportLtoTimes,
    assemble_ns: u64,
    link_times: ExportLinkTimes,
    io_ns: u64,
}

/// A stream bundle requires a fresh link and therefore excludes replay.
enum ExportCapture<'a> {
    Replay(&'a CommandReplay),
    Stream(&'a str),
}

/// Summary metrics and any requested snapshot, independent of the output lock.
struct ExportSummary<'f> {
    output: &'f str,
    stream: Option<(&'f str, bstd::mem::Bytes<'f>)>,
    exported: Exported,
    data_count: usize,
    tls_count: usize,
    compiled: usize,
    cached: usize,
    edge_cache_hits: usize,
    unkeyed: usize,
    stubs: usize,
    lto_bodies: usize,
    lto_inlined: usize,
    lto_hot: usize,
    delta_report: DeltaLinkReport,
    phase_times: ExportPhaseTimes,
    shared_front_stats: SharedLazyFrontStats,
    completeness: completeness::Stats,
    eager_target_bodies_skipped: usize,
    bodies_checked: usize,
    bodies_skipped_unreachable: usize,
    phase_telemetry: Option<crate::code_pool::PhaseSnapshot>,
}

/// Validate contiguous export partitions before handing disjoint slices to workers.
pub(crate) fn validate_splits(buf_len: usize, splits: &[usize], results_len: usize) -> Result<(), RunnerError> {
    if splits.first() != Some(&0) || splits.last() != Some(&buf_len)
        || !splits.windows(2).all(|pair| matches!(pair, [a, b] if a <= b))
        || results_len < splits.len().saturating_sub(1)
    {
        return Err(RunnerError {
            scope: "export", task: "invalid slice partition", kind: RunnerErrorKind::Failed,
        });
    }
    Ok(())
}

pub(crate) fn runner_error(error: TaskError) -> RunnerError {
    let kind = match error.why {
        TaskWhy::Failed(_) => RunnerErrorKind::Failed,
        TaskWhy::Panicked(_) => RunnerErrorKind::Panicked,
        TaskWhy::OutOfMemory(_) => RunnerErrorKind::OutOfMemory,
        TaskWhy::Unended { .. } => RunnerErrorKind::Unended,
    };
    RunnerError { scope: error.scope, task: error.task, kind }
}

/// Eager `and` drains every handle while retaining the first failure. The caller
/// must join the owning scope before propagating this result.
pub(crate) fn join_export_workers(
    cx: &Cx,
    handles: Vec<Task<'_, ()>, SharedAlloc<'static>>,
) -> Result<(), TaskError> {
    let mut joined = Ok(());
    for handle in handles {
        joined = joined.and(handle.join(cx));
    }
    joined
}

fn export_task_result<T>(
    joined: Result<T, TaskError>,
    settled: Result<(), TaskError>,
    what: &'static str,
    heap: &'static blaze_own::Heap,
) -> Result<T, CliError> {
    joined.and_then(|value| settled.map(|()| value)).map_err(|why| {
        box_err(ExportCliError::Export(ExportError::Runner { what, error: runner_error(why) }), heap)
    })
}

/// Independent front-phase disk I/O prefetched concurrently with `map_all` / `export_native_for` /
/// `body_ids` in `export_program` (`Max`, never `Sum`, Rule 100): single-pass
/// manifest parse (unless already checked before the graph) plus optional external PGO read.
struct ExportStartupPrefetch {
    settings: Result<crate::engine_start::ProfileSettings, crate::engine_start::StartupPrefetchError>,
    ext_pgo: Result<Option<Vec<u8, SharedAlloc<'static>>>, crate::engine_start::StartupPrefetchError>,
}

fn prefetch_export_startup(
    cx: &Cx,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    profile: crate::engine_start::ProgramProfile<'_>,
    fs: &Fs,
    pgo_profile: Option<&str>,
    heap: &'static blaze_own::Heap,
    frame: &Frame,
) -> ExportStartupPrefetch {
    let settings = profile.read(cx, root, frame).map_err(crate::engine_start::StartupPrefetchError::from_cli);
    let ext_pgo = match pgo_profile {
        Some(ext_path) => crate::pgo_store::load_external_blzpgo(cx, fs, ext_path, frame)
            .map(|(bytes, _digest)| {
                let mut copied = Vec::with_capacity_in(bytes.len(), heap.shared());
                copied.extend_from_slice(bytes.as_slice());
                Some(copied)
            })
            .map_err(crate::engine_start::StartupPrefetchError::from_cli),
        None => Ok(None),
    };
    ExportStartupPrefetch { settings, ext_pgo }
}

/// Loads any cross-run persisted `BPG1` PGO profile recorded by prior JIT runs under the
/// checkout-path-free `build_shape` key, optionally lattice-merging pre-read external `--pgo-profile`
/// `.blzpgo` bytes, and roots both pointer and record in `dep_typed_program`.
#[inline(never)]
fn load_export_pgo<'m, D: blaze_core::Driver>(
    lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    build_shape: blaze_ids::ContentId,
    prefetched_ext_pgo: Option<&[u8]>,
    dep_typed_program: &mut crate::guarded::Scratch<'_, blaze_cas::Key>,
    heap: &'static blaze_own::Heap,
) -> Result<Option<ResolvedBpg1<'m, 'static>>, CliError> {
    let pgo_ptr_key = crate::pgo_store::pgo_ptr_key(build_shape);
    let existing = match crate::pgo_store::load_pgo(lent, &pgo_ptr_key) {
        Ok(Some((pgo_rec_key, pgo_bytes))) => {
            with alloc = heap.alloc() { dep_typed_program.push(pgo_ptr_key); }
            with alloc = heap.alloc() { dep_typed_program.push(pgo_rec_key); }
            Some(pgo_bytes)
        }
        Ok(None) => None,
        Err(why) => return Err(box_err(ExportCliError::Pgo(why), heap)),
    };
    if let Some(ext_bytes) = prefetched_ext_pgo {
        let merged = crate::pgo_store::merge_bpg1_with_blzpgo(
            existing,
            ext_bytes,
            blaze_lir::portable_pgo::SourceBucketWeights::DEFAULT,
            heap.alloc(),
        )
        .map_err(|why| box_err(ExportCliError::Pgo(why), heap))?;
        return Ok(Some(ResolvedBpg1::Encoded(merged)));
    }
    Ok(existing.map(ResolvedBpg1::Original))
}

/// Runs Lane A (whole-program reachability walk + codegen) and, under
/// [`crate::engine_check::CheckDemand::AllWorkspaceBodies`], Lane B (target-package completeness
/// drain) concurrently over one shared `SharedLazyFront` singleflight cache. Under
/// [`crate::engine_check::CheckDemand::ReachableFromEntry`] (default for `blaze build`), Lane A
/// already checks every body reachable from `run_roots` (`main`, `#[start]`, `#[no_mangle]`,
/// `#[export_name]`, `#[used]`, `#[global_allocator]`, `#[panic_handler]`), skipping dead bodies.
fn run_walk_and_completeness<'r, 'f, 'p, 'n, 's, 'a, 'm, D: blaze_core::Driver>(
    walk_inputs: &WalkInputs<'r, 'f, 'p, 'n, 's>,
    walk_state: &mut WalkState<'a, 'm, 'n, D>,
    package: &'r str,
    defer_target_bodies: bool,
    demand: crate::engine_check::CheckDemand<'r>,
    err: &'r Out,
) -> Result<(completeness::Stats, u64), CliError> {
    let cx = walk_inputs.cx;
    let heap = walk_inputs.heap;
    let completeness_error = |shown| box_err(ExportCliError::Completeness { shown }, heap);
    let drain_all_target_bodies =
        defer_target_bodies && matches!(demand, crate::engine_check::CheckDemand::AllWorkspaceBodies);
    let drain = completeness::Drain {
        root: walk_inputs.root,
        crates: walk_inputs.crates,
        package,
        shared: walk_inputs.shared_front,
        impl_shelf: walk_inputs.impl_shelf,
        err,
        heap,
    };
    let overlap = drain_all_target_bodies && cx.workers() > 1;
    // The runner is coordinator-owned. Resolve it only for a graph with proc macros,
    // then lend the same answer to the walk and the drain.
    let runner = if drain_all_target_bodies {
        walk_inputs.list.macros().next().map(|_| walk_inputs.maker_procs.procs())
    } else {
        None
    };
    let (completeness, walk_result) = if overlap {
        let scope = cx.scope();
        let drain_ref = &drain;
        let drain_task = scope.may_overlap("export: check all target bodies", 256 << 20, move |wcx| {
            match runner {
                Some(runner) => {
                    let supplied = crate::job_texts::MadeOnce::new(|| runner);
                    drain_ref.run(wcx, crate::job_texts::Procs::ByNeed(&supplied))
                }
                None => drain_ref.run(wcx, crate::job_texts::Procs::None),
            }
        });
        let walk_result = run_export_walk_phase(walk_inputs, walk_state);
        let task_error = |why| {
            let shown = error::ErrorText::show(show_with(|out| _ = out.put_display(&why)), cx.frame(), heap.alloc());
            bstd::error::ignored(why, Ignore::KeptAsWords);
            completeness_error(shown)
        };
        let completeness = drain_task.join(cx).map_err(task_error);
        let completeness = match (completeness, scope.join(cx)) {
            (Ok(checked), Ok(())) => Ok(checked),
            (Ok(_), Err(why)) => Err(task_error(why)),
            (Err(why), settled) => {
                if let Err(scope_why) = settled {
                    bstd::error::ignored(scope_why, Ignore::AfterFailure);
                }
                Err(why)
            }
        };
        (completeness, walk_result)
    } else {
        let walk_result = run_export_walk_phase(walk_inputs, walk_state);
        let completeness = if drain_all_target_bodies {
            let drained = match runner {
                Some(runner) => {
                    let supplied = crate::job_texts::MadeOnce::new(|| runner);
                    drain.run(cx, crate::job_texts::Procs::ByNeed(&supplied))
                }
                None => drain.run(cx, crate::job_texts::Procs::None),
            };
            drained.map_err(completeness_error)
        } else {
            Ok(completeness::Stats::default())
        };
        (completeness, walk_result)
    };
    let completeness = completeness.and_then(|checked| {
        if checked.errors != 0 {
            return Err(completeness_error(error::ErrorText::show(
                show_with(|out| _ = out.int(checked.errors).str(" target bodies failed type or borrow checking")),
                cx.frame(),
                heap.alloc(),
            )));
        }
        Ok(checked)
    });
    match (completeness, walk_result) {
        (Ok(checked), walk) => Ok((checked, walk?)),
        (Err(why), walk) => {
            if let Err(walk_why) = walk {
                if let Err(write_err) = err.line(cx, show_with(|out| _ = out.put_display(&walk_why))) {
                    bstd::error::ignored(write_err, Ignore::AfterFailure);
                }
                bstd::error::ignored(walk_why, Ignore::AfterFailure);
            }
            Err(why)
        }
    }
}

/// Core whole-program reachability closure + `blaze_export::export` + atomic write.
#[expect(clippy::too_many_arguments, reason = "build pipeline entry: each argument one handle or selected option")]
fn export_program<'f>(
    cx: &Cx,
    standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    fs: &Fs,
    output_flag: Option<&str>,
    target: TargetTriple,
    opt_all: bool,
    fast_dev: bool,
    failure_policy: crate::code_pool::FailurePolicy,
    incremental_layout: blaze_export::IncrementalLayoutConfig,
    link_mode: blaze_api::LinkMode,
    lto_mode: blaze_api::LtoMode,
    pgo_profile: Option<&str>,
    started_at: bstd::clock::Instant,
    phases: &mut Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
    capture: Option<ExportCapture<'_>>,
) -> Result<Option<ExportSummary<'f>>, CliError> {
    match export_program_core(
        cx,
        standing,
        picked,
        fs,
        output_flag,
        target,
        opt_all,
        fast_dev,
        failure_policy,
        lto_mode,
        pgo_profile,
        started_at,
        phases,
        watch,
        capture,
        ExportOutputMode::Link { incremental_layout, link_mode, profile: BuiltinProfile::Release },
    )? {
        ExportOutcome::Linked(summary) => Ok(Some(summary)),
        ExportOutcome::Replayed => Ok(None),
        ExportOutcome::Overlay(_) => Err(CliError::Text { what: "unexpected overlay outcome in link mode" }),
    }
}

/// Link a temporary executable for a local `run`. Keep the dev profile's panic and
/// overflow behavior and never replay a previously published build into this path.
pub(crate) fn build_run_executable<'f>(
    cx: &Cx,
    standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    launch: &crate::program::Launch<'_>,
    output: &str,
    phases: &mut Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
) -> Result<(), CliError> {
    let target = standing.target;
    let mode = ExportOutputMode::Link {
        incremental_layout: select_incremental_layout(true, false),
        link_mode: blaze_api::LinkMode::Full,
        profile: BuiltinProfile::Dev,
    };
    match export_program_core(
        cx, standing, picked, launch.fs, Some(output), target, false, false,
        crate::code_pool::FailurePolicy::KeepGoing, blaze_api::LtoMode::Thin, launch.pgo_profile,
        phases.now(), phases, watch, None, mode,
    )? {
        ExportOutcome::Linked(_) => Ok(()),
        ExportOutcome::Replayed | ExportOutcome::Overlay(_) => Err(CliError::Text {
            what: "blaze run expected a freshly linked standalone executable",
        }),
    }
}

/// Overlay emission parameters for `blaze patch`.
pub(crate) struct OverlayEmitRequest<'a> {
    pub(crate) target_bin: &'a str,
    pub(crate) slots_path: &'a str,
    pub(crate) overlay_out: &'a str,
    pub(crate) activate_got: bool,
}

/// Checks the workspace, compiles only dirty functions against the warm store, and emits a
/// `BZOV01` GOT-overlay for `req.target_bin`. Returns `Ok(None)` if workspace typecheck failed
/// with reported diagnostics.
#[expect(clippy::too_many_arguments, reason = "top-level overlay command bridge over explicit capabilities")]
pub(crate) fn emit_overlay_for_workspace(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &crate::Flags<'_>,
    select: run_package::Select<'_>,
    req: OverlayEmitRequest<'_>,
) -> Result<Result<EmittedOverlay, Status>, CliError> {
    let target = flags.target_triple()?;
    let started_ns = phases.now();
    let scope = crate::engine_check::StartScope::Export(select);
    check_for_start(
        cx,
        Some(args),
        fs,
        env,
        net,
        host,
        rng,
        err,
        err,
        phases,
        heap,
        flags,
        true,
        scope,
        None,
        None,
        |standing, phases, _rng| {
            let (root, frame) = (standing.checkout, standing.frame);
            if let Some(status) = crate::engine_check::check_blocks_start(
                standing.errors,
                standing.failures,
                standing.status,
                true,
            ) {
                write_start_profile(cx, root, phases, frame)?;
                return Ok(Err(status));
            }
            let select = run_package::Select { member: standing.member, ..select };
            let picked = match standing.picked {
                Some(picked) => picked,
                None => run_package::pick(cx, root, select, frame)?,
            };
            crate::check_cancelled()?;
            match export_program_core(
                cx,
                standing,
                &picked,
                fs,
                Some(req.target_bin),
                target,
                flags.opt_all,
                flags.fast_dev,
                flags.failure_policy.unwrap_or(crate::code_pool::FailurePolicy::KeepGoing),
                flags.lto_mode.unwrap_or(blaze_api::LtoMode::Thin),
                flags.pgo_profile,
                started_ns,
                phases,
                &blaze_screen::Unwatched,
                None,
                ExportOutputMode::Overlay {
                    target_bin: req.target_bin,
                    slots_path: req.slots_path,
                    overlay_out: req.overlay_out,
                    activate_got: req.activate_got,
                },
            )? {
                ExportOutcome::Overlay(report) => Ok(Ok(report)),
                ExportOutcome::Linked(_) | ExportOutcome::Replayed => {
                    Err(CliError::Text { what: "unexpected link outcome in overlay mode" })
                }
            }
        },
    )
}

enum ExportOutputMode<'a> {
    Link { incremental_layout: blaze_export::IncrementalLayoutConfig, link_mode: blaze_api::LinkMode, profile: BuiltinProfile },
    Overlay { target_bin: &'a str, slots_path: &'a str, overlay_out: &'a str, activate_got: bool },
}

enum ExportOutcome<'f> {
    Linked(ExportSummary<'f>),
    Replayed,
    Overlay(EmittedOverlay),
}

#[expect(clippy::too_many_arguments, reason = "build pipeline core: each argument one handle or selected option")]
fn export_program_core<'f>(
    cx: &Cx,
    mut standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    fs: &Fs,
    output_flag: Option<&str>,
    target: TargetTriple,
    opt_all: bool,
    fast_dev: bool,
    failure_policy: crate::code_pool::FailurePolicy,
    lto_mode: blaze_api::LtoMode,
    pgo_profile: Option<&str>,
    started_at: bstd::clock::Instant,
    phases: &mut Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
    capture: Option<ExportCapture<'_>>,
    output_mode: ExportOutputMode<'_>,
) -> Result<ExportOutcome<'f>, CliError> {
    let (frame, heap) = (standing.frame, standing.heap);
    let link_platform = crate::native_image::link_platform(target);
    let Some(platform) = link_platform.export_platform() else {
        return Err(box_err(
            ExportCliError::UnsupportedTarget {
                triple: target.as_str(),
                format: link_platform.object_format().as_str(),
            },
            heap,
        ));
    };
    let output_path: &'f str = match output_flag {
        Some(path) => frame.alloc_str(path),
        None => picked.bin,
    };
    let export_frame = Frame::with_reserve(EXPORT_FRAME_RESERVE, bstd::mem::Tag::Other).map_err(|_| box_err(ExportCliError::Frame, heap))?;
    let export_erased = Erased::new(&export_frame);
    let export_bump = export_erased.bump();
    let alloc = export_bump.alloc();

    let erased = Erased::new(frame);
    let bump = erased.bump();

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Crates));
    let mut read = EngineRecords::new(heap.alloc());
    let seen = TreesSeen::default();
    let pack_dirs = SyncPackDirs::default();
    let root = standing.checkout;
    // The start/export path does not run lints (`Standing::tools` already uses `Lints::NONE`);
    // skip reading/parsing root `Cargo.toml` for unused lint rules, and overlap the single-pass
    // profile manifest parse + external `--pgo-profile` read with `map_all`,
    // `found_answered`, and `export_native_for` (`Max`, never `Sum`, Rule 100).
    let mut facts = start_facts(&standing, fs, phases, crate::lints::Lints::NONE);
    let answered = run_names::FromEngine { graph: standing.graph, names: standing.names };
    let asked = crate::run_ids::Asked::default();
    // Capture active root manifest on the command thread BEFORE spawning worker tasks
    // (`ACTIVE_CLI_SCOPE` is thread-local; Rule 75).
    let profile = match output_mode {
        ExportOutputMode::Link { profile, .. } => profile,
        ExportOutputMode::Overlay { .. } => BuiltinProfile::Release,
    };
    let profile = crate::engine_start::ProgramProfile::for_start(&standing, profile, frame);
    let (front_res, export_prefetch) = {
        let scope = (cx.workers() > 1).then(|| cx.scope());
        let prefetch_handle = scope.as_ref().map(|scope| {
            scope.may_overlap(
                "export: prefetch profile and pgo",
                2 << 20,
                move |wcx: &Cx| -> Result<ExportStartupPrefetch, core::convert::Infallible> {
                    Ok(prefetch_export_startup(wcx, root, profile, fs, pgo_profile, heap, wcx.frame()))
                },
            )
        });
        let front_res = (|| -> Result<_, CliError> {
            // Ensure the store is mapped before reading records: on a warm certificate hit,
            // `engine_check` skipped pool tasks and never triggered `Store::map_all`.
            let _store_mapped: StoreMapped = standing.map_all_for_maintenance(cx)?;
            let at = run_names::program_row(cx, root, &answered, &mut *standing.store, &mut facts, picked.root, heap, frame).map_err(CliError::RunNames)?;
            let owner = run_names::Owner::At(at);
            let found = run_names::found_answered(cx, &answered, owner, &mut *standing.store, &mut facts.bodies, &mut read, heap, frame).map_err(CliError::RunNames)?;
            let program_found = found.program().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
            if let Some(list) = found.list() {
                crate::engine_start::validate_crate_list_invariants(list, bump.alloc()).map_err(|error| {
                    let shown = blaze_own::text::format(frame, core::format_args!("{error}")).as_str().into();
                    bstd::error::ignored(error, Ignore::KeptAsWords);
                    CliError::Start(StartError::BodyIds { shown })
                })?;
            }
            let closure = program_found.closure_in(bump.alloc());

            // Native C image layout & C exports (returns `None` when the program links no C objects or
            // non-system libraries).
            let native_export = crate::engine_native::export_native_for(cx, &mut standing, &closure, watch, &export_frame, export_bump).map_err(|error| {
                let shown = owned_fmt(format_args!("{error}"), frame, heap.alloc());
                bstd::error::ignored(error, Ignore::KeptAsWords);
                box_err(ExportCliError::Native { shown }, heap)
            })?;
            phases.mark_cx(cx, "export_crates", frame);
            Ok((at, owner, found, native_export))
        })();
        let prefetch = match prefetch_handle {
            Some(handle) => handle.join(cx),
            None => Ok(prefetch_export_startup(cx, root, profile, fs, pgo_profile, heap, frame)),
        };
        let settled = match scope {
            Some(scope) => scope.join(cx),
            None => Ok(()),
        };
        (front_res, export_task_result(prefetch, settled, "release profile and PGO prefetch", heap))
    };
    let (at, owner, found, native_export) = match front_res {
        Ok(front) => front,
        Err(front_err) => {
            if let Err(prefetch_err) = export_prefetch {
                bstd::error::ignored(prefetch_err, Ignore::AfterFailure);
            }
            return Err(front_err);
        }
    };
    let export_prefetch = export_prefetch?;
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::BodyIds));
    let list = found.list().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let ids_snap = standing.store.snapshot()?;
    let began_ids = phases.now();
    let ids = body_ids(cx, &mut standing, list, &asked, ids_snap.as_deref(), bump)?;
    let ids_ns = phases.since(began_ids);
    let ids_line = ids.line(&asked, ids_ns);
    phases.mark_cx(cx, "export_body_ids", frame);
    let cert = crate::engine_start::body_ids_cert(standing.root, standing.scope);
    let workspace_id = crate::engine_start::workspace_anchor_id(list, heap.alloc());
    let build_shape = build_program_shape_for_target(picked, workspace_id, list.key(at), target);
    let ids_table = blaze_cas::Key(crate::run_ids::table_key(cert, standing.toolchain, &standing.tools).0);
    let today = crate::start_list::Today {
        certificate: crate::start_list::Certificate::of_answer(&standing),
        name: crate::start_list::ListName::of(&build_shape),
        tables: [ids_table, ids_table],
    };

    let (panic_profile, overflow) = match export_prefetch.settings {
        Ok(v) => v,
        Err(err) => err.into_cli_or(|| profile.read(cx, root, frame))?,
    };
    let prefetched_ext_pgo = match export_prefetch.ext_pgo {
        Ok(v) => v,
        Err(err) => err.into_cli_or(|| match pgo_profile {
            Some(ext_path) => crate::pgo_store::load_external_blzpgo(cx, fs, ext_path, frame).map(|(bytes, _)| {
                let mut copied = Vec::with_capacity_in(bytes.len(), heap.shared());
                copied.extend_from_slice(bytes.as_slice());
                Some(copied)
            }),
            None => Ok(None),
        })?,
    };
    let panic_ladder = blaze_ladder::panic_strategy::of_profile(panic_profile);
    let export_panic = match panic_profile {
        blaze_manifest::layout::panic::ProfilePanic::Unwind => Panic::Unwind,
        blaze_manifest::layout::panic::ProfilePanic::Abort => Panic::Abort,
    };
    let Some(isa) = target.emit_isa() else {
        return Err(box_err(
            ExportCliError::UnsupportedTargetCodegen {
                triple: target.as_str(),
                abi: target.abi().as_str(),
            },
            heap,
        ));
    };
    let producer = standing.producers.get::<blaze_ids::producer::CodeBuilder>();
    let builder = crate::run_parent::builder_for(picked.edition, overflow, panic_ladder, producer, isa)
        .map_err(|why| box_err(ExportCliError::Builder(why), heap))?;

    let walk_front = standing.take_walk_front(&ids)?;
    let lent = standing.lent;
    let typed = crate::engine_body_record::TypedFrom { cx, lent, records: standing.records(), alloc: heap.alloc() };
    let env = &facts.fetch_env;
    let sdk = standing.sdk_for_procs();
    let probes = standing.probes_for_procs();
    let inputs = RunProcs { cx, root, snapshot: found.snapshot(), graph: standing.graph, env, sdk, probes, scripts_producer: standing.producers.get::<blaze_ids::producer::Scripts>(), frame, names: standing.names, reflect_patches: standing.reflect_patches };
    let maker_procs = crate::job_texts::MadeOnce::new(|| inputs.make());
    let procs = crate::job_texts::Procs::ByNeed(&maker_procs);

    let scope_records = crate::front_load::ScopeRecords::new(found.snapshot(), blaze_world::crate_list::CrateGraph::len(list), heap);
    let impl_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource> = Some(standing.impl_shelf);
    let crates = run_names::crates_of_by_need(cx, &found, owner, &mut *standing.store, &mut facts.bodies, &mut read, &scope_records, env, &pack_dirs, frame, heap).map_err(CliError::RunNames)?;
    let names = run_names::names_in(cx, root, crates, procs, &seen, impl_shelf, frame).map_err(|why| CliError::RunNames(why.into()))?;

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Roots));
    let export_items: &[blaze_id::ItemKey] = native_export.items.as_slice();
    let roots = run_roots(names.records, names.lang_crates, builder.settings.panic, export_items, names.frame, heap.alloc(), alloc).map_err(|why| {
        box_err(
            ExportCliError::Roots { shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
            heap,
        )
    })?;

    let entry = entry_of_roots(&roots);
    let personality = roots.head().personality.map(|p| p.symbol());
    let maker_entry = match roots.shim() {
        Some(shim) => Some(shim.main.tabled),
        None => (!roots.is_empty()).then(|| roots.root(0).tabled),
    };
    let backing_heads = standing.frozen_heads_for(list)?;
    let backing_poly_code = crate::engine_seeds::StandingPolyCodeBacking::from_store(standing.store, heap.shared())?;
    let shared_front: SharedLazyFrontHandle = std::sync::Arc::new_in(
        walk_front
            .with_backing_heads(backing_heads)
            .with_backing_poly_code(backing_poly_code),
        heap.shared(),
    );
    let export_workers = usize::try_from(standing.workers.get().min(cx.workers()).saturating_sub(1))
        .unwrap_or(0)
        .min(MAX_WORKERS);

    let mut maker = CodePool::serial_maker_of_roots::<crate::run_ids::Runnable, _>(
        names,
        maker_entry,
        &roots,
        SharedTyping::new(typed.over(ids), &shared_front, heap.alloc()),
        &builder,
        Some(blaze_ladder::run::make_one::MakeWatch::silent()),
        Some(&shared_front),
        None,
        None,
        heap.alloc(),
    );
    let codes = HomeCodeStore::new(lent).with_flight_home(cx, standing.place.home_root());

    // Whole-program reachability closure from all roots (entry, C-called Rust exports, personality,
    // and Rust `.init_array` / `__mod_init_func` initializer statics). Seed roots in deterministic
    // LPT order so heavy roots launch at `t = 0 ms`.
    // Walk/scratch/edge tables live on `heap.alloc()` (not `export_frame`) so growing Vecs free
    // old buffers on reallocation and are reclaimed before linking.
    let (walk, rust_inits) = seed_export_walk_roots(&roots, native_export.inits.as_slice(), frame, heap)?;

    let scratch = Scratch::new_in(heap.alloc());
    let row_scratch = Frame::with_reserve(WALK_ROW_SCRATCH_FRAME, bstd::mem::Tag::Other)
        .map_err(|_| box_err(ExportCliError::Frame, heap))?;
    let outcomes = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
    let mut dep_typed_program = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
    let dep_typed_toolchain = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
    let persisted_pgo = load_export_pgo(lent, build_shape, prefetched_ext_pgo.as_deref(), &mut dep_typed_program, heap)?;
    drop(prefetched_ext_pgo);
    let closed_crates_digest = crate::test_cache::closed_crates_digest_of_list(&builder, list, &ids, &standing.tools, heap.alloc());
    let (replay, bundle_dir) = match capture {
        Some(ExportCapture::Replay(replay)) => (Some(replay), None),
        Some(ExportCapture::Stream(dir)) => (None, Some(dir)),
        None => (None, None),
    };
    let replay = replay.filter(|_| native_export.image.is_none()
        && native_export.exports.is_empty()
        && native_export.items.is_empty()
        && native_export.inits.is_empty()
        && cfg!(unix));
    let pending_replay = if let (Some(replay), ExportOutputMode::Link { incremental_layout, .. }) = (replay, &output_mode) {
        let lto_mode_byte: u8 = match lto_mode {
            blaze_api::LtoMode::Thin => 0,
            blaze_api::LtoMode::Full => 1,
        };
        // Older receipts could contain another build's output from an unlocked full link.
        let mut frozen = blaze_ids::Hasher::new("blaze-cli git replay export inputs 3");
        frozen
            .update(today.certificate.bytes())
            .update(&closed_crates_digest)
            .update(&build_shape.0)
            .update(&[u8::from(incremental_layout.enabled), lto_mode_byte])
            .update(&incremental_layout.min_slot_cap.to_le_bytes())
            .update(&incremental_layout.overflow_pool_bytes.to_le_bytes())
            .opt_part(persisted_pgo.as_ref().map(ResolvedBpg1::as_slice));
        let frozen = frozen.finish().0;
        match replay.probe(&frozen) {
            ReplayVerdict::Hit(key, receipt) => {
                crate::check_cancelled()?;
                let output = link::LockedOutput::acquire(cx, fs, output_path, heap)?;
                if replay.materialize(&receipt, std::path::Path::new(output.path())) {
                    return Ok(ExportOutcome::Replayed);
                }
                Some((replay, key, frozen))
            }
            ReplayVerdict::Miss(key) => Some((replay, key, frozen)),
            ReplayVerdict::Bypass(_) => None,
        }
    } else {
        None
    };
    let export_verified_id = blaze_ids::ContentId::of(EXPORT_VERIFIED_DOMAIN, &today.name.id().0);
    let mut verified = crate::test_cache::VerifiedCache::new(heap.alloc());
    verified
        .load_split(lent, export_verified_id, *today.certificate.bytes(), closed_crates_digest)
        .map_err(|why| box_err(ExportCliError::VerifiedCache { at: "load", why }, heap))?;
    let counts = ExportWalkCounts::default();
    let root_count = walk.len();

    let lto_machine = export_lto_machine(isa);
    let lto_producer = crate::producers::lto_producer_id(&builder).map_err(|what| CliError::Text { what })?;
    let lto_producer_digest = *lto_producer.as_bytes();
    let edge_recorder = WalkEdgeRecorder::load_in(
        lent,
        build_shape,
        *today.certificate.bytes(),
        closed_crates_digest,
        lto_producer_digest,
        &verified,
        &mut dep_typed_program,
        frame,
        heap.alloc(),
        heap,
    )?;
    let walk_lto_capture = Some((lto_machine, lto_producer, EmitMode::LirOnly));
    if let Some((machine, _, _)) = walk_lto_capture {
        maker.enable_lto_lir_only(machine, heap.shared());
    }
    let sync_typed_export = crate::engine_body_record::SyncTypedFrom { records: standing.records(), ids: ids.lookup() };
    let dep_air_pool = DepBodyIrPool::new_in(heap.shared());
    let row_lir_keys = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
    let pending_typed_batches: Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>> =
        Vec::new_in(heap.shared());
    let pending_body_ir_puts: Vec<DepBodyIrRecord, SharedAlloc<'static>> =
        Vec::new_in(heap.shared());

    let top_stats = CompileTopStats::new_in(heap.shared());
    let front_ns = phases.since(started_at);
    phases.mark_cx(cx, "export_front", frame);
    let mut walk_state = WalkState {
        walk,
        next_row: 0,
        lent,
        codes,
        row_lir_keys,
        pending_typed_batches,
        pending_body_ir_puts,
        dep_typed_program,
        dep_typed_toolchain,
        maker,
        verified,
        edge_recorder,
        scratch,
        outcomes,
        counts,
        top_stats: Some(top_stats),
        row_scratch,
    };
    let (completeness, walk_ns) = {
        let walk_inputs = WalkInputs {
            cx,
            clock: &env.clock,
            root,
            crates,
            sync_typed_export,
            dep_air_pool: &dep_air_pool,
            shared_front: &shared_front,
            impl_shelf,
            maker_procs: &maker_procs,
            list,
            ids: &ids,
            builder: &builder,
            maker_entry,
            maker_start: roots.maker_start,
            export_workers,
            root_count,
            build_shape,
            today: &today,
            closed_crates_digest,
            export_verified_id,
            lto_producer_digest,
            walk_lto_capture,
            hot_filter: None,
            failure_policy,
            phases,
            err: standing.err,
            watch,
            bin_label: picked.bin,
            frame,
            heap,
        };
        run_walk_and_completeness(
            &walk_inputs,
            &mut walk_state,
            picked.package,
            standing.defer_target_bodies,
            standing.demand,
            standing.err,
        )?
    };
    let WalkState {
        mut walk,
        mut next_row,
        lent: _,
        mut codes,
        row_lir_keys,
        pending_typed_batches,
        pending_body_ir_puts,
        mut dep_typed_program,
        mut dep_typed_toolchain,
        mut maker,
        verified,
        edge_recorder,
        scratch,
        mut outcomes,
        mut counts,
        mut top_stats,
        row_scratch,
    } = walk_state;
    phases.mark_cx(cx, "export_walk", frame);
    let walk_outcomes_len = outcomes.len();
    if counts.stubs > 0 {
        let report_res = report_unbuilt_stubs(
            cx,
            &walk,
            outcomes.as_slice(),
            0,
            maker.as_maker(),
            names.records,
            list,
            standing.err,
            watch,
            heap,
        );
        watch.see(blaze_screen::Step::Says);
        let procs_res = end_procs(cx, &maker_procs, standing.err, "build");
        if let Err(report_err) = report_res {
            if let Err(procs_err) = procs_res {
                bstd::error::ignored(procs_err, Ignore::AfterFailure);
            }
            return Err(report_err);
        }
        procs_res?;
        return Err(box_err(ExportCliError::UnbuiltStubs { count: counts.stubs }, heap));
    }

    let lto_began = phases.now();
    let lto_phase = run_export_lto_phase(
        cx,
        standing.workers,
        &env.clock,
        root,
        crates,
        sync_typed_export,
        &dep_air_pool,
        &shared_front,
        impl_shelf,
        names.records,
        &maker_procs,
        list,
        &ids,
        &builder,
        isa,
        opt_all,
        fast_dev,
        failure_policy,
        lto_mode,
        maker_entry,
        roots.maker_start,
        roots.entry,
        export_workers,
        root_count,
        build_shape,
        &today,
        closed_crates_digest,
        lto_producer,
        lto_began,
        &mut walk,
        &mut next_row,
        lent,
        &mut codes,
        row_lir_keys,
        persisted_pgo,
        pending_typed_batches,
        pending_body_ir_puts,
        &mut dep_typed_program,
        &mut dep_typed_toolchain,
        &mut maker,
        verified,
        edge_recorder,
        scratch,
        row_scratch,
        &mut outcomes,
        &mut counts,
        top_stats.as_mut(),
        phases,
        standing.err,
        watch,
        picked.bin,
        frame,
        heap,
    )?;
    end_procs(cx, &maker_procs, standing.err, "build")?;
    if counts.stubs > 0 {
        report_unbuilt_stubs(
            cx,
            &walk,
            outcomes.as_slice(),
            walk_outcomes_len,
            maker.as_maker(),
            names.records,
            list,
            standing.err,
            watch,
            heap,
        )?;
        watch.see(blaze_screen::Step::Says);
        return Err(box_err(ExportCliError::UnbuiltStubs { count: counts.stubs }, heap));
    }
    let lto_ns = phases.since(lto_began);
    phases.mark_cx(cx, "export_lto", frame);
    let link_began = phases.now();
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Assembling));
    report_build_activity(
        watch,
        "assembling",
        picked.bin,
        Some((0, outcomes.len())),
        export_workers.max(1),
        "records",
        0,
    );

    let ids_line = crate::run_ids::IdsLine { read: asked.bodies(), folded: asked.reads(), ..ids_line };
    phases.run_names = Some(run_names::NamesRead::of(read.counts(), &seen).with_ids(ids_line));
    if let Some(why) = seen.refused() {
        return Err(CliError::RunNames(run_names::RunNamesError::Trees { why }));
    }

    let tls_keys = emit_tls_specials_if_row_present(
        &walk,
        outcomes.len(),
        &mut codes,
        &builder,
        frame,
        heap,
    )?;

    // Commit and root any extra LTO-discovered, local LTO cache, or TLS special records BEFORE
    // `ProgramIn` borrows `&codes` and BEFORE `blaze_export::export_par()` runs, so a linker error
    // never discards them.
    if lent.needs_commit()
        || lto_phase.extra_walked
        || tls_keys.is_some()
        || !lto_phase.lto_touched_keys.is_empty()
        || lto_phase.lto_touched_toolchain_any
    {
        checkpoint_export_roots(
            lent,
            &today,
            builder.toolchain,
            &mut codes,
            &maker.typing().kept,
            dep_typed_program.as_slice(),
            dep_typed_toolchain.as_slice(),
            lto_phase.lto_touched_keys.as_slice(),
            heap,
        )?;
    }

    // Assemble `ProgramIn` functions and data: pre-resolve store slices once on the coordinator,
    // then fan out per-row `BLZOLT01`/entry decode, `materialize_positionless`, fused TLS target
    // detection (Rule 100), `DatumView` decode, and symbol formatting across `cx.scope()`
    // chunk-stealing workers with bounded per-worker frames and deterministic linear merge in
    // exact `0..N` order (Rule 25).
    let assemble_began = phases.now();
    let assembled = assemble_export_rows(
        cx,
        standing.workers,
        &env.clock,
        root,
        crates,
        impl_shelf,
        list,
        &walk,
        maker.as_maker(),
        names.records,
        lent,
        &codes,
        &builder,
        outcomes.as_slice(),
        tls_keys,
        assemble_began,
        phases,
        watch,
        picked.bin,
        export_bump,
        frame,
        heap,
    )?;
    let edge_cache_hits = walk.edge_cache_hits();
    let walked_target_bodies = if standing.defer_target_bodies {
        let crate_count = blaze_world::crate_list::CrateGraph::len(list);
        let mut walked_target_items = blaze_run::guarded::GuardedVec::new_in(alloc);
        for row in 0..walk.len() {
            let item = walk.tabled(row);
            let b = item.0.to_be_bytes();
            let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
            if (0..crate_count).any(|at| {
                list.member(at) && list.package(at) == picked.package && list.key(at).prefix() == prefix
            }) {
                walked_target_items.push(item);
            }
        }
        walked_target_items.sort_unstable();
        walked_target_items.dedup();
        walked_target_items.len()
    } else {
        0
    };
    drop(walk);
    let has_late_tls = !assembled.late_tls_program_roots.is_empty() || !assembled.late_tls_toolchain_roots.is_empty();
    if has_late_tls {
        with alloc = heap.alloc() { dep_typed_program.extend_from_slice(assembled.late_tls_program_roots.as_slice()); }
        with alloc = heap.alloc() { dep_typed_toolchain.extend_from_slice(assembled.late_tls_toolchain_roots.as_slice()); }
    }

    let lto_hot = lto_phase.lto_hot_symbols.len();
    let export_profile = (!lto_phase.lto_hot_symbols.is_empty()).then_some(Profile {
        digest: lto_phase.lto_profile_digest,
        hot: lto_phase.lto_hot_symbols.as_slice(),
    });
    let data_count = assembled.data.len();
    let tls_count = assembled.tls_count;
    let program_in = RecordsProgramIn {
        name: picked.bin,
        functions: assembled.functions.as_slice(),
        data: assembled.data.as_slice(),
        entry,
        panic: export_panic,
        personality,
        tls: assembled.tls_runtime,
        profile: export_profile,
        natives: native_export.image.as_ref(),
        exports: native_export.exports.as_slice(),
        inits: rust_inits.as_slice(),
        bootstrap_init: None,
        symbol_names: assembled.symbol_names.as_slice(),
        producer: Some(concat!("blaze ", env!("CARGO_PKG_VERSION"))),
    };

    let assemble_ns = phases.since(assemble_began);
    phases.mark_cx(cx, "export_assemble", frame);
    let (incremental_layout, link_mode) = match output_mode {
        ExportOutputMode::Link { incremental_layout, link_mode, .. } => (incremental_layout, link_mode),
        ExportOutputMode::Overlay { target_bin, slots_path, overlay_out, activate_got } => {
            let emitted = emit_bzov01_overlay_for_program(
                cx,
                fs,
                standing.workers,
                platform,
                target_bin,
                slots_path,
                overlay_out,
                activate_got,
                &program_in,
                link_began,
                phases,
                frame,
                heap,
            )?;
            drop(assembled);
            drop(outcomes);
            if lent.needs_commit() || has_late_tls {
                checkpoint_export_roots(
                    lent,
                    &today,
                    builder.toolchain,
                    &mut codes,
                    &maker.typing().kept,
                    dep_typed_program.as_slice(),
                    dep_typed_toolchain.as_slice(),
                    lto_phase.lto_touched_keys.as_slice(),
                    heap,
                )?;
            }
            drop(codes);
            return Ok(ExportOutcome::Overlay(emitted));
        }
    };
    let linked = {
        let _link_phase = crate::code_pool::enter_active_phase(
            crate::code_pool::BuildPhase::Link,
            1,
            "link_export_program",
        );
        link_export_program(
            cx,
            fs,
            standing.workers,
            &env.clock,
            platform,
            output_path,
            &program_in,
            incremental_layout,
            export_workers,
            link_began,
            link_mode,
            phases,
            watch,
            frame,
            heap,
        )?
    };
    phases.mark_cx(cx, "export_link", frame);

    // Release immutable borrows of `codes` and `outcomes`, reclaiming heap buffers before I/O,
    // and overlap any remaining store checkpoint (e.g., late TLS specials) with writing the
    // output sidecar (`Max`, never `Sum`, Rule 100).
    drop(assembled);
    drop(outcomes);
    let need_final_checkpoint = lent.needs_commit() || has_late_tls;
    let slot_pair = linked
        .next_slot_table_bytes
        .as_deref()
        .map(|bytes| (linked.output.slot_path(), bytes.as_slice()));
    let io_ns = if let Some(slot_pair) = slot_pair.filter(|_| need_final_checkpoint && cx.workers() > 1) {
        let phases_ref: &Phases = &*phases;
        let shared = heap.shared();
        let (ckpt_res, io_res) = {
            let scope = cx.scope();
            let io_handle = scope.may_overlap(
                "export: write linked sidecar",
                1 << 20,
                move |wcx: &Cx| -> Result<Result<u64, OutputIoWorkerError>, core::convert::Infallible> {
                    Ok(write_export_outputs_slices_send(wcx, fs, slot_pair, phases_ref, shared))
                },
            );
            let ckpt_res = checkpoint_export_roots(
                lent,
                &today,
                builder.toolchain,
                &mut codes,
                &maker.typing().kept,
                dep_typed_program.as_slice(),
                dep_typed_toolchain.as_slice(),
                lto_phase.lto_touched_keys.as_slice(),
                heap,
            );
            let joined = io_handle.join(cx);
            let io_res = export_task_result(joined, scope.join(cx), "export output write", heap)
                .and_then(|res| res.map_err(|err| err.into_cli_error(heap)));
            (ckpt_res, io_res)
        };
        drop(codes);
        match (ckpt_res, io_res) {
            (Ok(()), Ok(written)) => written,
            (Err(err), Ok(_)) => return Err(err),
            (Ok(()), Err(err)) => return Err(err),
            (Err(ckpt_err), Err(io_err)) => {
                bstd::error::ignored(io_err, Ignore::AfterFailure);
                return Err(ckpt_err);
            }
        }
    } else {
        if need_final_checkpoint {
            checkpoint_export_roots(
                lent,
                &today,
                builder.toolchain,
                &mut codes,
                &maker.typing().kept,
                dep_typed_program.as_slice(),
                dep_typed_toolchain.as_slice(),
                lto_phase.lto_touched_keys.as_slice(),
                heap,
            )?;
        }
        drop(codes);
        write_export_outputs(cx, fs, &linked, phases, heap)?
    };
    phases.mark_cx(cx, "export_io", frame);
    let link_ns = phases.since(link_began);
    // Read our own published bytes before another writer can replace the executable.
    if let Some((replay, key, frozen)) = pending_replay {
        replay.store_build(key, std::path::Path::new(linked.output.path()), &frozen);
    }
    let stream = match bundle_dir {
        Some(dir) => {
            let dir: &'f str = frame.alloc_str(dir);
            Some((dir, linked.output.snapshot(cx, fs, frame, heap)?))
        }
        None => None,
    };
    drop(linked.output);
    let phase_times = ExportPhaseTimes {
        front_ns,
        verify_ns: counts.verify_ns,
        walk_ns,
        lto_ns,
        link_ns,
        lto_times: lto_phase.lto_times,
        assemble_ns,
        link_times: linked.link_times,
        io_ns,
    };
    let phase_telemetry = crate::code_pool::active_telemetry_snapshot();
    phases.export = Some(crate::phases::ExportProfile {
        is_jit: false,
        front_ns: phase_times.front_ns,
        verify_ns: phase_times.verify_ns,
        walk_ns: phase_times.walk_ns,
        lto_ns: phase_times.lto_ns,
        assemble_ns: phase_times.assemble_ns,
        link_ns: phase_times.link_ns,
        io_ns: phase_times.io_ns,
        launcher_ns: 0,
        compiled: counts.compiled,
        cached: counts.cached,
        edge_hits: edge_cache_hits,
        unkeyed: counts.unkeyed,
        stubs: counts.stubs,
        lto_times: phase_times.lto_times,
        link_times: phase_times.link_times,
        phase_telemetry,
    });
    phases.top_compile = top_stats.filter(|t| !t.is_empty());
    let shared_front_stats = shared_front.stats();
    let typed_misses = usize::try_from(shared_front_stats.typed_misses)
        .map_err(|_| CliError::Text { what: "build typed miss count exceeds the host index range" })?;
    let (bodies_checked, bodies_skipped_unreachable) = if standing.defer_target_bodies {
        if matches!(standing.demand, crate::engine_check::CheckDemand::AllWorkspaceBodies) {
            let drained = completeness.claimed_and_typed.saturating_add(completeness.reused);
            let checked = (bstd::int::idx(standing.bodies_checked))
                .saturating_add(typed_misses.max(drained));
            (checked, bstd::int::idx(standing.bodies_skipped_unreachable))
        } else {
            let target_skipped =
                (bstd::int::idx(standing.eager_target_bodies_skipped)).saturating_sub(walked_target_bodies);
            let checked = (bstd::int::idx(standing.bodies_checked))
                .saturating_add(typed_misses.max(walked_target_bodies));
            (checked, (bstd::int::idx(standing.bodies_skipped_unreachable)).saturating_add(target_skipped))
        }
    } else {
        (bstd::int::idx(standing.bodies_checked), bstd::int::idx(standing.bodies_skipped_unreachable))
    };
    Ok(ExportOutcome::Linked(ExportSummary {
        output: output_path,
        stream,
        exported: linked.exported,
        data_count,
        tls_count,
        compiled: counts.compiled,
        cached: counts.cached,
        edge_cache_hits,
        unkeyed: counts.unkeyed,
        stubs: counts.stubs,
        lto_bodies: lto_phase.lto_bodies,
        lto_inlined: lto_phase.lto_inlined,
        lto_hot,
        delta_report: linked.delta_report,
        phase_times,
        shared_front_stats,
        completeness,
        eager_target_bodies_skipped: bstd::int::idx(standing.eager_target_bodies_skipped),
        bodies_checked,
        bodies_skipped_unreachable,
        phase_telemetry,
    }))
}

/// Formats the per-phase wall-clock summary line (and optional peak RSS / footprint in MiB).
fn format_build_phases_line(
    out: &mut impl fmt::Write,
    phase_times: ExportPhaseTimes,
    total_ns: u64,
    peak_rss_bytes: Option<u64>,
) -> fmt::Result {
    let front_ms = phase_times.front_ns / 1_000_000;
    let walk_ms = phase_times.walk_ns / 1_000_000;
    let verify_ms = phase_times.verify_ns / 1_000_000;
    let lto_ms = phase_times.lto_ns / 1_000_000;
    let link_ms = phase_times.link_ns / 1_000_000;
    let total_ms = total_ns / 1_000_000;
    if phase_times.verify_ns > 0 {
        write!(
            out,
            "build phases: front={front_ms}ms walk={walk_ms}ms (verify={verify_ms}ms) lto={lto_ms}ms link={link_ms}ms total={total_ms}ms"
        )?;
    } else {
        write!(
            out,
            "build phases: front={front_ms}ms walk={walk_ms}ms lto={lto_ms}ms link={link_ms}ms total={total_ms}ms"
        )?;
    }
    if let Some(bytes) = peak_rss_bytes {
        let mb_tenths = bytes.saturating_mul(10).saturating_add(512 * 1024) / (1024 * 1024);
        write!(out, " peak_rss_mb={}.{}", mb_tenths / 10, mb_tenths % 10)?;
    }
    Ok(())
}

/// Formats fine-grained LTO sub-phase wall times, cache hit counters, tier counts, and pre-emit
/// LIR dedup counts for `--stats`.
fn format_lto_phases_line(out: &mut impl fmt::Write, t: ExportLtoTimes) -> fmt::Result {
    let bfs_ms = t.bfs_ns / 1_000_000;
    let pgo_ms = t.pgo_ns / 1_000_000;
    let inline_ms = t.inline_ns / 1_000_000;
    let prep_ms = t.prep_ns / 1_000_000;
    let emit_ms = t.emit_ns / 1_000_000;
    let lir_total = t.lir_hits.saturating_add(t.lir_misses);
    let emit_total = t.emit_hits.saturating_add(t.emit_misses);
    let direct_total = t.direct_isel_hits.saturating_add(t.direct_isel_unsupported);
    write!(
        out,
        "lto phases: bfs={bfs_ms}ms pgo={pgo_ms}ms inline={inline_ms}ms prep={prep_ms}ms emit={emit_ms}ms (lir_hit={}/{lir_total} emit_hit={}/{emit_total} lto_thin_cache_hits={} lto_thin_recompiled={} hot_opt={} mid_opt={} cold_fast={} direct_isel={}/{direct_total} lir_dedup={})",
        t.lir_hits,
        t.emit_hits,
        t.lto_thin_cache_hits,
        t.lto_thin_recompiled,
        t.hot_pgo_opt_bodies,
        t.mid_opt_bodies,
        t.cold_fast_bodies,
        t.direct_isel_hits,
        t.pre_emit_lir_dedup_folded,
    )
}

/// Formats fine-grained link/Mach-O/ELF export sub-phase wall times for `--stats`.
fn format_link_phases_line(out: &mut impl fmt::Write, assemble_ns: u64, t: ExportLinkTimes, io_ns: u64) -> fmt::Result {
    let assemble_ms = assemble_ns / 1_000_000;
    let eh_room_ms = t.eh_room_ns / 1_000_000;
    let order_ms = t.order_ns / 1_000_000;
    let fold_ms = t.fold_ns / 1_000_000;
    let reloc_ms = t.reloc_ns / 1_000_000;
    let fixups_ms = t.fixups_ns / 1_000_000;
    let eh_ms = t.eh_sections_ns / 1_000_000;
    let write_ms = t.write_ns / 1_000_000;
    let uuid_ms = t.uuid_ns / 1_000_000;
    let sign_ms = t.sign_ns / 1_000_000;
    let io_ms = io_ns / 1_000_000;
    write!(
        out,
        "link phases: assemble={assemble_ms}ms eh_room={eh_room_ms}ms order={order_ms}ms fold={fold_ms}ms reloc={reloc_ms}ms fixups={fixups_ms}ms eh={eh_ms}ms write={write_ms}ms uuid={uuid_ms}ms sign={sign_ms}ms io={io_ms}ms aot_io_backend={} aot_parallel_mmap_atoms={} aot_in_place_patched_atoms={} aot_full_relink_count={}",
        t.aot_io_backend.name(),
        t.aot_parallel_mmap_atoms,
        t.aot_in_place_patched_atoms,
        t.aot_full_relink_count,
    )
}

const SLOW_STAGE_NS: u64 = 2_000_000_000;

/// Prints the concise one-line summary to `out`, detailed metrics to `err` when `--stats` is set,
/// and a single concise stderr phase line whenever `!stats` and any stage exceeded 2 seconds.
#[expect(clippy::too_many_arguments, reason = "build summary renderer takes summary, top stats, wall time, streams, and scratch frame")]
fn print_summary(
    cx: &Cx,
    summary: &ExportSummary<'_>,
    top_stats: Option<&CompileTopStats>,
    wall_ns: u64,
    stats: bool,
    out: &Out,
    err: &Out,
    frame: &Frame,
) -> Result<(), CliError> {
    let wall_ms = wall_ns / 1_000_000;
    let erased = Erased::new(frame);
    let alloc = erased.handle();
    let mut summary_line = crate::guarded::format_scratch(
        alloc,
        format_args!(
            "built {} ({} bytes, {} functions",
            summary.output, summary.exported.len, summary.exported.functions
        ),
    );
    with alloc = alloc {
        if summary.stubs > 0 {
            format_into(&mut summary_line.0, format_args!(", {} stubs", summary.stubs));
        }
        format_into(&mut summary_line.0, format_args!(", {} data", summary.data_count));
        if summary.tls_count > 0 {
            format_into(&mut summary_line.0, format_args!(", {} tls", summary.tls_count));
        }
        if let DeltaLinkReport::Patched { patched_fns, total_fns, touched_pages, relocated_fns } = summary.delta_report {
            format_into(
                &mut summary_line.0,
                format_args!(", patched {patched_fns}/{total_fns} functions, {relocated_fns} relocated functions, {touched_pages} pages re-signed"),
            );
        }
        format_into(&mut summary_line.0, format_args!(", {wall_ms} ms)"));
    }
    out.line(cx, format_args!("{}", summary_line.0.as_str()))?;
    if stats {
        let mut report = String::new_in(erased.handle());
        let format_error = |fmt::Error| CliError::Text { what: "could not format build statistics" };
        summary.exported.report(&mut report).map_err(format_error)?;
        for line in report.as_str().lines() {
            err.line(cx, format_args!("build: {line}"))?;
        }
        err.line(
            cx,
            format_args!(
                "build stats: functions={} folded={} stubs={} data={} tls={} compiled={} cached={} edge_hits={} unkeyed={} lto={} inlined={} hot={} bodies_checked={} bodies_skipped_unreachable={} bytes={} wall={}ms",
                summary.exported.functions,
                summary.exported.folded,
                summary.stubs,
                summary.data_count,
                summary.tls_count,
                summary.compiled,
                summary.cached,
                summary.edge_cache_hits,
                summary.unkeyed,
                summary.lto_bodies,
                summary.lto_inlined,
                summary.lto_hot,
                summary.bodies_checked,
                summary.bodies_skipped_unreachable,
                summary.exported.len,
                wall_ms
            ),
        )?;
        let peak_rss_bytes = (!cx.is_simulated())
            .then(blaze_core::own_footprint)
            .flatten()
            .map(|(_, most)| most);
        let mut phase_line = String::new_in(erased.handle());
        format_build_phases_line(&mut phase_line, summary.phase_times, wall_ns, peak_rss_bytes).map_err(format_error)?;
        err.line(cx, format_args!("{}", phase_line.as_str()))?;
        let mut lto_line = String::new_in(erased.handle());
        format_lto_phases_line(&mut lto_line, summary.phase_times.lto_times).map_err(format_error)?;
        err.line(cx, format_args!("{}", lto_line.as_str()))?;
        let mut link_line = String::new_in(erased.handle());
        format_link_phases_line(
            &mut link_line,
            summary.phase_times.assemble_ns,
            summary.phase_times.link_times,
            summary.phase_times.io_ns,
        ).map_err(format_error)?;
        err.line(cx, format_args!("{}", link_line.as_str()))?;
        if let Some(snap) = summary.phase_telemetry.filter(|snap| snap.has_activity()) {
            let mut tick_line = String::new_in(erased.handle());
            crate::code_pool::format_profile_phase_line(&snap, "phase ticks: ", &mut tick_line).map_err(format_error)?;
            err.line(cx, format_args!("{}", tick_line.as_str()))?;
        }
        match summary.delta_report {
            DeltaLinkReport::Patched { patched_fns, total_fns, touched_pages, relocated_fns } => {
                err.line(
                    cx,
                    format_args!("link delta: patched {patched_fns}/{total_fns} functions, {relocated_fns} relocated functions, {touched_pages} pages re-signed"),
                )?;
            }
            DeltaLinkReport::FullLink { reason } => {
                err.line(cx, format_args!("link delta: full-link ({reason})"))?;
            }
        }
        let sf = summary.shared_front_stats;
        let checked = &summary.completeness;
        if checked.target_bodies_total != 0 {
            err.line_with(cx, |out| out
                .str("build target completeness: eager_target_bodies_skipped=").int(summary.eager_target_bodies_skipped)
                .str(" target_bodies_total=").int(checked.target_bodies_total)
                .str(" lane_b_claimed_and_typed=").int(checked.claimed_and_typed)
                .str(" lane_b_reused_from_lane_a=").int(checked.reused)
                .str(" lane_b_timed_out=").int(checked.timed_out)
                .str(" lane_b_errors=").int(checked.errors)
            )?;
        }
        if sf.head_hits
            + sf.head_misses
            + sf.pure_const_hits
            + sf.pure_const_misses
            + sf.typed_hits
            + sf.typed_misses
            + sf.poly_usage_hits
            + sf.poly_usage_misses
            + sf.poly_generic_calls
            + sf.poly_canonicalized_calls
            + sf.poly_dedup_hits
            + sf.poly_dedup_saved_items
            > 0
        {
            err.line(
                cx,
                format_args!(
                    "build shared-front: heads={}/{} (puts={}) const_bits={}/{} pure_consts={}/{} pure_statics={}/{} members={}/{} typed={}/{} (puts={}) poly_usage={}/{} (puts={}) poly_canon={}/{} poly_dedup_hits={} poly_dedup_saved_items={}",
                    sf.head_hits,
                    sf.head_hits + sf.head_misses,
                    sf.head_puts,
                    sf.const_bit_hits,
                    sf.const_bit_hits + sf.const_bit_misses,
                    sf.pure_const_hits,
                    sf.pure_const_hits + sf.pure_const_misses,
                    sf.pure_static_hits,
                    sf.pure_static_hits + sf.pure_static_misses,
                    sf.member_index_hits,
                    sf.member_index_hits + sf.member_index_misses,
                    sf.typed_hits,
                    sf.typed_hits + sf.typed_misses,
                    sf.typed_puts,
                    sf.poly_usage_hits,
                    sf.poly_usage_hits + sf.poly_usage_misses,
                    sf.poly_usage_puts,
                    sf.poly_canonicalized_calls,
                    sf.poly_generic_calls,
                    sf.poly_dedup_hits,
                    sf.poly_dedup_saved_items,
                ),
            )?;
        }
        if let Some(top) = top_stats.filter(|top| !top.is_empty()) {
            let mut tables = String::new_in(erased.handle());
            format_top_fn_tables(&mut tables, top);
            for line in tables.as_str().lines() {
                err.line(cx, format_args!("{line}"))?;
            }
        }
    } else {
        let pt = summary.phase_times;
        if pt.front_ns >= SLOW_STAGE_NS
            || pt.walk_ns >= SLOW_STAGE_NS
            || pt.lto_ns >= SLOW_STAGE_NS
            || pt.assemble_ns >= SLOW_STAGE_NS
            || pt.link_ns >= SLOW_STAGE_NS
            || pt.io_ns >= SLOW_STAGE_NS
        {
            err.line(
                cx,
                format_args!(
                    "build phases: front={}ms walk={}ms (verify={}ms) lto={}ms assemble={}ms link={}ms io={}ms; see {}",
                    pt.front_ns / 1_000_000,
                    pt.walk_ns / 1_000_000,
                    pt.verify_ns / 1_000_000,
                    pt.lto_ns / 1_000_000,
                    pt.assemble_ns / 1_000_000,
                    pt.link_ns / 1_000_000,
                    pt.io_ns / 1_000_000,
                    blaze_paths::checkout::START,
                ),
            )?;
        }
    }
    Ok(())
}
