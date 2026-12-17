//! `blaze patch <target-bin> [options] [-- <args>...]`: compiles only dirty workspace
//! functions into a `BZOV01` startup GOT-overlay against `<target-bin>.blaze-slots` and
//! launches `<target-bin>` with `BLAZE_OVERLAY` set.

use blaze_build_script::guarded::GuardedVec;
use bstd::Cx;
use bstd::entry::Status;
use bstd::fs::Fs;
use bstd::out::Out;

use crate::build::{OverlayEmitRequest, SLOTS_SIDECAR_SUFFIX, emit_overlay_for_workspace};
use crate::phases::Phases;
use crate::{CliError, run_package};

/// Entry point for `blaze patch`, dispatched from `main.rs`.
#[expect(
    clippy::too_many_arguments,
    reason = "top-level command entry: each argument is one explicit capability extracted at main"
)]
pub(crate) fn command(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let mut packages = GuardedVec::new_in(blaze_own::Alloc::of(cx.frame()));
    let mut flags = crate::parse_flags(args, |name| packages.push(name))?;
    let Some(target_bin) = flags.dir.take() else {
        return Err(CliError::Usage("`blaze patch` requires `<target-bin>`"));
    };

    let default_slots = crate::guarded::format_scratch(
        heap.alloc(),
        format_args!("{target_bin}{SLOTS_SIDECAR_SUFFIX}"),
    );
    let default_overlay =
        crate::guarded::format_scratch(heap.alloc(), format_args!("{target_bin}.bzov"));
    let slots_path = flags.patch_slots.unwrap_or(default_slots.0.as_str());
    let overlay_out = flags.patch_overlay_out.unwrap_or(default_overlay.0.as_str());
    // The output writer strips all leading "./" components before publication.
    let overlay_path = overlay_out.trim_start_matches("./");
    if overlay_path == target_bin.trim_start_matches("./") || overlay_path == slots_path.trim_start_matches("./") {
        return Err(CliError::Usage(
            "`--overlay-out` must not overwrite `<target-bin>` or its `.blaze-slots` sidecar",
        ));
    }
    let activate_got = !flags.patch_no_activate_got;
    let select = run_package::Select { test_packages: packages.as_slice(), ..flags.select };

    let started_ns = phases.now();
    let report = match emit_overlay_for_workspace(
        cx,
        args,
        fs,
        env,
        net,
        host,
        rng,
        err,
        phases,
        heap,
        &flags,
        select,
        OverlayEmitRequest { target_bin, slots_path, overlay_out, activate_got },
    )? {
        Ok(report) => report,
        Err(check_status) => return Ok(check_status),
    };
    let elapsed_ms = phases.since(started_ns) / 1_000_000;

    if !flags.quiet {
        err.line(
            cx,
            format_args!(
                "patched {}/{} functions -> {} ({} bytes, {} GOT stubs activated, {} ms)",
                report.dirty_fns,
                report.total_fns,
                overlay_out,
                report.overlay_bytes,
                report.activated_got_stubs,
                elapsed_ms,
            ),
        )?;
        if report.in_slot_without_stub > 0 {
            err.line(
                cx,
                format_args!(
                    "note: {} patched function(s) still execute in-slot without GOT stubs (`--no-activate-got`); re-run without `--no-activate-got` to activate GOT dispatch",
                    report.in_slot_without_stub,
                ),
            )?;
        }
    }

    if flags.patch_emit_only {
        if !flags.quiet {
            out.line(cx, format_args!("{overlay_out}"))?;
        }
        return Ok(Status::OK);
    }

    // Launch `<target-bin>` with `BLAZE_OVERLAY` (and custom `BLAZE_OVERLAY_SLOTS` if supplied).
    let overlay = ("BLAZE_OVERLAY", overlay_out);
    let explicit = [overlay, ("BLAZE_OVERLAY_SLOTS", slots_path)];
    let default = [overlay];
    let launch_env: &[(&str, &str)] = if flags.patch_slots.is_some() { &explicit } else { &default };

    let spawner = host
        .spawner()
        .map_err(|_| CliError::Text { what: "cannot create process spawner for `blaze patch`" })?;
    let spec = bstd::procs::RunSpec {
        program: target_bin,
        arg0: Some(target_bin),
        args: flags.program.as_slice(),
        env: launch_env,
        dir: ".",
        streams: bstd::procs::Streams::INHERIT,
        own_group: false,
        parent_death: bstd::procs::ParentDeath::STRONGEST,
    };
    // Acquire the guard before spawning so a refused guard cannot leave a child unowned.
    let held = bstd::procs::ForegroundGuard::enter()
        .map_err(|_| CliError::Text { what: "failed to enter foreground guard for patched child" })?;
    let bstd::procs::Started { mut child, pipes: _ } = spawner
        .start(cx, &spec)
        .map_err(|_| CliError::Text { what: "failed to launch target binary under BLAZE_OVERLAY" })?;
    let exit = loop {
        match child
            .wait(bstd::Deadline::NEVER)
            .map_err(|_| CliError::Text { what: "failed waiting for patched child process" })?
        {
            bstd::procs::Waited::Ended(exit) => break exit,
            bstd::procs::Waited::Running(still) => child = still,
        }
    };
    drop(held);
    let code = crate::run_parent::status_of(exit);
    Ok(Status(code))
}
