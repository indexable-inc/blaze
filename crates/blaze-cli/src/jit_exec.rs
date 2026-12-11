//! `blaze jit-exec --exe <path> --arg0 <name> --manifest <hex> [-- <user args...>]`:
//! hidden entry point invoked by self-describing JIT-on-call executables produced by default
//! `blaze build`.
//!
//! Opens the pinned checked answer (`manifest.cert`) directly from the CAS store with ZERO
//! workspace stat sweep or re-checking, spawns `<exe>` itself with `BLAZE_LAUNCH_FD=3` so
//! `std::env::current_exe()` inside the program resolves to the built executable, JIT-compiles
//! only called functions on demand via the shared `HomeCodeStore`, persists the updated start
//! list and `BPG1` PGO profile on exit, and exits with the program's exact exit code.

use blaze_own::{Erased, Vec};
use bstd::Cx;
use bstd::args::Args;
use bstd::entry::Status;
use bstd::fs::Fs;
use bstd::out::Out;

use crate::engine_check::CheckScope;
use crate::launcher_stub::{JitBuildManifest, JitScopeKind};
use crate::own_process::OwnOverrides;
use crate::phases::Phases;
use crate::{CliError, program, run_package};

#[expect(clippy::too_many_arguments, reason = "top-level command entry: each argument one capability extracted at main")]
pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&bstd::env::Env>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv: Vec<&str, _> = Vec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let parsed = match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        argv.as_slice().get(1..).unwrap_or(&[]),
        erased.handle(),
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(parsed)) => parsed,
        Ok(bstd::cli::ParseOutcome::Help { .. } | bstd::cli::ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(error) => return Err(crate::parse_error_to_cli(error)),
    };
    let exe = parsed
        .opt("exe")
        .ok_or_else(|| CliError::Usage("`blaze jit-exec` requires --exe <path>"))?;
    let arg0 = parsed
        .opt("arg0")
        .ok_or_else(|| CliError::Usage("`blaze jit-exec` requires --arg0 <name>"))?;
    let manifest_hex = parsed
        .opt("manifest")
        .ok_or_else(|| CliError::Usage("`blaze jit-exec` requires --manifest <hex>"))?;
    let want_stats = parsed.flag("stats")
        || crate::env_var(env, blaze_paths::env_vars::BLAZE_STATS)?
            .is_some_and(|v| !v.is_empty() && v != "0");

    let manifest = JitBuildManifest::decode_hex(manifest_hex, erased.handle()).map_err(|why| {
        CliError::Export(blaze_own::Box::new_in(
            crate::build::ExportCliError::JitManifest {
                shown: crate::build::owned_fmt_err(format_args!("{why}"), frame, heap.alloc()),
            },
            heap.alloc(),
        ))
    })?;

    let picked = run_package::Program {
        package: manifest.package.as_str(),
        // `blaze build` takes no `--example`: a JIT manifest always names a binary.
        kind: run_package::ProgramKind::Bin,
        target: manifest.bin.as_str(),
        manifest: manifest.manifest.as_str(),
        root: manifest.root.as_str(),
        edition: manifest.edition.as_str(),
    };
    let scope = match manifest.scope_kind {
        JitScopeKind::Whole => CheckScope::Whole,
        JitScopeKind::Bin => CheckScope::Bin { package: picked.package, root: picked.root },
    };
    let cert = blaze_ids::ContentId(manifest.cert);
    let toolchain = blaze_toolchain::ToolchainId(manifest.toolchain);
    let pgo_key = blaze_cas::Key(blaze_ids::ContentId(manifest.pgo_key));

    let launch = program::Launch {
        fs,
        env,
        host,
        clock,
        out,
        err,
        select: run_package::Select::NONE,
        open: blaze_run::viewer::OpenExplore::No,
        live: false,
        grants: &[],
        grants_specs: &[],
        raw_grants: &[],
        cap_flags: crate::cap_sandbox::CapCliFlags::EMPTY,
        pgo_profile: None,
        args: parsed.passthrough(),
    };
    let overrides = OwnOverrides {
        launcher: Some(exe),
        arg0: Some(arg0),
        store_home: Some(manifest.store_home.as_str()),
        pgo_key: Some(pgo_key),
        workspace_root: Some(manifest.checkout.as_str()),
        ..OwnOverrides::default()
    };

    crate::engine_check::open_pinned_standing(
        cx,
        fs,
        env,
        host,
        rng,
        err,
        phases,
        heap,
        manifest.checkout.as_str(),
        manifest.store_home.as_str(),
        manifest.cargo_home.as_deref(),
        manifest.sdk_root.as_deref(),
        manifest.reflect_patches,
        cert,
        toolchain,
        scope,
        picked,
        |standing, phases, _rng| {
            let checkout = standing.checkout;
            let standing_frame = standing.frame;
            let status = crate::engine_start::run_jit_built(cx, standing, &picked, &launch, overrides, phases)?;
            crate::engine_start::write_start_profile(cx, checkout, phases, standing_frame)?;
            if want_stats {
                phases.write_run_stats(cx, err)?;
            }
            Ok(status)
        },
    )
}
