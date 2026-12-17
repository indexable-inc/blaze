//! `blaze check [dir]`: the one checker is the execution engine (engine_check.rs over
//! crates/blaze-engine and front2). Rule 30, one concept, one home: before this, `check` ran the
//! old checker (main.rs `request`, whole-crate tasks, body_types.rs) while the engine was a
//! second command, `engine-check`, and every fix was weighed against two paths (a bug lived in
//! the seam between them on 2026-11-17). Now `check` and `engine-check` (its old name, an alias)
//! both enter here, and the old checker is gone (2026-11-19, with `check-old` and main.rs
//! `request`). Never a fallback (rule 3).
//!
//! The arguments are `check`'s (main.rs `flags`, one parser). Each flag of `check`:
//!
//! | flag | on the engine |
//! |---|---|
//! | `[dir]` | taken (engine_check.rs `serve`: the checkout) |
//! | `--workers N` | taken (`Opts::workers`) |
//! | `--color`, `--view` | taken (the printer's abilities and view, print.rs `Shown`) |
//! | `--each` | taken (`Shown::each`: each consequence and borrow note drawn) |
//! | `--status-every S` | taken (engine_status.rs; the engine's alone) |
//! | `--fix <selector>..` | taken (engine_check.rs `serve`: a quiet check, fix.rs `apply`, a second check, through main.rs `fix_then_check`; the listed findings are in the request's frame, which outlives both checks) |
//! | `--verify` / `--no-verify` | taken (tool_dispatch.rs `run_check_verify_hook`: runs scoped BitVec-LRAT/CIC verification via sibling `blaze-prove --check-hook` after `check` returns `Status::OK`, failing loudly with a `FixBox` if explicit `--verify` is passed without `blaze-prove` installed; `--no-verify` opts out and invalidates `.blaze/answer`) |
//! | `--no-reflect-patches` | taken (`Opts::reflect_patches`: compile and run real proc macros) |
//! | `--stats` | taken (engine_check.rs `stats_line`: one line on stderr; the profile holds the rest) |
//! | `--origin`, `--origin-key` | taken (`Opts::origin`: the store opened with the named origin) |
//! | `-p` / `--package` | taken (engine_check.rs `serve`: scoped check of the named workspace package(s)) |
//! | `--grant`, `--bin`, `--compile-all`, `--open`, `-- args` | REFUSED: `run`'s, `test`'s, or `build`'s, never `check`'s |
//!
//! Every `check` flag is now handled by the engine; flags belonging to `run`, `test`, or `build`
//! are refused by name in [`refuse_not_taken`].

use bstd::entry::Status;
use bstd::fs::{Durable, Fs};
use bstd::out::Out;
use bstd::path::Path;
use bstd::Cx;

use crate::CliError;
use crate::git_replay::{CommandReplay, ReplayCommandKind, ReplayVerdict};
use crate::phases::Phases;

#[derive(Clone, Copy)]
enum VerifyCacheIgnore {
    BestEffort,
}

impl bstd::error::Why for VerifyCacheIgnore {
    fn id(self) -> &'static str {
        match self {
            VerifyCacheIgnore::BestEffort => {
                "check-verify-cache-invalidate: best-effort removal of `.blaze/answer` receipt when `--no-verify` is passed"
            }
        }
    }
}

fn invalidate_check_verify_cache(
    cx: &Cx,
    fs: &Fs,
    dir: Option<&str>,
    manifest_path: Option<&str>,
) {
    if dir.map_or(false, |raw| blaze_fetch::remote_spec::is_any_remote_spec(raw) || crate::single_file::is_script_arg(raw)) {
        return;
    }
    let remove_in = |root: &bstd::fs::Dir<bstd::fs::ReadWrite>| match Path::new(blaze_paths::checkout::ANSWER) {
        Ok(answer_path) => {
            if let Err(e) = root.remove(cx, &answer_path, Durable::No) {
                bstd::error::ignored(e, VerifyCacheIgnore::BestEffort);
            }
        }
        Err(e) => bstd::error::ignored(e, VerifyCacheIgnore::BestEffort),
    };
    if dir.is_none() {
        remove_in(&fs.root());
        return;
    }
    let frame = cx.frame();
    match crate::checkout::checkout(dir, frame) {
        Ok(checkout) => match crate::run_package::locate_with_manifest(cx, fs, &checkout, manifest_path, frame) {
            Ok(located) => remove_in(&located.root),
            Err(e) => bstd::error::ignored(e, VerifyCacheIgnore::BestEffort),
        },
        Err(e) => bstd::error::ignored(e, VerifyCacheIgnore::BestEffort),
    }
}

/// The command: `check`'s arguments refused where the engine does not honour them, then the
/// engine's check (engine_check.rs `run`), which prints its findings, notes and closing line
/// through print.rs and returns the status main.rs `STATUSES` explains.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
pub(crate) fn run(
    cx: &Cx,
    args: &bstd::args::Args,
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
    let flags = crate::flags_in(args, cx.frame())?;
    refuse_not_taken(&flags)?;
    if !flags.quiet {
        crate::print_blaze_version(cx, out)?;
    }
    let replay = if flags.fix.is_none() && !out.is_terminal() && !err.is_terminal() {
        CommandReplay::open(cx, args, fs, env, host, rng, &flags, ReplayCommandKind::Check)
    } else {
        None
    };
    let after_check = |status| {
        if status != Status::OK {
            return Ok(status);
        }
        if !flags.no_verify || flags.verify {
            return crate::tool_dispatch::run_check_verify_hook(
                cx,
                env,
                flags.dir,
                flags.manifest_path,
                flags.packages.as_slice(),
                flags.verify,
                flags.view,
                flags.color,
                flags.stats,
                err,
                heap,
            );
        }
        invalidate_check_verify_cache(
            cx,
            fs,
            flags.dir,
            flags.manifest_path,
        );
        Ok(status)
    };
    let pending = match replay.as_ref().map(|replay| replay.probe(&[])) {
        Some(ReplayVerdict::Hit(_, receipt)) => {
            crate::check_cancelled()?;
            out.write_all(cx, &receipt.check_output)?;
            return after_check(Status(receipt.status_code));
        }
        Some(ReplayVerdict::Miss(key)) => Some(key),
        Some(ReplayVerdict::Bypass(_)) | None => None,
    };
    let (Some(replay), Some(key)) = (replay, pending) else {
        return after_check(crate::engine_check::run(
            cx, args, fs, env, net, host, clock, rng, out, err, phases, heap,
        )?);
    };
    let (out_tee, output) = CheckTee::capture(out, heap.shared());
    let (err_tee, diagnostics) = CheckTee::capture(err, heap.shared());
    let status = after_check(crate::engine_check::run(
        cx, args, fs, env, net, host, clock, rng, &out_tee, &err_tee, phases, heap,
    )?)?;
    if status == Status::OK
        && diagnostics.lock().as_ref().map_or(false, |bytes| bytes.is_empty())
    {
        if let Some(bytes) = output.lock().take() {
            if let Ok(mut receipt) = replay.receipt() {
                receipt.check_output = bytes;
                replay.store(key, &receipt, &[]);
            }
        }
    }
    Ok(status)
}

type Capture = blaze_own::Arc<
    blaze_core::lock::Lock<Option<std::vec::Vec<u8>>>,
    blaze_own::SharedAlloc<'static>,
>;

struct CheckTee {
    stream: Out,
    received: Capture,
}

impl CheckTee {
    fn capture(stream: &Out, alloc: blaze_own::SharedAlloc<'static>) -> (Out, Capture) {
        let received = Capture::new_in(
            blaze_core::lock::Lock::new("check.replay.output", Some(std::vec::Vec::new())),
            alloc,
        );
        let tee = Self { stream: stream.clone(), received: received.clone() };
        (Out::with_sink_in(stream.stream(), bstd::term::Tty::NotTerminal, tee, alloc), received)
    }
}

impl bstd::out::OutSink for CheckTee {
    fn write_chunk(&self, cx: &Cx, bytes: &[u8]) -> Result<(), &'static str> {
        let mut received = self.received.lock();
        self.stream.write_all(cx, bytes).map_err(|error| match error.why {
            bstd::out::OutWhy::Sink(why) => why,
            bstd::out::OutWhy::Stopped(_) => "writing check output stopped",
            bstd::out::OutWhy::Host(_) => "the host refused the check output",
        })?;
        if let Some(output) = received.as_mut() {
            if output.len().saturating_add(bytes.len()) <= 16 << 20 {
                output.extend_from_slice(bytes);
            } else {
                *received = None;
            }
        }
        Ok(())
    }
}

/// The first flag given that the engine's check does not take, refused by name (rule 3: never
/// quietly ignored).
pub(crate) fn refuse_not_taken(flags: &crate::Flags<'_>) -> Result<(), CliError> {
    if !flags.grants.is_empty() || !flags.raw_grants.is_empty() || !flags.grants_specs.is_empty() || !flags.program.is_empty() {
        return Err(CliError::Usage("--grant, --grants and the words after -- are `blaze run`'s, `blaze test`'s, or `blaze build`'s"));
    }
    if flags.select.bin.is_some() {
        return Err(CliError::Usage("--bin chooses `blaze run`'s or `blaze build`'s program"));
    }
    if flags.output.is_some() {
        return Err(CliError::Usage("-o / --output is `blaze build`'s"));
    }
    if flags.emit_stream_bundle.is_some() {
        return Err(CliError::Usage("--emit-stream-bundle is `blaze build`'s"));
    }
    if flags.jit || flags.aot_experimental || flags.release {
        return Err(CliError::Usage("--jit, --aot-experimental and --release are `blaze build`'s"));
    }
    if flags.compile_all {
        return Err(CliError::Usage(
            "--compile-all is `blaze build`'s (eagerly compiles all reachable functions in parallel without AOT linking)",
        ));
    }
    if flags.bundle.is_some() || flags.fast_dev {
        return Err(CliError::Usage(
            "--bundle and --fast-dev are `blaze build`'s",
        ));
    }
    if flags.failure_policy.is_some() {
        return Err(CliError::Usage(
            "--on-failure is `blaze build` / `blaze test`'s",
        ));
    }
    if flags.open == blaze_run::viewer::OpenExplore::Open {
        return Err(CliError::Usage("--open is `blaze run`'s"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{CliError, refuse_not_taken};

    #[test]
    fn refuse_not_taken_refuses_compile_all_pointing_to_blaze_build() {
        let flags = crate::Flags { compile_all: true, ..crate::Flags::empty() };
        match bstd::test::expect_err(refuse_not_taken(&flags)) {
            CliError::Usage(msg) => assert_eq!(
                msg,
                "--compile-all is `blaze build`'s (eagerly compiles all reachable functions in parallel without AOT linking)"
            ),
            other => panic!("expected Usage error, got {other:?}"),
        }
    }
}
