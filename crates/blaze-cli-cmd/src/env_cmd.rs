//! Startup advisory only. The environment commands live in blaze-tool-env.

use blaze_env::{
    FreshnessStatus, check_blaze_freshness, parse_latest_stable_json, render_freshness_banner,
    verify_and_decode_lock,
};
use blaze_tool_rt::env_files::{
    GLOBAL_LOCK_FILE, Ignore, LATEST_STABLE_FILE, REPO_LOCK_FILE, open_blaze_home_dir,
    read_opt_env, read_opt_file,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::clock::Clock;
use bstd::env::Env;
use bstd::fs::{Dir, Fs, ReadWrite};
use bstd::out::Out;

/// Environment variable disabling the 0-ms-RTT startup outdated-Blaze warning banner (`1`/`true`).
pub const BLAZE_NO_UPDATE_CHECK: &str = "BLAZE_NO_UPDATE_CHECK";

/// Non-blocking 0-ms-RTT startup loud outdated-Blaze freshness warning (Rule 100).
///
/// Reads ONLY locally cached `~/.blaze/latest-stable.json`, optional repo `blaze.lock`, and
/// optional `~/.blaze/env.lock` — NEVER performs blocking network IO on command startup.
/// Respects `BLAZE_NO_UPDATE_CHECK=1`, `-q`/`--quiet`, and skips machine-consumed subcommands.
pub fn maybe_warn_outdated_blaze(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    err: &Out,
    blaze_version: &str,
) {
    let Some(sub) = args.get(1) else { return };
    if matches!(
        sub,
        "__complete"
            | "rpc"
            | "mcp"
            | "env"
            | "completions"
            | "man"
            | "version"
            | "toolchain"
            | "jit-exec"
            | "update"
    ) {
        return;
    }
    if matches!(read_opt_env(env, BLAZE_NO_UPDATE_CHECK), Some("1" | "true" | "TRUE" | "yes")) {
        return;
    }
    let mut after_view = false;
    for arg in args.each().skip(2).take_while(|a| *a != "--") {
        if matches!(arg, "-q" | "--quiet" | "--view=json" | "--view=agent" | "--json")
            || (after_view && matches!(arg, "json" | "agent"))
        {
            return;
        }
        after_view = arg == "--view";
    }

    let arena = cx.frame().arena();
    let read = |dir: &Dir<ReadWrite>, name: &'static str| {
        match read_opt_file::<core::convert::Infallible>(cx, dir, name, arena) {
            Ok(raw) => raw,
            Err(error) => {
                bstd::error::ignored(error, Ignore::OptionalFreshnessProbe);
                None
            }
        }
    };
    let decode = |raw| match verify_and_decode_lock(raw, arena) {
        Ok(lock) => Some(lock),
        Err(error) => {
            bstd::error::ignored(error, Ignore::OptionalFreshnessProbe);
            None
        }
    };
    let root = fs.root();
    let repo_lock = read(&root, REPO_LOCK_FILE).and_then(decode);
    let repo_pinned = repo_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version);

    let home_dir = open_blaze_home_dir(cx, fs, env);
    let global_lock = home_dir
        .as_ref()
        .and_then(|d| read(d, GLOBAL_LOCK_FILE))
        .and_then(decode);
    let global_pinned = global_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version);

    let cached_latest = home_dir
        .as_ref()
        .and_then(|d| read(d, LATEST_STABLE_FILE))
        .and_then(parse_latest_stable_json);

    let now_secs = clock.wall().secs();
    let status = check_blaze_freshness(
        blaze_version.trim(),
        repo_pinned,
        global_pinned,
        cached_latest.as_ref(),
        now_secs,
    );
    if matches!(status, FreshnessStatus::Current) {
        return;
    }

    let banner = blaze_text::text_in_arena(&arena, |text| {
        render_freshness_banner(&status, err.is_terminal(), text);
        text
    });
    if let Err(io_err) = err.write(cx, banner) {
        bstd::error::ignored(io_err, Ignore::OptionalFreshnessProbe);
    }
}
