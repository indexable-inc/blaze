//! Parse and dispatch `blaze store usage`.

use blaze_build_script::guarded::GuardedVec;
use blaze_cli_spec::blaze_app::BLAZE_APP;
pub(crate) use blaze_cli_store_ops::store_usage::{
    DEFAULT_DEPTH, DEFAULT_TOP, StoreUsageBy, UsageError, UsageOptions, inspect_store_head,
    open_home_ro, render_dust_tree, render_json, render_tab, scan_blaze_home,
};
use blaze_own::Heap;
use blaze_report::frame::Choice;
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::Fs;
use bstd::out::Out;

use crate::CliError;
use crate::store::StoreFailure;

impl From<UsageError> for CliError {
    fn from(error: UsageError) -> Self {
        match error {
            UsageError::Env(error) => Self::from(error),
            UsageError::NoHome => Self::Store(StoreFailure::NoHome),
            UsageError::Home(error) => Self::Store(StoreFailure::Home(error)),
            UsageError::Fs(error) => Self::Fs(error),
            UsageError::Path(error) => Self::Path(error),
            UsageError::Text { what } => Self::Text { what },
        }
    }
}

/// CLI entrypoint for `blaze store [-d <N>] [--top <N>] [--by hybrid|kind|path|crate] [--json] [--tab]`.
pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &Heap,
) -> Result<Status, CliError> {
    let alloc = heap.alloc();
    let mut argv = GuardedVec::with_capacity_in(args.len().saturating_sub(1), alloc);
    argv.extend_from_iter(args.each().skip(1));
    let ParseOutcome::Matched(parsed) =
        parse_in(&BLAZE_APP, &argv, alloc).map_err(crate::parse_error_to_cli)?
    else {
        return crate::print_help(cx, Some("store"), out);
    };

    if parsed.positional(0).is_some_and(|action| action != "usage") {
        return Err(CliError::Usage(
            "`blaze store` supports usage visualization (`blaze store [-d N] [--by hybrid|kind|path|crate] [--json]`) or `blaze store publish <folder> --signer <key file>`",
        ));
    }
    if parsed.positional(1).is_some() || parsed.opt("signer").is_some() {
        return Err(CliError::Usage(
            "`--signer` and `<folder>` are only valid with `blaze store publish <folder> --signer <key file>`",
        ));
    }

    let depth = match parsed.opt("depth") {
        Some(raw) => match raw.parse::<usize>() {
            Ok(depth @ 0..=16) => depth,
            Ok(_) | Err(_) => return Err(CliError::Usage("`--depth` / `-d` must be an integer in 0..=16")),
        },
        None => DEFAULT_DEPTH,
    };
    let top = match parsed.opt("top") {
        Some(raw) => match raw.parse::<usize>() {
            Ok(top @ 1..=256) => top,
            Ok(_) | Err(_) => return Err(CliError::Usage("`--top` must be an integer in 1..=256")),
        },
        None => DEFAULT_TOP,
    };
    let by = match parsed.opt("by") {
        Some(raw) => match StoreUsageBy::parse(raw) {
            Some(by) => by,
            None => return Err(CliError::Usage("`--by` must be `hybrid`, `kind`, `path`, or `crate`")),
        },
        None => StoreUsageBy::Hybrid,
    };
    let json_mode = parsed.flag("json");
    let tab_mode = parsed.flag("tab");
    if json_mode && tab_mode {
        return Err(CliError::Usage("`blaze store` cannot combine `--json` and `--tab`"));
    }

    let opts = UsageOptions { depth, top, by };
    let (home, label) = open_home_ro(cx, fs, env, alloc)?;
    let tree = scan_blaze_home(cx, &home, label.as_str(), opts, alloc)?;

    let rendered = if json_mode {
        render_json(&tree, opts, alloc)?
    } else if tab_mode || !out.is_terminal() {
        render_tab(&tree, alloc)?
    } else {
        let caps = crate::print::report_caps(env, out, Choice::Auto)?;
        render_dust_tree(&tree, caps, alloc)
    };

    out.write_all(cx, rendered.as_bytes())?;
    if !rendered.ends_with('\n') {
        out.write_all(cx, b"\n")?;
    }
    Ok(Status::OK)
}
