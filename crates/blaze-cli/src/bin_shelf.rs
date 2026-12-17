//! Dispatch for `blaze self`.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

pub(crate) use blaze_cli_store_ops::bin_shelf::{
    BinShelfError, DEFAULT_KEEP_RECENT, ShelfGc, doctor_history, is_snapshot_hash_name,
};
use blaze_cli_store_ops::bin_shelf::{
    BinShelfIgnore, PromoteOpts, ShelfRoot, UpgradeStage, gc_generations, json_encode,
    list_generations, listing_json, print_listing, promote_generation, rollback_generation, self_upgrade_build_argv,
    sibling_launcher, use_generation,
};
use blaze_paths::{BLAZE_BIN, LAUNCHER_BIN};

fn compiler_revision() -> String {
    let [b0, b1, b2, b3] = crate::producers::compiler_source_tag();
    std::format!("src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}")
}

#[expect(clippy::too_many_arguments, reason = "top-level self command entry takes explicit CLI capabilities for self upgrade/promote")]
pub(crate) fn run_self_command(
    cx: &bstd::Cx,
    args: &bstd::args::Args,
    bstd_fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &bstd::out::Out,
    err: &bstd::out::Out,
    phases: &mut crate::phases::Phases,
    heap: &'static blaze_own::Heap,
) -> Result<bstd::entry::Status, crate::CliError> {
    use blaze_cli_spec::blaze_app::BLAZE_APP;
    use bstd::cli::{ParseOutcome, format_help_with_path_into, parse_in};
    use bstd::entry::Status;
    use crate::CliError;

    let frame = cx.frame();
    let alloc = frame.arena().alloc();
    let argv = with alloc = alloc {
        let mut argv = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        argv.0.try_extend_from_iter(args.each())
            .map_err(|_| CliError::Text { what: "the blaze self arguments exceeded the command frame" })?;
        argv
    };
    let erased = blaze_own::Erased::new(frame);
    let help = |command: &bstd::cli::CommandSpec<'_>, path: &[&str]| -> Result<Status, CliError> {
        let mut buf = blaze_own::String::new_in(frame);
        if let Err(err) = format_help_with_path_into(command, path, out.is_terminal(), &mut buf) {
            bstd::error::ignored(err, BinShelfIgnore::HelpFormat);
        }
        out.write_all(cx, buf.as_bytes())?;
        out.flush(cx)?;
        Ok(Status::OK)
    };
    let parsed = match parse_in(&BLAZE_APP, argv.0.as_slice().get(1..).unwrap_or(&[]), erased.handle())
        .map_err(crate::parse_error_to_cli)?
    {
        ParseOutcome::Matched(parsed) => parsed,
        ParseOutcome::Help { command, path } => return help(command, path.as_slice()),
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            out.flush(cx)?;
            return Ok(Status::OK);
        }
    };
    let path = parsed.command_path();
    let action = match path {
        ["blaze", "self"] => {
            let command = BLAZE_APP.subcommands.iter().find(|sub| sub.name == "self")
                .ok_or_else(|| CliError::Usage("missing blaze self command specification"))?;
            return help(command.spec, path);
        }
        ["blaze", "self", action] => *action,
        _ => return Err(CliError::Usage("expected a blaze self command")),
    };

    let root = if let Some(dir) = crate::blaze_home(env)? {
        ShelfRoot::from_blaze_dir(PathBuf::from(dir))
    } else {
        let home = crate::user_home(env)?.filter(|home| !home.is_empty())
            .ok_or_else(|| CliError::Usage("blaze self requires BLAZE_HOME or a user home directory"))?;
        ShelfRoot::from_user_home(Path::new(home))
    };
    let shelf_error = |error| CliError::SelfShelf(blaze_own::Box::new_in(error, heap.alloc()));
    let positionals = parsed.pre_passthrough_positionals();
    let json = parsed.flag("json");
    let output = match action {
        "upgrade" => {
            let hot = parsed.flag("hot");
            let fast_dev = parsed.flag("fast-dev");
            let pgo_profile = parsed.opt("pgo-profile");
            let dir = positionals.first().copied();
            let stage = UpgradeStage::new(&root).map_err(shelf_error)?;
            let staged_bin = stage.path();
            let staged_str = staged_bin.to_str().ok_or_else(|| {
                CliError::Usage("self upgrade staging path is not valid UTF-8")
            })?;
            let build_words = self_upgrade_build_argv(dir, hot, fast_dev, pgo_profile, staged_str, alloc);
            let build_list = bstd::args::ArgList::from_slices_in(build_words.as_slice(), heap.shared());
            let build_args = bstd::args::Args::from_list(build_list);
            let status = crate::build::command(
                cx, &build_args, bstd_fs, env, net, host, clock, rng, out, err, phases, heap,
            )?;
            if status != Status::OK {
                stage.cleanup();
                return Ok(status);
            }
            let launcher = sibling_launcher(host);
            let src_rev = compiler_revision();
            let promoted = promote_generation(&root, PromoteOpts {
                blaze: staged_bin,
                launcher: launcher.as_deref(),
                fact_shim: None,
                version: crate::BLAZE_VERSION.trim(),
                src_rev: src_rev.as_str(),
                store_format: blaze_cas::plain::FORMAT,
                created_at: clock.wall().secs(),
                verified: true,
                pinned: parsed.flag("pin"),
            }, alloc);
            stage.cleanup();
            let promoted = promoted.map_err(shelf_error)?;
            if json {
                Some(promoted.upgrade_json(hot, fast_dev, alloc))
            } else {
                let generation = promoted.generation;
                let mode = if hot { "hot-bundle" } else { "full-bundle" };
                let verb = if promoted.already_present { "Already active" } else { "Upgraded to" };
                out.line(cx, format_args!("{verb} generation #{} ({}, {mode})", generation.gen_id, generation.hash()))?;
                None
            }
        }
        "promote" => {
            let blaze = Path::new(positionals.first().copied().ok_or_else(|| CliError::Usage("self promote requires BLAZE_BIN"))?);
            let sibling = blaze.with_file_name(LAUNCHER_BIN);
            let launcher = parsed.opt("launcher").map(Path::new).or_else(|| {
                (blaze.file_name().map_or(false, |name| name == BLAZE_BIN) && sibling.is_file()).then_some(sibling.as_path())
            });
            let source_tag;
            let src_rev = match parsed.opt("src-rev").or(option_env!("BLAZE_GIT_SHA").filter(|sha| !sha.is_empty())) {
                Some(rev) => rev,
                None => {
                    source_tag = compiler_revision();
                    source_tag.as_str()
                }
            };
            let store_format = parsed.opt("store-format").map(str::parse::<u32>).transpose()
                .map_err(|_| CliError::Usage("--store-format requires an unsigned 32-bit integer"))?
                .unwrap_or(blaze_cas::plain::FORMAT);
            let promoted = promote_generation(&root, PromoteOpts {
                blaze,
                launcher,
                fact_shim: parsed.opt("fact-shim").map(Path::new),
                version: parsed.opt("version").unwrap_or(crate::BLAZE_VERSION.trim()),
                src_rev,
                store_format,
                created_at: clock.wall().secs(),
                verified: parsed.flag("verified"),
                pinned: parsed.flag("pin"),
            }, alloc).map_err(shelf_error)?;
            if json {
                Some(promoted.to_json(alloc))
            } else {
                let generation = promoted.generation;
                let verb = if promoted.already_present { "Already active" } else { "Promoted" };
                out.line(cx, format_args!("{verb} generation #{} ({})", generation.gen_id, generation.hash()))?;
                None
            }
        }
        "list" => {
            let (gens, current) = list_generations(&root, alloc).map_err(shelf_error)?;
            if json {
                Some(listing_json(&gens, current.as_ref(), alloc).map_err(|what| CliError::Text { what })?)
            } else {
                print_listing(cx, out, &gens, current.as_ref())?;
                None
            }
        }
        "use" | "rollback" => {
            let (generation, verb) = if action == "use" {
                let selector = positionals.first().copied().ok_or_else(|| CliError::Usage("self use requires a generation selector"))?;
                (use_generation(&root, selector, alloc).map_err(shelf_error)?, "Activated")
            } else {
                (rollback_generation(&root, alloc).map_err(shelf_error)?, "Rolled back to")
            };
            if json {
                Some(generation.to_json(alloc))
            } else {
                out.line(cx, format_args!("{verb} generation #{} ({})", generation.gen_id, generation.hash()))?;
                None
            }
        }
        "gc" => {
            let keep = parsed.opt("keep").map(str::parse::<usize>).transpose()
                .map_err(|_| CliError::Usage("--keep requires a nonnegative integer"))?
                .unwrap_or(DEFAULT_KEEP_RECENT);
            let dry_run = parsed.flag("dry-run");
            let result = gc_generations(&root, keep, dry_run, alloc).map_err(shelf_error)?;
            if json {
                Some(result.to_json(dry_run, alloc).map_err(|what| CliError::Text { what })?)
            } else {
                result.print(cx, out, dry_run)?;
                None
            }
        }
        _ => return Err(CliError::Usage("unknown blaze self command")),
    };
    if let Some(value) = output {
        let text = json_encode(&value, alloc).map_err(shelf_error)?;
        out.line(cx, format_args!("{text}"))?;
    }
    out.flush(cx)?;
    Ok(Status::OK)
}
