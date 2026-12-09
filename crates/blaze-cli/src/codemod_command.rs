//! `blaze codemod`: LLM-first syntax-aware Rust codemod CLI driver over `blaze-codemod`,
//! `bstd::fs`, and `bstd::cli` (zero `unsafe`, zero `std::fs`, dry-run by default).
//!
//! Supported rewrite modes (mutually exclusive):
//! - `--pattern <pat> --replace <tpl>` (`$x`, `$ident`, `$lit`, `$...args` metavariables)
//! - `--rename-path <old> --to <new>` (token-exact Rust path rename)
//! - `--string-exact <str> --replace-expr <expr>` (exact string literal migration)
//! - `--string-prefix <str> --replace-expr <expr>` (prefix string literal migration with `$rest`)
//!
//! Common options:
//! - `--add-use <path>` (idempotently insert `use <path>;` in matched files)
//! - `--in <dir|file.rs>` (restrict scope; default `.`)
//! - `--skip-tests` (exclude `tests/` directories and `*_test.rs` / `*_tests.rs` / `tests.rs`)
//! - `--apply` (atomically publish rewritten files via `Dir::publish_unsynced`; dry-run otherwise)
//! - `--json` (emit deterministic JSON summary and hunks)

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_codemod::{
    FilePlan, RuleKind, StringMatch, apply_rule_to_file_in, format_plan_json_into,
    format_plan_text_into, validate_rule,
};
use blaze_own::{Alloc, Erased, Heap, String as OwnString, Vec as OwnVec};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::entry::Status;
use bstd::fs::{Content, Dir, EntryKind, Fs, ReadWrite, Unsynced, WalkError, WalkLimits};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;

/// Maximum `.rs` files processed in a single `blaze codemod` invocation (Rule 18 bounded work).
const MAX_FILES: usize = 8192;

/// Maximum size of a single `.rs` source file processed by `blaze codemod` (16 MiB).
const MAX_FILE_BYTES: u64 = 16 * 1024 * 1024;

/// Bounded directory walk limits for `bstd::fs::Dir::walk` (Rule 18).
const WALK_LIMITS: WalkLimits = WalkLimits {
    folders: 16_384,
    entries: 131_072,
    depth: 64,
};

/// Directories always skipped during workspace walks.
const SKIPPED_DIRS: &[&str] = &[".git", "target", ".blaze"];

/// Runs `blaze codemod`.
pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv: OwnVec<&str, &Frame> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let frame_alloc = erased.handle();

    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), frame_alloc) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(err) => return Err(crate::parse_error_to_cli(err)),
    };

    let rule = select_rule(&parsed)?;
    let add_use = parsed.opt("add-use");
    let target_arg = parsed.opt("in").or_else(|| parsed.positional(0));
    let skip_tests = parsed.flag("skip-tests");
    let apply = parsed.flag("apply");
    let json = parsed.flag("json");

    // Validate pattern / path / `add_use` upfront before touching the filesystem.
    validate_rule(&rule, add_use, frame_alloc).map_err(|err| {
        CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: {err}"
        )))
    })?;

    let heap_alloc = heap.alloc();
    let scope = resolve_target_scope(cx, fs, target_arg, frame, heap_alloc)?;

    let mut plans: OwnVec<FilePlan<Alloc<'static>>, Alloc<'static>> = OwnVec::new_in(heap_alloc);
    let mut plan_paths: OwnVec<Path, Alloc<'static>> = OwnVec::new_in(heap_alloc);
    let mut raw_buf = Bytes::new_in(frame, "codemod source");

    let target_dir = match scope {
        TargetScope::SingleFile { dir, rel, display_path } => {
            process_one_file(
                cx,
                &dir,
                &rel,
                display_path.as_str(),
                &rule,
                add_use,
                &mut raw_buf,
                &mut plans,
                &mut plan_paths,
                heap_alloc,
            )?;
            dir
        }
        TargetScope::Walk { dir, start, display_prefix } => {
            let mut candidate_paths: OwnVec<Path, Alloc<'static>> = OwnVec::new_in(heap_alloc);
            collect_rs_files(
                cx,
                &dir,
                start.as_ref(),
                skip_tests,
                frame,
                &mut candidate_paths,
            )?;

            let mut loader = crate::source_io::WorkspaceSourceLoader::open(cx, &dir);
            let max_bytes = usize::try_from(MAX_FILE_BYTES).unwrap_or(usize::MAX);
            loader.read_batch_utf8_strict(
                cx,
                candidate_paths.as_slice(),
                max_bytes,
                &mut raw_buf,
                |idx, src| {
                    let rel = &candidate_paths.as_slice()[idx];
                    let display_owned =
                        make_display_path(display_prefix.as_ref(), rel.as_str(), frame);
                    match apply_rule_to_file_in(
                        display_owned.as_str(),
                        src,
                        &rule,
                        add_use,
                        heap_alloc,
                    ) {
                        Ok(Some(plan)) => {
                            plans.push(plan);
                            plan_paths.push(rel.clone());
                            Ok(())
                        }
                        Ok(None) => Ok(()),
                        Err(err) => Err(CliError::UsageText(crate::format_usage_text(
                            &format_args!("`blaze codemod`: {err}"),
                        ))),
                    }
                },
            )?;
            dir
        }
    };

    if apply {
        for (rel, plan) in plan_paths.as_slice().iter().zip(plans.as_slice().iter()) {
            crate::check_cancelled()?;
            target_dir.publish_unsynced(
                cx,
                rel,
                Content::bytes(plan.rewritten.as_bytes()),
                Unsynced::No,
            )?;
        }
    }

    let mut rendered: OwnString<Alloc<'static>> = OwnString::new_in(heap_alloc);
    let fmt_res = if json {
        format_plan_json_into(plans.as_slice(), apply, &mut rendered)
    } else {
        format_plan_text_into(plans.as_slice(), apply, &mut rendered)
    };
    if fmt_res.is_err() {
        return Err(CliError::Text { what: "`blaze codemod`: failed to format output" });
    }
    if !rendered.is_empty() {
        out.write_all(cx, rendered.as_bytes())?;
    }
    Ok(Status::OK)
}

fn select_rule<'a>(parsed: &bstd::cli::Matches<'a, Alloc<'_>>) -> Result<RuleKind<'a>, CliError> {
    let pattern = parsed.opt("pattern");
    let replace = parsed.opt("replace");
    let rename_path = parsed.opt("rename-path");
    let to = parsed.opt("to");
    let string_exact = parsed.opt("string-exact");
    let string_prefix = parsed.opt("string-prefix");
    let replace_expr = parsed.opt("replace-expr");

    let has_pattern = pattern.is_some() || replace.is_some();
    let has_rename = rename_path.is_some() || to.is_some();
    let has_string =
        string_exact.is_some() || string_prefix.is_some() || replace_expr.is_some();

    let active = usize::from(has_pattern) + usize::from(has_rename) + usize::from(has_string);
    if active == 0 {
        return Err(CliError::Usage(
            "`blaze codemod` requires one rule: `--pattern <pat> --replace <tpl>`, `--rename-path <old> --to <new>`, or `--string-exact`/`--string-prefix <str> --replace-expr <expr>`",
        ));
    }
    if active > 1 {
        return Err(CliError::Usage(
            "`blaze codemod`: specify only one rule kind (`--pattern`, `--rename-path`, or `--string-exact`/`--string-prefix`)",
        ));
    }

    if has_pattern {
        let Some(pat) = pattern else {
            return Err(CliError::Usage("`blaze codemod`: `--replace` requires `--pattern <pat>`"));
        };
        let Some(rep) = replace else {
            return Err(CliError::Usage("`blaze codemod`: `--pattern` requires `--replace <tpl>`"));
        };
        return Ok(RuleKind::TokenPattern { pattern: pat, replace: rep });
    }

    if has_rename {
        let Some(from) = rename_path else {
            return Err(CliError::Usage("`blaze codemod`: `--to` requires `--rename-path <old>`"));
        };
        let Some(dest) = to else {
            return Err(CliError::Usage("`blaze codemod`: `--rename-path` requires `--to <new>`"));
        };
        return Ok(RuleKind::RenamePath { from, to: dest });
    }

    if string_exact.is_some() && string_prefix.is_some() {
        return Err(CliError::Usage(
            "`blaze codemod`: pass either `--string-exact` or `--string-prefix`, not both",
        ));
    }
    let Some(expr) = replace_expr else {
        return Err(CliError::Usage(
            "`blaze codemod`: `--string-exact` and `--string-prefix` require `--replace-expr <expr>`",
        ));
    };
    if let Some(exact) = string_exact {
        return Ok(RuleKind::StringLiteral {
            match_kind: StringMatch::Exact(exact),
            replace_expr: expr,
            skip_attrs: true,
        });
    }
    if let Some(prefix) = string_prefix {
        return Ok(RuleKind::StringLiteral {
            match_kind: StringMatch::Prefix(prefix),
            replace_expr: expr,
            skip_attrs: true,
        });
    }
    Err(CliError::Usage(
        "`blaze codemod`: `--replace-expr` requires `--string-exact <str>` or `--string-prefix <str>`",
    ))
}

enum TargetScope {
    Walk {
        dir: Dir<ReadWrite>,
        start: Option<Path>,
        display_prefix: Option<OwnString<Alloc<'static>>>,
    },
    SingleFile {
        dir: Dir<ReadWrite>,
        rel: Path,
        display_path: OwnString<Alloc<'static>>,
    },
}

fn resolve_target_scope(
    cx: &Cx,
    fs: &Fs,
    target_arg: Option<&str>,
    frame: &Frame,
    heap_alloc: Alloc<'static>,
) -> Result<TargetScope, CliError> {
    if let Some(raw) = target_arg
        && raw.starts_with('/')
    {
        let trimmed = raw.trim_end_matches('/');
        if trimmed.is_empty() {
            return Err(CliError::Usage(
                "`blaze codemod`: `--in /` is too broad; pass a workspace or subdirectory",
            ));
        }
        if trimmed.ends_with(".rs") {
            let Some((folder, leaf)) = trimmed.rsplit_once('/') else {
                return Err(CliError::Usage("`blaze codemod`: invalid absolute file path"));
            };
            let folder_rel = folder.strip_prefix('/').unwrap_or("");
            if folder_rel.is_empty() {
                return Err(CliError::Usage(
                    "`blaze codemod`: target file directly in `/` is not supported",
                ));
            }
            let dir = fs.home(cx, "/", &Path::new(folder_rel)?).map_err(|err| {
                CliError::UsageText(crate::format_usage_text(&format_args!(
                    "`blaze codemod`: cannot open `{folder}`: {err}"
                )))
            })?;
            let rel = Path::new(leaf)?;
            if let Some(meta) = dir.stat(cx, &rel)?
                && meta.len > MAX_FILE_BYTES
            {
                return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                    "`blaze codemod`: `{trimmed}` exceeds {MAX_FILE_BYTES}-byte safety cap"
                ))));
            }
            return Ok(TargetScope::SingleFile {
                dir,
                rel,
                display_path: OwnString::from_str_in(trimmed, heap_alloc),
            });
        }

        let dir_rel = trimmed.strip_prefix('/').unwrap_or("");
        let dir = fs.home(cx, "/", &Path::new(dir_rel)?).map_err(|err| {
            CliError::UsageText(crate::format_usage_text(&format_args!(
                "`blaze codemod`: cannot open `{trimmed}`: {err}"
            )))
        })?;
        return Ok(TargetScope::Walk {
            dir,
            start: None,
            display_prefix: Some(OwnString::from_str_in(trimmed, heap_alloc)),
        });
    }

    match crate::checkout::checkout(target_arg, frame)? {
        crate::checkout::Checkout::Here => Ok(TargetScope::Walk {
            dir: fs.root(),
            start: None,
            display_prefix: None,
        }),
        crate::checkout::Checkout::Under(rel) => {
            let root = fs.root();
            match root.stat(cx, &rel)? {
                Some(meta) if meta.dir => Ok(TargetScope::Walk {
                    dir: root,
                    start: Some(rel),
                    display_prefix: None,
                }),
                Some(meta) => {
                    if meta.len > MAX_FILE_BYTES {
                        return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                            "`blaze codemod`: `{}` exceeds {MAX_FILE_BYTES}-byte safety cap",
                            rel.as_str()
                        ))));
                    }
                    let display_path = OwnString::from_str_in(rel.as_str(), heap_alloc);
                    Ok(TargetScope::SingleFile { dir: root, rel, display_path })
                }
                None => {
                    // Surface standard typed `FsError(FsKind::NotFound)` naming the missing path.
                    let dir = fs.open_dir(cx, &rel)?;
                    Ok(TargetScope::Walk {
                        dir,
                        start: None,
                        display_prefix: Some(OwnString::from_str_in(rel.as_str(), heap_alloc)),
                    })
                }
            }
        }
    }
}

fn is_skipped_dir(name: &str, skip_tests: bool) -> bool {
    if SKIPPED_DIRS.contains(&name) {
        return true;
    }
    skip_tests && name == "tests"
}

fn is_test_rs_file(name: &str) -> bool {
    name == "tests.rs" || name.ends_with("_tests.rs") || name.ends_with("_test.rs")
}

fn collect_rs_files(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    start: Option<&Path>,
    skip_tests: bool,
    frame: &Frame,
    out: &mut OwnVec<Path, Alloc<'static>>,
) -> Result<(), CliError> {
    let walk_res = dir.walk(cx, start, WALK_LIMITS, frame, |entries, enter| -> Result<(), CliError> {
        for i in 0..entries.len() {
            let name = entries.name(i);
            match entries.kind(i) {
                EntryKind::Dir => {
                    if !is_skipped_dir(name, skip_tests) {
                        enter.enter(i);
                    }
                }
                EntryKind::File => {
                    if !name.ends_with(".rs") {
                        continue;
                    }
                    if skip_tests && is_test_rs_file(name) {
                        continue;
                    }
                    if out.len() >= MAX_FILES {
                        return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                            "`blaze codemod`: exceeded {MAX_FILES}-file limit; narrow scope with `--in <dir>`"
                        ))));
                    }
                    if entries.len_of(i) > MAX_FILE_BYTES {
                        return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                            "`blaze codemod`: `{name}` exceeds {MAX_FILE_BYTES}-byte safety cap"
                        ))));
                    }
                    let path = entries.path(i)?;
                    out.push(path);
                }
                EntryKind::Link
                | EntryKind::Other
                | EntryKind::Gone
                | EntryKind::Unknown => {}
            }
        }
        Ok(())
    });

    match walk_res {
        Ok(_) => Ok(()),
        Err(WalkError::Fs(err)) => Err(CliError::Fs(err)),
        Err(WalkError::Name(err)) => Err(CliError::Path(err)),
        Err(WalkError::Visit(err)) => Err(err),
        Err(
            other @ (WalkError::Limit { .. }
            | WalkError::NotAFolder { .. }
            | WalkError::NoSuchEntry { .. }),
        ) => Err(CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: {other}"
        )))),
    }
}

fn make_display_path<'f>(
    prefix: Option<&OwnString<Alloc<'static>>>,
    rel: &str,
    frame: &'f Frame,
) -> OwnString<&'f Frame> {
    let Some(pre) = prefix else {
        return OwnString::from_str_in(rel, frame);
    };
    let mut joined = OwnString::with_capacity_in(pre.len().saturating_add(1).saturating_add(rel.len()), frame);
    joined.push_str(pre.as_str());
    joined.push('/');
    joined.push_str(rel);
    joined
}

fn process_one_file(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel: &Path,
    display_path: &str,
    rule: &RuleKind<'_>,
    add_use: Option<&str>,
    raw_buf: &mut Bytes<'_>,
    plans: &mut OwnVec<FilePlan<Alloc<'static>>, Alloc<'static>>,
    plan_paths: &mut OwnVec<Path, Alloc<'static>>,
    heap_alloc: Alloc<'static>,
) -> Result<(), CliError> {
    raw_buf.clear();
    dir.read_all(cx, rel, raw_buf)?;
    let src = core::str::from_utf8(raw_buf.as_slice()).map_err(|_| CliError::Text {
        what: "`blaze codemod`: `.rs` source file is not valid UTF-8",
    })?;

    match apply_rule_to_file_in(display_path, src, rule, add_use, heap_alloc) {
        Ok(Some(plan)) => {
            plans.push(plan);
            plan_paths.push(rel.clone());
            Ok(())
        }
        Ok(None) => Ok(()),
        Err(err) => Err(CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: {err}"
        )))),
    }
}
