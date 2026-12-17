//! `blaze codemod`: LLM-first syntax-aware Rust codemod CLI driver over `blaze-codemod`,
//! `bstd::fs`, and `bstd::cli` (dry-run by default).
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
//! - `--apply` (atomically publish rewritten files via `FileLock::publish_synced`; dry-run otherwise)
//! - `--json` (emit deterministic JSON summary and hunks)

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_codemod::{
    RuleKind, StringMatch, apply_rule_to_file_in, format_plan_json_into,
    format_plan_text_into, validate_rule,
};
use blaze_own::cap::String as CapString;
use blaze_own::{Alloc, Erased, Heap};
use blaze_tool_rt::guarded::{Scratch, guard};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::digest::blake3;
use bstd::entry::Status;
use bstd::fs::{Dir, EntryKind, Fs, FsError, FsKind, HomeWhy, LookAt, ReadWrite, WalkLimits};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::ownership::ArenaStrBuilder;
use bstd::path::Path;

use crate::CliError;

/// Maximum `.rs` files processed in a single `blaze codemod` invocation (Rule 18 bounded work).
const MAX_FILES: usize = 8192;

/// Maximum size of a single `.rs` source file processed by `blaze codemod` (16 MiB).
const MAX_FILE_BYTES: u64 = 16 * 1024 * 1024;

/// Bound tokenization, expanded replacements and previews together. A single long
/// source line can otherwise be repeated once for every match on that line.
const MAX_PLAN_BYTES: usize = 512 << 20;

/// Bounded directory walk limits (Rule 18).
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
    let erased = Erased::new(frame);
    let frame_alloc = erased.handle();
    let argv = with alloc = frame_alloc {
        let mut argv = Scratch::with_capacity(args.len().saturating_sub(1));
        argv.extend_from_iter(args.each().skip(1));
        argv
    };

    let parsed = match parse_in(&BLAZE_APP, argv.as_slice(), frame_alloc) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. }) => {
            let help = blaze_tool_rt::entry::render_help(cx, Some("codemod"), out.is_terminal())
                .map_err(|what| CliError::Text { what })?;
            out.write_all(cx, help.as_bytes())?;
            return Ok(Status::OK);
        }
        Ok(ParseOutcome::Version { name, version }) => {
            out.write_all(cx, name.as_bytes())?;
            out.write_all(cx, b" ")?;
            out.write_all(cx, version.as_bytes())?;
            out.write_all(cx, b"\n")?;
            return Ok(Status::OK);
        }
        Err(err) => return Err(crate::parse_error_to_cli(err)),
    };

    let rule = select_rule(&parsed)?;
    let add_use = parsed.opt("add-use");
    // A second scope must never silently override the intended rewrite boundary.
    let targets = parsed.opt_all("in", frame_alloc)
        .map_err(|err| CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: cannot collect targets: {err:?}"
        ))))?;
    let target_arg = match (targets.as_slice(), parsed.positionals()) {
        ([], []) => None,
        ([path], []) | ([], [path]) => Some(*path),
        _ => return Err(CliError::Usage("`blaze codemod`: supply one target via `--in` or PATH")),
    };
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
    let scope = resolve_target_scope(cx, fs, target_arg, frame)?;

    let root = fs.root();
    let mem = root.world().need_mem()?;
    let planning = mem.arena("codemod plan", MAX_PLAN_BYTES).map_err(|err| {
        CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: cannot reserve planning memory: {err}"
        )))
    })?;
    let mut plans = with alloc = heap_alloc { Scratch::new() };
    let mut sources = with alloc = heap_alloc { Scratch::new() };
    let mut raw_buf = Bytes::new_in(frame, "codemod source");
    let mut candidates = with alloc = heap_alloc { Scratch::new() };
    let (dir, prefix) = match scope {
        TargetScope::SingleFile { dir, rel, display_prefix } => {
            with alloc = heap_alloc { candidates.push(rel); }
            (dir, display_prefix)
        }
        TargetScope::Walk { dir, start, display_prefix } => {
            let in_tests = target_arg.is_some_and(|path| path.split('/').any(|p| p == "tests"));
            with alloc = heap_alloc {
                collect_rs_files(
                    cx, &dir, start.as_ref(), skip_tests, skip_tests && in_tests, frame, &mut candidates,
                )?;
            }
            (dir, display_prefix)
        }
    };

    for rel in candidates.as_slice() {
        crate::check_cancelled()?;
        let mut joined = guard(CapString::new(), heap_alloc);
        let display = match prefix {
            Some(pre) => {
                with alloc = heap_alloc {
                    joined.0.push_str(pre);
                    joined.0.push('/');
                    joined.0.push_str(rel.as_str());
                }
                joined.as_str()
            }
            None => rel.as_str(),
        };
        if skip_tests && is_test_path(display) {
            continue;
        }
        let original = read_source(cx, &dir, rel, &mut raw_buf)?;
        let src = core::str::from_utf8(raw_buf.as_slice()).map_err(|err| {
            CliError::UsageText(crate::format_usage_text(&format_args!(
                "`blaze codemod`: invalid UTF-8 in `{display}`: {err}"
            )))
        })?;
        let plan = apply_rule_to_file_in(display, src, &rule, add_use, planning.alloc())
            .map_err(|err| CliError::UsageText(crate::format_usage_text(&format_args!(
                "`blaze codemod`: {err} in `{display}`"
            ))))?;
        if let Some(plan) = plan {
            // Do not emit a replacement that the next invocation cannot read.
            if u64::try_from(plan.rewritten.as_bytes().len()).map_err(|err| {
                CliError::UsageText(crate::format_usage_text(&format_args!(
                    "`blaze codemod`: invalid rewritten length for `{display}`: {err}"
                )))
            })? > MAX_FILE_BYTES {
                return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                    "`blaze codemod`: rewrite exceeds {MAX_FILE_BYTES}-byte safety cap for `{display}`"
                ))));
            }
            if apply {
                if src == plan.rewritten.as_str() {
                    with alloc = heap_alloc { sources.push(None); }
                } else if original.mode & 0o111 != 0 {
                    return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                        "`blaze codemod`: cannot preserve executable mode on `{display}`"
                    ))));
                } else {
                    with alloc = heap_alloc { sources.push(Some((rel.clone(), original, blake3(src.as_bytes())))); }
                }
            }
            with alloc = heap_alloc { plans.push(plan); }
        }
    }

    let mut rendered = ArenaStrBuilder::new(planning.as_arena());
    let fmt_res = if json {
        format_plan_json_into(plans.as_slice(), apply, &mut rendered)
    } else {
        format_plan_text_into(plans.as_slice(), apply, &mut rendered)
    };
    if fmt_res.is_err() {
        return Err(CliError::Text {
            what: "`blaze codemod`: preview exceeds planning budget; narrow scope with `--in`",
        });
    }
    // Finish planning and rendering before the first mutation. Recheck each
    // source immediately before replacement to catch edits made during the walk.
    if apply {
        for (source, plan) in sources.as_slice().iter().zip(plans.as_slice()) {
            let Some((rel, original, digest)) = source else { continue };
            crate::check_cancelled()?;
            let lock = blaze_tool_rt::env_files::replacement_lock(cx, &dir, rel)?;
            let result = read_source(cx, &dir, rel, &mut raw_buf).and_then(|current| {
                if current != *original || &blake3(raw_buf.as_slice()) != digest {
                    return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                        "`blaze codemod`: source changed during planning: `{}`", rel.as_str()
                    ))));
                }
                lock.publish_synced(cx, rel, plan.rewritten.as_bytes()).map_err(CliError::Fs)
            });
            let unlock = lock.unlock(cx).map_err(CliError::Fs);
            result.and(unlock)?;
        }
    }
    if !rendered.as_str().is_empty() {
        out.write_all(cx, rendered.as_str().as_bytes())?;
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

enum TargetScope<'a> {
    Walk {
        dir: Dir<ReadWrite>,
        start: Option<Path>,
        display_prefix: Option<&'a str>,
    },
    SingleFile {
        dir: Dir<ReadWrite>,
        rel: Path,
        display_prefix: Option<&'a str>,
    },
}

fn resolve_target_scope<'a>(
    cx: &Cx,
    fs: &Fs,
    target_arg: Option<&'a str>,
    frame: &Frame,
) -> Result<TargetScope<'a>, CliError> {
    if target_arg == Some("") {
        return Err(CliError::Usage("`blaze codemod`: empty target; use `.` for the workspace"));
    }
    if let Some(raw) = target_arg.filter(|s| s.starts_with('/')) {
        let trimmed = raw.trim_end_matches('/');
        let Some((parent, leaf)) = trimmed.rsplit_once('/') else {
            return Err(CliError::Usage(
                "`blaze codemod`: `--in /` is too broad; pass a workspace or subdirectory",
            ));
        };
        // A single explicit file may have any name, just like a relative
        // target. Only the filesystem can distinguish it from a directory.
        let relative = trimmed.strip_prefix('/').ok_or(CliError::Usage(
            "`blaze codemod`: expected an absolute target",
        ))?;
        // Keep all absolute path components beneath the driver's root so that
        // confined listings and reads also check links in the parent chain.
        let folder = crate::checkout::checked_path(relative)?;
        let cannot_open = |err: bstd::fs::HomeError| {
            CliError::UsageText(crate::format_usage_text(&format_args!(
                "`blaze codemod`: cannot open `{trimmed}`: {err}"
            )))
        };
        let rel = crate::checkout::checked_path(leaf)?;
        match fs.home(cx, "/", &folder) {
            Ok(dir) => {
                return Ok(TargetScope::Walk { dir, start: None, display_prefix: Some(trimmed) });
            }
            Err(bstd::fs::HomeError {
                why: HomeWhy::Fs(FsError { kind: FsKind::NotADirectory, .. }), ..
            }) if !raw.ends_with('/') => {}
            Err(err) => return Err(cannot_open(err)),
        }
        let Some(name) = parent.strip_prefix('/') else {
            return Err(CliError::Usage(
                "`blaze codemod`: target file directly in `/` is not supported",
            ));
        };
        let dir = fs.home(cx, "/", &crate::checkout::checked_path(name)?).map_err(cannot_open)?;
        return Ok(TargetScope::SingleFile { dir, rel, display_prefix: Some(parent) });
    }
    let dir = fs.root();
    let rel = match crate::checkout::checkout(target_arg, frame)? {
        crate::checkout::Checkout::Here => {
            return Ok(TargetScope::Walk { dir, start: None, display_prefix: None });
        }
        crate::checkout::Checkout::Under(rel) => rel,
    };
    match dir.stat(cx, &rel)? {
        Some(meta) if meta.dir => Ok(TargetScope::Walk { dir, start: Some(rel), display_prefix: None }),
        Some(_) if target_arg.is_some_and(|raw| raw.ends_with('/') || raw.ends_with("/.")) => {
            Err(CliError::Usage("`blaze codemod`: expected a directory, found a file"))
        }
        Some(_) => Ok(TargetScope::SingleFile { dir, rel, display_prefix: None }),
        None => Err(CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: no such target `{}`", target_arg.unwrap_or(".")
        )))),
    }
}

fn is_test_path(path: &str) -> bool {
    let mut parts = path.rsplit('/');
    let name = parts.next().unwrap_or("");
    is_test_rs_file(name) || parts.any(|part| part == "tests")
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
    skip_root: bool,
    frame: &Frame,
    out: &mut Scratch<'_, Path>,
) -> Result<(), CliError> using alloc: Alloc<'_> {
    use crate::checkout::{WalkFailure, walk_confined};

    walk_confined(cx, dir, start, WALK_LIMITS, frame, |path, kind, size| {
        crate::check_cancelled()?;
        if skip_root {
            return Ok(false);
        }
        let name = path.file_name();
        match kind {
            EntryKind::Dir => return Ok(!is_skipped_dir(name, skip_tests)),
            EntryKind::File => {
                if !name.ends_with(".rs") || (skip_tests && is_test_rs_file(name)) {
                    return Ok(false);
                }
                if out.len() >= MAX_FILES {
                    return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                        "`blaze codemod`: exceeded {MAX_FILES}-file limit; narrow scope with `--in <dir>`"
                    ))));
                }
                if size > MAX_FILE_BYTES {
                    return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                        "`blaze codemod`: `{name}` exceeds {MAX_FILE_BYTES}-byte safety cap"
                    ))));
                }
                out.push(path);
            }
            EntryKind::Link | EntryKind::Other => {}
            EntryKind::Gone | EntryKind::Unknown => {
                return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                    "`blaze codemod`: cannot classify `{}` ({kind:?})", path.as_str()
                ))));
            }
        }
        Ok(false)
    }).map_err(|error| match error {
        WalkFailure::Fs(err) => CliError::Fs(err),
        WalkFailure::Path(err) => CliError::Path(err),
        WalkFailure::Missing(err) => CliError::Missing(err),
        WalkFailure::Visit(err) => err,
        WalkFailure::Absent(path) => CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: missing directory `{}`", path.as_str()
        ))),
        WalkFailure::Limit(message) => CliError::Usage(message),
    })
}

fn read_source(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel: &Path,
    buf: &mut Bytes<'_>,
) -> Result<LookAt, CliError> {
    buf.clear();
    let original = dir.look(cx, rel)?;
    let meta = original.look;
    if meta.kind != EntryKind::File {
        return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: expected regular source `{}`, found {:?}", rel.as_str(), meta.kind
        ))));
    }
    if meta.len > MAX_FILE_BYTES {
        return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: `{}` exceeds {MAX_FILE_BYTES}-byte safety cap", rel.as_str()
        ))));
    }
    let expected = usize::try_from(meta.len).map_err(|err| {
        CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: source length {} exceeds address space: {err}", meta.len
        )))
    })?;
    // One extra byte detects growth without allocating for an unbounded file.
    if dir.read_range_confined(cx, rel, 0, expected.saturating_add(1), buf)? != expected
        || buf.len() != expected
        || dir.look(cx, rel)? != original
    {
        return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: source changed while reading `{}`", rel.as_str()
        ))));
    }
    Ok(original)
}

#[cfg(test)]
mod tests {
    use bstd::args::{ArgList, Args};
    use bstd::io::{Io, Limits, SimWorld};

    use super::{CliError, command, is_test_path};

    #[test]
    fn missing_target_is_not_an_empty_successful_walk() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("files") };
        let Ok(out) = io.need_out() else { panic!("stdout") };
        let heap = blaze_own::testing::heap();
        let args = Args::from_list(ArgList::from_slices_in(
            &["blaze", "codemod", "--rename-path", "old", "--to", "new", "--in", "missing"],
            heap.shared(),
        ));
        assert!(matches!(
            command(&cx, &args, &fs, &out, heap),
            Err(CliError::UsageText(message)) if message.as_str().contains("no such target")
        ));
    }

    #[test]
    fn rejects_ambiguous_apply_scope_before_walking() {
        let io = Io::simulated(SimWorld::new(4, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("files") };
        let Ok(out) = io.need_out() else { panic!("stdout") };
        let heap = blaze_own::testing::heap();
        let args = Args::from_list(ArgList::from_slices_in(
            &["blaze", "codemod", "--rename-path", "old", "--to", "new", "--apply", "--in", ".", "src"],
            heap.shared(),
        ));
        assert!(matches!(
            command(&cx, &args, &fs, &out, heap),
            Err(CliError::Usage(message)) if message.contains("one target")
        ));
    }

    #[test]
    fn absolute_file_selection_does_not_depend_on_an_extension() {
        let io = Io::simulated(SimWorld::new(2, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("files") };
        let Ok(file) = bstd::path::Path::new("repo/script") else { panic!("path") };
        if let Err(err) = fs.root().publish_synced(&cx, &file, bstd::fs::Content::bytes(b"old()")) {
            panic!("could not publish script: {err}");
        }
        for raw in ["/repo/script/", "repo/script/", "repo/script/."] {
            assert!(super::resolve_target_scope(&cx, &fs, Some(raw), cx.frame()).is_err());
        }
        let Ok(scope) = super::resolve_target_scope(&cx, &fs, Some("/repo/script"), cx.frame()) else {
            panic!("could not resolve absolute target");
        };
        match scope {
            super::TargetScope::SingleFile { dir, rel, display_prefix } => {
                assert_eq!(display_prefix, Some("/repo"));
                assert_eq!(rel.as_str(), "script");
                assert!(matches!(dir.stat(&cx, &rel), Ok(Some(_))));
            }
            super::TargetScope::Walk { .. } => panic!("file treated as a directory"),
        }
    }

    #[test]
    fn apply_refuses_to_drop_execute_bits_before_replacing_any_source() {
        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("files") };
        let dir = fs.root();
        let Ok(out) = io.need_out() else { panic!("stdout") };
        let heap = blaze_own::testing::heap();
        let Ok(first) = bstd::path::Path::new("repo/src/a.rs") else { panic!("first path") };
        let Ok(script) = bstd::path::Path::new("repo/src/z.rs") else { panic!("script path") };
        for path in [&first, &script] {
            if let Err(err) = dir.publish_synced(&cx, path, bstd::fs::Content::bytes(b"old()")) {
                panic!("could not publish source: {err}");
            }
        }
        if let Err(err) = dir.set_mode_synced(&cx, &script, bstd::fs::FileMode::EXECUTABLE) {
            panic!("could not set executable mode: {err}");
        }
        let args = Args::from_list(ArgList::from_slices_in(
            &["blaze", "codemod", "--rename-path", "old", "--to", "new", "--in", "/repo", "--apply"],
            heap.shared(),
        ));
        assert!(matches!(
            command(&cx, &args, &fs, &out, heap),
            Err(CliError::UsageText(message)) if message.as_str().contains("executable mode")
        ));
        let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "source");
        if let Err(err) = super::read_source(&cx, &dir, &first, &mut bytes) {
            panic!("could not read unchanged source: {err}");
        }
        assert_eq!(bytes.as_slice(), b"old()");
    }

    #[test]
    fn explicitly_targeted_tests_follow_the_walk_policy() {
        assert!(is_test_path("tests/nested/α.rs"));
        assert!(is_test_path("/repo/src/α_tests.rs"));
        assert!(is_test_path("src/tests.rs"));
        assert!(!is_test_path("latest_tests/src/contest.rs"));
    }
}
