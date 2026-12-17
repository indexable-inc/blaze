//! Thin CLI driver for `blaze-bstd-convert`.
//!
//! All analysis, decision planning, state-machine compilation, and AST/manifest rewriting happen
//! in the pure sans-IO library crate; this binary only reads files, prompts stdin/stdout in `ask`
//! mode, and writes converted files to the requested output directory.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use blaze_own::{DropWith, LinearGuard, cap::Vec as CapVec};
use syntax::{AstNode, ast::{self, HasName}};

use blaze_bstd_convert::{
    Decisions, SmAllocMode, WorkspaceSnapshot, analyze_workspace, build_questions,
    compile_file_functions_opts, convert_workspace,
    report::{
        render_analysis_json, render_analysis_markdown, render_conversion_markdown,
        render_questions_markdown,
    },
    rewrite::{insert_no_std_header, machine_imports, modern_source_issue, rewrite_manifest, rewrite_rust_no_std_core},
};

const USAGE: &str = "\
blaze-bstd-convert: convert Rust workspaces from std + third-party crates onto bstd & explicit sans-IO state machines

USAGE:
  blaze-bstd-convert analyze     <workspace-dir> [--json]
  blaze-bstd-convert questions   <workspace-dir> [--out <decisions.json>] [--md]
  blaze-bstd-convert ask         <workspace-dir> --out <decisions.json>
  blaze-bstd-convert lift        <file.rs> [--fn <name>] [--plain-alloc]
  blaze-bstd-convert convert     <workspace-dir> --out <dest-dir> [--decisions <decisions.json> | --defaults] [--crate <name>]... [--bstd-path <path>]
  blaze-bstd-convert no-std-core <crate-dir>... [--write]
  blaze-bstd-convert verify      <converted-dir>
";

fn output(args: std::fmt::Arguments<'_>) -> Result<(), String> {
    io::stdout().write_fmt(args).map_err(|e| format!("write stdout: {e}"))
}

fn output_line(args: std::fmt::Arguments<'_>) -> Result<(), String> {
    output(format_args!("{args}\n"))
}

fn main() -> ExitCode {
    match execute().and_then(|()| io::stdout().flush().map_err(|e| format!("flush stdout: {e}"))) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => match writeln!(io::stderr(), "error: {err}") {
            Ok(()) => ExitCode::FAILURE,
            // A separate status distinguishes failure to report the diagnostic.
            Err(_) => ExitCode::from(2),
        },
    }
}

fn execute() -> Result<(), String> {
    // Acquire the process heap once for arguments, workspace traversal and parsing.
    let heap = blaze_own::Heap::process();
    let alloc = heap.alloc();
    let mut args = LinearGuard::new(CapVec::new(), |v: CapVec<String>| v.drop_with(alloc));
    for arg in std::env::args_os().skip(1) {
        let Ok(arg) = arg.into_string() else {
            return Err("arguments must be UTF-8".to_owned());
        };
        with alloc = alloc { args.try_push(arg) }.map_err(|e| format!("collect arguments: {}", e.why))?;
    }
    if matches!(args.first().map(String::as_str), None | Some("-h" | "--help" | "help")) {
        output(format_args!("{USAGE}"))?;
        return Ok(());
    }

    run(args.as_slice(), alloc)
}

fn run(args: &[String], alloc: blaze_own::Alloc<'_>) -> Result<(), String> {
    let command = args.first().ok_or("missing command")?.as_str();
    if matches!(command, "analyze" | "questions" | "ask" | "lift" | "verify" | "convert") {
        validate_args(command, args)?;
    }
    match command {
        "analyze" => {
            let root = args.get(1).ok_or_else(|| "analyze requires <workspace-dir>".to_owned())?;
            let json = args.iter().any(|a| a == "--json");
            let snap = load_analysis_inputs(Path::new(root), alloc)?;
            let analysis = analyze_workspace(&snap, alloc);
            if json {
                output_line(format_args!("{}", render_analysis_json(&analysis, alloc).map_err(|e| e.to_string())?))?;
            } else {
                output(format_args!("{}", render_analysis_markdown(&analysis)))?;
            }
            Ok(())
        }
        "questions" => {
            let root = args.get(1).ok_or_else(|| "questions requires <workspace-dir>".to_owned())?;
            let out_path = flag_value(args, "--out");
            let snap = load_analysis_inputs(Path::new(root), alloc)?;
            let analysis = analyze_workspace(&snap, alloc);
            let questions = build_questions(&analysis);
            if let Some(path) = out_path {
                let defaults = Decisions::from_recommended(&questions);
                let json = defaults.to_json(alloc).map_err(|e| e.to_string())?;
                write_new(Path::new(path), &json, None)?;
                output_line(format_args!("Wrote recommended decisions template ({} questions) to {path}", questions.len()))?;
            } else {
                output(format_args!("{}", render_questions_markdown(&questions)))?;
            }
            Ok(())
        }
        "ask" => {
            let root = args.get(1).ok_or_else(|| "ask requires <workspace-dir>".to_owned())?;
            let out_path = flag_value(args, "--out")
                .ok_or_else(|| "ask requires --out <decisions.json>".to_owned())?;
            let snap = load_analysis_inputs(Path::new(root), alloc)?;
            let analysis = analyze_workspace(&snap, alloc);
            let questions = build_questions(&analysis);
            let decisions = run_interactive_qa(&questions)?;
            let json = decisions.to_json(alloc).map_err(|e| e.to_string())?;
            write_new(Path::new(out_path), &json, None)?;
            output_line(format_args!("\nSaved {} answers to {out_path}.", decisions.answers.len()))?;
            Ok(())
        }
        "lift" => {
            let file = args.get(1).ok_or_else(|| "lift requires <file.rs>".to_owned())?;
            let only_fn = flag_value(args, "--fn");
            let plain_alloc = args.iter().any(|a| a == "--plain-alloc");
            let mode = if plain_alloc {
                SmAllocMode::PlainAlloc
            } else {
                SmAllocMode::BstdExplicitAlloc
            };
            let src = read_text(Path::new(file), MAX_SOURCE_BYTES)?;
            let machines = with alloc = alloc { compile_file_functions_opts(&src, only_fn, None, mode) }
                .map_err(|refusal| format!("lift {file}: {refusal}"))?;
            if machines.is_empty() {
                return Err(format!("no effectful / IO functions found in {file}"));
            }
            let mut imports = BTreeSet::new();
            for sm in machines.iter() {
                for part in [&sm.sans_io_code, &sm.bstd_driver_code, &sm.sim_test_code] {
                    machine_imports(part, &mut imports);
                }
            }
            output_line(format_args!("#![no_std]\n#![forbid(unsafe_code)]\n"))?;
            for import in imports {
                output_line(format_args!("{import}"))?;
            }
            for sm in machines.iter() {
                output_line(format_args!("// =========================================================================="))?;
                output_line(format_args!(
                    "// Function `{}` -> `{}` ({} states, max {} live vars saved / {} total locals)",
                    sm.fn_name,
                    sm.machine_name,
                    sm.state_count,
                    sm.liveness.max_live_at_suspend,
                    sm.liveness.total_locals
                ))?;
                output_line(format_args!("// ==========================================================================\n"))?;
                output_line(format_args!("{}", sm.sans_io_code))?;
                output_line(format_args!("{}", sm.bstd_driver_code))?;
                output_line(format_args!("{}", sm.sim_test_code))?;
            }
            Ok(())
        }
        "verify" => {
            let root = args.get(1).ok_or_else(|| "verify requires <converted-dir>".to_owned())?;
            let snap = load_workspace(Path::new(root), alloc)?;
            verify_converted_workspace(&snap, alloc)
        }
        "no-std-core" => {
            if let Some(bad) = args.iter().find(|a| a.starts_with("--") && *a != "--write") {
                return Err(format!("unknown no-std-core option {bad}"));
            }
            let mut writes = args.iter().filter(|a| *a == "--write");
            let write = writes.next().is_some();
            if writes.next().is_some() {
                return Err("duplicate option --write".to_owned());
            }
            let dirs = args.iter().skip(1).filter(|a| !a.starts_with("--"));
            if dirs.clone().next().is_none() || dirs.clone().any(|dir| dir.is_empty()) {
                return Err("no-std-core requires at least one <crate-dir>".to_owned());
            }
            for dir in dirs {
                convert_crate_dir_no_std_core(Path::new(dir), write, alloc)?;
            }
            Ok(())
        }
        "convert" => {
            let root = args.get(1).filter(|dir| !dir.is_empty() && !dir.starts_with("--"))
                .ok_or_else(|| "convert requires <workspace-dir>".to_owned())?;
            let out_dir = flag_value(args, "--out")
                .ok_or_else(|| "convert requires --out <dest-dir> (non-destructive output)".to_owned())?;
            let decisions_path = flag_value(args, "--decisions");
            let use_defaults = args.iter().any(|a| a == "--defaults");
            let bstd_path = flag_value(args, "--bstd-path");
            let only_crates = repeated_flag_values(args, "--crate");

            let snap = load_analysis_inputs(Path::new(root), alloc)?;
            let analysis = analyze_workspace(&snap, alloc);
            if analysis.crates.is_empty() {
                return Err(format!("no package manifests found in {root}"));
            }
            let questions = build_questions(&analysis);

            let mut decisions = if let Some(dpath) = decisions_path {
                let text = read_text(Path::new(dpath), blaze_json::Limits::SHIPPED.most_bytes)?;
                Decisions::from_json(&text, alloc).map_err(|e| e.to_string())?
            } else if use_defaults {
                Decisions::from_recommended(&questions)
            } else {
                return Err(format!(
                    "{} conversion decisions are open; pass `--decisions <file.json>`, run `ask` first, or pass `--defaults` for recommended bstd-first choices",
                    questions.len()
                ));
            };
            if let Some(bp) = bstd_path {
                decisions.bstd_path = Some(bp.to_owned());
            }
            for q in &questions {
                let answer = decisions.get(&q.id).ok_or_else(|| format!("missing decision {}", q.id))?;
                if !q.options.iter().any(|opt| opt.key == answer) {
                    return Err(format!("invalid decision {} = {answer}", q.id));
                }
            }

            decisions.validate_conversion().map_err(|e| format!("unsupported automatic conversion: {e}"))?;
            let filter = if only_crates.is_empty() {
                None
            } else {
                Some(only_crates)
            };

            if let Some(selected) = &filter {
                let names: BTreeSet<_> = analysis.crates.iter().map(|c| c.name.as_str()).collect();
                for name in selected {
                    if !names.contains(name.as_str()) {
                        return Err(format!("unknown crate {name}"));
                    }
                }
            }
            for krate in &analysis.crates {
                if filter.as_ref().is_some_and(|names| !names.contains(&krate.name)) {
                    continue;
                }
                for note in &krate.advisories {
                    writeln!(io::stderr(), "{}:{}: {}: {}", note.file, note.line, note.rule, note.detail)
                        .map_err(|e| format!("write conversion advisory: {e}"))?;
                }
            }
            let result = convert_workspace(&snap, &analysis, &decisions, filter.as_ref(), alloc)
                .map_err(|error| format!("stage conversion: {error}"))?;
            if result.crate_summaries.is_empty() {
                return Err("conversion refused, no files written".to_owned());
            }
            for krate in &analysis.crates {
                if filter.as_ref().is_some_and(|names| !names.contains(&krate.name)) {
                    continue;
                }
                let path = &krate.manifest_path;
                let manifest = result.files.get(path).ok_or_else(|| format!("missing {path}"))?;
                require_modern_edition(path, manifest, alloc)?;
            }
            for (path, text) in &result.files {
                if path.ends_with(".rs") && snap.files.get(path) != Some(text) {
                    require_modern_source(path, text)?;
                }
            }
            write_output_dir(Path::new(out_dir), &result.files, filter.as_ref(), &analysis)?;
            output(format_args!("{}", render_conversion_markdown(&result)))?;
            output_line(format_args!("\nConverted Rust sources and Cargo.toml files written to `{out_dir}`. Assets and other files are excluded."))?;
            Ok(())
        }
        other => Err(format!("unknown subcommand `{other}`\n\n{USAGE}")),
    }
}

fn validate_args(command: &str, args: &[String]) -> Result<(), String> {
    if args.get(1).is_some_and(|v| v.is_empty() || v.starts_with("--")) {
        return Err(format!("{command} requires an input path"));
    }
    let mut seen = BTreeSet::new();
    let mut iter = args.iter().skip(2);
    while let Some(arg) = iter.next() {
        if arg != "--crate" && !seen.insert(arg.as_str()) {
            return Err(format!("duplicate option {arg}"));
        }
        match (command, arg.as_str()) {
            ("convert", "--defaults") | ("analyze", "--json") | ("questions", "--md")
            | ("lift", "--plain-alloc") => {}
            ("convert", "--out" | "--decisions" | "--bstd-path" | "--crate")
            | ("ask" | "questions", "--out") | ("lift", "--fn") => {
                if !iter.next().is_some_and(|v| !v.is_empty() && !v.starts_with("--")) {
                    return Err(format!("{arg} requires a value"));
                }
            }
            _ => return Err(format!("unknown {command} option {arg}")),
        }
    }
    if seen.contains("--decisions") && seen.contains("--defaults") {
        return Err("choose either --decisions or --defaults".to_owned());
    }
    Ok(())
}

fn flag_value<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    args.iter().zip(args.iter().skip(1)).find_map(|(k, v)| (k == flag).then_some(v.as_str()))
}

fn repeated_flag_values(args: &[String], flag: &str) -> BTreeSet<String> {
    args.iter().zip(args.iter().skip(1))
        .filter(|(k, _)| *k == flag)
        .map(|(_, v)| v.clone())
        .collect()
}

fn run_interactive_qa(questions: &[blaze_bstd_convert::Question]) -> Result<Decisions, String> {
    let stdin = io::stdin();
    let mut lines = stdin.lock();
    let mut answers = BTreeMap::new();

    output_line(format_args!("Interactive `blaze-bstd-convert` Q&A ({} decisions). Press Enter for recommended.\n", questions.len()))?;
    for (idx, q) in questions.iter().enumerate() {
        output_line(format_args!("[{}/{}] {} ({})", idx + 1, questions.len(), q.id, q.category.as_str()))?;
        output_line(format_args!("  {}", q.prompt))?;
        for (oi, opt) in q.options.iter().enumerate() {
            let rec = if opt.recommended { " [default]" } else { "" };
            output_line(format_args!("    {}) {}{} — {}", oi + 1, opt.label, rec, opt.impact))?;
        }
        output(format_args!("  Choice [1-{} / Enter for default]: ", q.options.len()))?;
        io::stdout().flush().map_err(|e| format!("prompt {}: {e}", q.id))?;
        let mut input = String::new();
        let n = (&mut lines).take(4097).read_line(&mut input)
            .map_err(|e| format!("read answer for {}: {e}", q.id))?;
        if n == 0 {
            return Err(format!("EOF answering {}", q.id));
        }
        if n > 4096 {
            return Err(format!("answer for {} exceeds 4096 bytes", q.id));
        }
        let line = input.trim().to_owned();
        let chosen = if line.is_empty() {
            q.default_key().to_owned()
        } else if let Ok(n) = line.parse::<usize>() {
            n.checked_sub(1)
                .and_then(|index| q.options.get(index))
                .map(|o| o.key.clone())
                .ok_or_else(|| format!("invalid choice {n} for {}", q.id))?
        } else if q.options.iter().any(|o| o.key == line) {
            line
        } else {
            return Err(format!("invalid choice {line} for {}", q.id));
        };
        output_line(format_args!("  -> selected `{chosen}`\n"))?;
        answers.insert(q.id.clone(), chosen);
    }

    Ok(Decisions { answers, bstd_path: None })
}

// The analysis API cannot carry manifest diagnostics. Keep opaque nested
// manifests from silently turning into missing crates in CLI conversions.
fn load_analysis_inputs(root: &Path, alloc: blaze_own::Alloc<'_>) -> Result<WorkspaceSnapshot, String> {
    let snapshot = load_workspace(root, alloc)?;
    for (path, text) in &snapshot.files {
        if path == "Cargo.toml" || path.ends_with("/Cargo.toml") {
            let valid = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, alloc, |doc| {
                match doc.root().get("package") {
                    Some(package) => package.get("name").and_then(|name| name.as_str()).is_some_and(|s| !s.trim().is_empty()),
                    None => doc.root().get("workspace").is_some_and(|w| w.is_table()),
                }
            }).map_err(|error| format!("parse {path}: {error:?}"))?;
            if !valid {
                return Err(format!("{path} needs a package name or a workspace table"));
            }
        }
    }
    Ok(snapshot)
}

const MAX_SOURCE_BYTES: usize = 64 << 20;

// Bound the read itself, even for sparse files or inputs that grow after open.
fn read_text(path: &Path, limit: usize) -> Result<String, String> {
    if !fs::symlink_metadata(path).map_err(|e| format!("stat {}: {e}", path.display()))?.is_file() {
        return Err(format!("expected a regular file: {}", path.display()));
    }
    let file = fs::File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    if !file.metadata().map_err(|e| format!("inspect {}: {e}", path.display()))?.is_file() {
        return Err(format!("opened non-regular file: {}", path.display()));
    }
    let max_read = u64::try_from(limit).map_err(|e| format!("invalid byte limit: {e}"))?.saturating_add(1);
    let mut text = String::new();
    file.take(max_read).read_to_string(&mut text).map_err(|e| format!("read {}: {e}", path.display()))?;
    if text.len() > limit {
        return Err(format!("{} exceeds {limit} bytes", path.display()));
    }
    Ok(text)
}

fn load_workspace(root: &Path, alloc: blaze_own::Alloc<'_>) -> Result<WorkspaceSnapshot, String> {
    if !fs::symlink_metadata(root).map_err(|e| format!("stat {}: {e}", root.display()))?.is_dir() {
        return Err(format!("workspace directory not found: {}", root.display()));
    }
    let mut files = BTreeMap::new();
    let mut stack = LinearGuard::new(CapVec::new(), |v: CapVec<PathBuf>| v.drop_with(alloc));
    with alloc = alloc { stack.try_push(root.to_path_buf()) }
        .map_err(|e| format!("queue {}: {}", root.display(), e.why))?;
    let mut batch = LinearGuard::new(CapVec::new(), |v: CapVec<(std::ffi::OsString, fs::DirEntry)>| v.drop_with(alloc));
    let mut visited = 0usize;
    const MAX_DIRS: usize = 50_000;
    let mut entries_left = 1_000_000usize;
    let mut bytes_left = 512usize << 20;

    while let Some(dir) = stack.pop() {
        visited = visited.saturating_add(1);
        let entries = fs::read_dir(&dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
        let relative = dir.strip_prefix(root).map_err(|e| format!("relative path {dir:?}: {e}"))?;
        if relative.components().count() >= 256 {
            return Err(format!("workspace directory too deeply nested: {dir:?}"));
        }
        let under_src = relative.iter().any(|part| part == "src");
        // Bound the batch before sorting. Directory enumeration order must not
        // choose the first invalid path or the file that exhausts the byte budget.
        for entry in entries {
            entries_left = entries_left.checked_sub(1).ok_or("workspace exceeds one million entries")?;
            let entry = entry.map_err(|e| format!("dir entry: {e}"))?;
            with alloc = alloc { batch.try_push((entry.file_name(), entry)) }
                .map_err(|e| format!("list {}: {}", dir.display(), e.why))?;
        }
        // Pop in ascending name order and reuse the storage for the next directory.
        batch.as_mut_slice().sort_unstable_by(|a, b| b.0.cmp(&a.0));
        while let Some((name, entry)) = batch.pop() {
            let path = entry.path();
            let name_str = name.to_str().ok_or_else(|| format!("non-UTF-8 path: {path:?}"))?;
            if name_str.contains('\\') {
                return Err(format!("ambiguous path separator: {path:?}"));
            }
            if !under_src && matches!(
                name_str,
                ".git" | "target" | "vendor" | "node_modules" | ".cache" | ".venv" | ".cargo"
            ) {
                continue;
            }
            let ftype = entry.file_type().map_err(|e| format!("file_type {}: {e}", path.display()))?;
            if ftype.is_symlink() {
                return Err(format!("cannot snapshot symlink {}", path.display()));
            }
            if ftype.is_dir() {
                if visited.saturating_add(stack.len()) >= MAX_DIRS {
                    return Err(format!("exceeded {MAX_DIRS} directories walking {}", root.display()));
                }
                with alloc = alloc { stack.try_push(path) }
                    .map_err(|e| format!("queue {}: {}", e.value.display(), e.why))?;
            } else if ftype.is_file() && (name_str == "Cargo.toml" || name_str.ends_with(".rs")) {
                let limit = if name_str == "Cargo.toml" { blaze_toml::Limits::CARGO.most_bytes } else { MAX_SOURCE_BYTES };
                let text = read_text(&path, limit.min(bytes_left))?;
                bytes_left = bytes_left.checked_sub(text.len()).ok_or("workspace exceeds 512 MiB")?;
                let rel = path.strip_prefix(root).map_err(|e| format!("relative path {path:?}: {e}"))?;
                let key = rel.to_str().ok_or_else(|| format!("non-UTF-8 path: {path:?}"))?.replace('\\', "/");
                if files.insert(key, text).is_some() {
                    return Err(format!("duplicate workspace path {rel:?}"));
                }
            }
        }
    }

    Ok(WorkspaceSnapshot { files })
}

fn write_new(path: &Path, text: &str, permissions: Option<fs::Permissions>) -> Result<(), String> {
    let mut options = fs::OpenOptions::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.create_new(true).write(true).open(path)
        .map_err(|e| format!("create {}: {e}", path.display()))?;
    let result = file.write_all(text.as_bytes())
        .and_then(|()| match permissions {
            Some(mode) => file.set_permissions(mode),
            None => Ok(()),
        })
        .and_then(|()| file.sync_all());
    if let Err(error) = result {
        drop(file);
        let message = format!("write {}: {error}", path.display());
        fs::remove_file(path).map_err(|e| format!("{message}; cleanup failed: {e}"))?;
        return Err(message);
    }
    Ok(())
}

fn write_output_dir(
    out_dir: &Path,
    files: &BTreeMap<String, String>,
    only_crates: Option<&BTreeSet<String>>,
    analysis: &blaze_bstd_convert::WorkspaceAnalysis,
) -> Result<(), String> {
    // A nested virtual workspace ends the parent package's ownership too.
    let mut owners = BTreeMap::new();
    for path in files.keys().map(Path::new) {
        if path.file_name().is_some_and(|name| name == "Cargo.toml") {
            if let Some(dir) = path.parent() {
                owners.insert(dir, None);
            }
        }
    }
    for krate in &analysis.crates {
        owners.insert(Path::new(&krate.dir), Some(&krate.name));
    }
    // Never traverse an existing output subtree, including symlinked directories.
    // create_dir_all may recurse once per missing ancestor.
    if out_dir.components().count() > 256 {
        return Err(format!("output directory too deeply nested: {}", out_dir.display()));
    }
    fs::create_dir_all(out_dir).map_err(|e| format!("create {}: {e}", out_dir.display()))?;
    let meta = fs::symlink_metadata(out_dir).map_err(|e| format!("stat {}: {e}", out_dir.display()))?;
    let mut entries = fs::read_dir(out_dir).map_err(|e| format!("read {}: {e}", out_dir.display()))?;
    if !meta.is_dir() || entries.next().transpose().map_err(|e| format!("read {}: {e}", out_dir.display()))?.is_some() {
        return Err(format!("output must be an empty directory: {}", out_dir.display()));
    }

    for (rel, content) in files {
        let path = Path::new(rel);
        if path.components().count() > 256 || path.components().any(|c| !matches!(c, std::path::Component::Normal(_))) {
            return Err(format!("invalid workspace output path {rel:?}"));
        }
        if let Some(selected) = only_crates {
            let owner = path.ancestors().skip(1).find_map(|p| owners.get(p).copied()).flatten();
            if !owner.is_some_and(|name| selected.contains(name)) {
                continue;
            }
        }
        let dest = out_dir.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("create_dir_all {}: {e}", parent.display()))?;
        }
        write_new(&dest, content, None)?;
    }
    Ok(())
}

fn convert_crate_dir_no_std_core(crate_dir: &Path, write: bool, alloc: blaze_own::Alloc<'_>) -> Result<(), String> {
    let src_dir = crate_dir.join("src");
    if !src_dir.is_dir() {
        return Err(format!("no src/ directory in {}", crate_dir.display()));
    }
    let snap = load_workspace(crate_dir, alloc)?;
    if let Some(nested) = snap.files.keys().find(|p| p.starts_with("src/") && p.ends_with("/Cargo.toml")) {
        return Err(format!("nested crate at {nested} under {}", crate_dir.display()));
    }
    let toml = snap.files.get("Cargo.toml").ok_or_else(|| format!("missing {}/Cargo.toml", crate_dir.display()))?;
    let is_proc_macro = blaze_toml::Document::with_parsed(toml, blaze_toml::Limits::CARGO, alloc, |doc| {
        if !doc.root().get("package").and_then(|p| p.get("name")).and_then(|n| n.as_str()).is_some_and(|s| !s.trim().is_empty()) {
            return Err("missing package name");
        }
        let lib = doc.root().get("lib");
        if lib.as_ref().is_some_and(|lib| !lib.is_table()) {
            return Err("invalid lib table");
        }
        if let Some(path) = lib.as_ref().and_then(|lib| lib.get("path")) {
            if path.as_str() != Some("src/lib.rs") {
                return Err("unsupported lib.path");
            }
        }
        match lib.and_then(|lib| lib.get("proc-macro").or_else(|| lib.get("proc_macro"))) {
            Some(value) => value.as_bool().ok_or("invalid lib.proc-macro"),
            None => Ok(false),
        }
    }).map_err(|e| format!("parse {}/Cargo.toml: {e:?}", crate_dir.display()))?
        .map_err(|e| format!("{e} in {}/Cargo.toml", crate_dir.display()))?;
    let mut total_edits = 0usize;
    let mut any_remaining_std = is_proc_macro;
    let mut any_needs_alloc = false;
    let mut rewritten_files: BTreeMap<String, String> = BTreeMap::new();

    for (rel, content) in &snap.files {
        if !rel.starts_with("src/") || !rel.ends_with(".rs") || rel.starts_with("src/bin/") || rel == "src/main.rs" {
            continue;
        }
        let (new_src, edits, rem_std, needs_alloc) = rewrite_rust_no_std_core(content);
        let root = require_modern_source(rel, &new_src)?;
        if root.syntax().descendants_with_tokens().any(|item| item.kind() == syntax::SyntaxKind::UNSAFE_KW) {
            return Err(format!("{rel}: unsafe code conflicts with #![forbid(unsafe_code)]"));
        }
        total_edits = total_edits.checked_add(edits).ok_or("too many source edits")?;
        if rem_std {
            any_remaining_std = true;
        }
        if needs_alloc {
            any_needs_alloc = true;
        }
        if new_src != *content {
            rewritten_files.insert(rel.clone(), new_src);
        }
    }

    let mut graduated = false;
    if !any_remaining_std {
        let lib_rel = "src/lib.rs".to_owned();
        if let Some(lib_src) = rewritten_files
            .get(&lib_rel)
            .cloned()
            .or_else(|| snap.files.get(&lib_rel).cloned())
        {
            let with_hdr = insert_no_std_header(&lib_src, any_needs_alloc);
            if with_hdr != lib_src {
                rewritten_files.insert(lib_rel, with_hdr);
                graduated = true;
            }
            // Stage the edition with the library and publish it last. This mode
            // only targets core + alloc and must not add a bstd dependency.
            let updated = rewrite_manifest(toml, &[], &[], false, None, &[], &[], None, alloc);
            require_modern_edition("Cargo.toml", &updated, alloc)?;
            if &updated != toml {
                rewritten_files.insert("Cargo.toml".to_owned(), updated);
            }
        }
    }

    if write {
        let library = rewritten_files.get("src/lib.rs").or_else(|| snap.files.get("src/lib.rs"))
            .ok_or_else(|| format!("{}: missing src/lib.rs", crate_dir.display()))?;
        if any_remaining_std || !has_no_std_header(&require_valid_source("src/lib.rs", library)?) {
            return Err(format!("{}: incomplete no_std library conversion, no files written", crate_dir.display()));
        }
        let mut planned = LinearGuard::new(CapVec::new(), |v: CapVec<_>| v.drop_with(alloc));
        for (rel, content) in &rewritten_files {
            let dest = crate_dir.join(rel);
            let meta = fs::symlink_metadata(&dest).map_err(|e| format!("stat {}: {e}", dest.display()))?;
            if !meta.is_file() || meta.permissions().readonly() {
                return Err(format!("source changed or unwritable: {}", dest.display()));
            }
            let tmp = crate_dir.join(format!("{rel}.{}.tmp", std::process::id()));
            with alloc = alloc { planned.try_push((tmp, dest, content, meta, rel)) }
                .map_err(|e| format!("plan replacement for {rel}: {}", e.why))?;
        }
        // Stage every file before publishing any. A failed write must never
        // truncate the original or modify another hard link to that inode.
        // Reverse publication leaves exactly the staged prefix to clean up.
        let mut staged = 0usize;
        let publish = (|| -> Result<(), String> {
            for (tmp, _, content, meta, _) in planned.as_slice() {
                write_new(tmp, content, Some(meta.permissions()))?;
                staged += 1;
            }
            // Check every target after staging so a stale plan fails before
            // the first rename. Publication is atomic per file only.
            for (_, dest, _, meta, rel) in planned.as_slice() {
                let current = read_text(dest, MAX_SOURCE_BYTES)?;
                let now = fs::symlink_metadata(dest).map_err(|e| format!("stat {}: {e}", dest.display()))?;
                if !now.is_file() || now.permissions() != meta.permissions() || snap.files.get(*rel) != Some(&current) {
                    return Err(format!("source changed: {}", dest.display()));
                }
            }
            for (tmp, dest, _, _, _) in planned.iter().rev() {
                fs::rename(tmp, dest).map_err(|e| format!("replace {} from {}: {e}", dest.display(), tmp.display()))?;
                staged = staged.checked_sub(1).ok_or("publication lost its staged path")?;
            }
            Ok(())
        })();
        if let Err(mut message) = publish {
            for (tmp, _, _, _, _) in planned.iter().take(staged) {
                if let Err(error) = fs::remove_file(tmp) {
                    message.push_str(&format!("; cleanup {}: {error}", tmp.display()));
                }
            }
            return Err(message);
        }
    }

    output_line(format_args!(
        "{}: {} AST edits | {} files changed | remaining_std={} | needs_alloc={} | graduated_no_std={} ({})",
        crate_dir.display(),
        total_edits,
        rewritten_files.len(),
        any_remaining_std,
        any_needs_alloc,
        graduated,
        if write { "WROTE" } else { "dry-run" }
    ))?;
    Ok(())
}

fn require_modern_edition(path: &str, text: &str, alloc: blaze_own::Alloc<'_>) -> Result<(), String> {
    let modern = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, alloc, |doc| {
        doc.root().get("package").and_then(|p| p.get("edition")).and_then(|e| e.as_str()) == Some("blaze-2026.11")
    }).map_err(|e| format!("parse {path}: {e:?}"))?;
    if !modern {
        return Err(format!("{path}: failed to set edition to blaze-2026.11, no files written"));
    }
    Ok(())
}

fn require_modern_source(path: &str, text: &str) -> Result<syntax::SourceFile, String> {
    let root = require_valid_source(path, text)?;
    if let Some(issue) = modern_source_issue(&root) {
        return Err(format!("{path}: {issue}, no files written"));
    }
    Ok(root)
}

fn require_valid_source(path: &str, content: &str) -> Result<syntax::SourceFile, String> {
    if content.len() > MAX_SOURCE_BYTES {
        return Err(format!("{path} exceeds {MAX_SOURCE_BYTES} bytes"));
    }
    let parsed = syntax::SourceFile::parse(content, syntax::Edition::CURRENT);
    if let Some(error) = parsed.errors_with_bodies().first() {
        return Err(format!("parse {path}: {error}"));
    }
    syntax::SourceFile::cast(parsed.syntax_node()).ok_or_else(|| format!("invalid syntax root in {path}"))
}

fn has_no_std_header(file: &syntax::SourceFile) -> bool {
    file.syntax().children().filter_map(ast::Attr::cast).any(|attr| {
        let text = attr.syntax().text().to_string();
        let compact: String = text.split_whitespace().collect();
        matches!(compact.as_str(), "#![no_std]" | "#![cfg_attr(not(test),no_std)]")
    })
}

fn verify_converted_workspace(snap: &WorkspaceSnapshot, alloc: blaze_own::Alloc<'_>) -> Result<(), String> {
    let mut rs_total = 0usize;
    let mut rs_parse_errors = 0usize;
    let mut toml_total = 0usize;
    let mut toml_errors = 0usize;
    let mut sm_files = 0usize;
    let mut sm_parse_errors = 0usize;
    let mut sm_duplicate_names = 0usize;
    let mut sm_bounded_unreachables = 0usize;
    let mut no_std_crates = 0usize;

    let release = |v: CapVec<String>| v.drop_with(alloc);
    let mut sm_error_samples = LinearGuard::new(CapVec::new(), release);
    let mut rs_error_samples = LinearGuard::new(CapVec::new(), release);
    for (rel, content) in &snap.files {
        if rel.ends_with("Cargo.toml") {
            toml_total += 1;
            if blaze_toml::Document::with_parsed(content, blaze_toml::Limits::CARGO, alloc, |_| ()).is_err() {
                toml_errors += 1;
            }
        } else if rel.ends_with(".rs") {
            rs_total += 1;
            let parsed = syntax::SourceFile::parse(content, syntax::Edition::CURRENT);
            let tree = syntax::SourceFile::cast(parsed.syntax_node())
                .ok_or_else(|| format!("invalid syntax root in {rel}"))?;
            let errors = parsed.errors_with_bodies();
            if let Some(first) = errors.first() {
                rs_parse_errors += 1;
                if rs_error_samples.len() < 10 && !rel.ends_with("/sans_io_machines.rs") {
                    let off: usize = first.range().start().into();
                    let line = blaze_bstd_convert::analyze::line_of_offset(content, off);
                    let snippet = content.lines().nth(line.saturating_sub(1)).unwrap_or("").trim();
                    with alloc = alloc { rs_error_samples.try_push(format!("{rel}:{line}: {first} | `{snippet}`")) }
                        .map_err(|e| format!("record diagnostic for {rel}: {}", e.why))?;
                }
            }
            if (rel == "src/lib.rs" || rel.ends_with("/src/lib.rs")) && has_no_std_header(&tree) {
                no_std_crates += 1;
            }
            if rel.ends_with("/sans_io_machines.rs") {
                sm_files += 1;
                if let Some(first) = errors.first() {
                    sm_parse_errors += 1;
                    if sm_error_samples.len() < 10 {
                        let off: usize = first.range().start().into();
                        let line = blaze_bstd_convert::analyze::line_of_offset(content, off);
                        let snippet = content.lines().nth(line.saturating_sub(1)).unwrap_or("").trim();
                        with alloc = alloc { sm_error_samples.try_push(format!("{rel}:{line}: {first} | `{snippet}`")) }
                            .map_err(|e| format!("record machine diagnostic for {rel}: {}", e.why))?;
                    }
                }
                if tree.syntax().descendants().filter_map(ast::MacroCall::cast)
                    .any(|call| call.syntax().text().to_string().starts_with("unreachable!(\"bounded CFG")) {
                    sm_bounded_unreachables += 1;
                }
                let mut seen = BTreeSet::new();
                for item in tree.syntax().children().filter_map(ast::Struct::cast) {
                    if let Some(ident) = item.name() {
                        let name = ident.text().to_string();
                        if name.ends_with("Machine") && !seen.insert(name) {
                            sm_duplicate_names = sm_duplicate_names.checked_add(1).ok_or("too many duplicate machine names")?;
                        }
                    }
                }
            }
        }
    }

    output_line(format_args!("# blaze-bstd-convert Verification Report\n"))?;
    output_line(format_args!("- **Cargo.toml files parsed cleanly**: {} / {toml_total} ({toml_errors} errors)", toml_total.saturating_sub(toml_errors)))?;
    output_line(format_args!("- **Rust `.rs` files parsed cleanly**: {} / {rs_total} ({rs_parse_errors} files with syntax errors)", rs_total.saturating_sub(rs_parse_errors)))?;
    output_line(format_args!("- **Generated `sans_io_machines.rs` files**: {sm_files} ({sm_parse_errors} parse errors, {sm_duplicate_names} duplicate machine names, {sm_bounded_unreachables} depth-limit hits)"))?;
    output_line(format_args!("- **Crates graduated to `no_std`**: {no_std_crates}"))?;
    if !sm_error_samples.is_empty() {
        output_line(format_args!("\nSample `sans_io_machines.rs` parse errors:"))?;
        for s in sm_error_samples.as_slice() {
            output_line(format_args!("  - {s}"))?;
        }
    }
    if !rs_error_samples.is_empty() {
        output_line(format_args!("\nSample rewritten `.rs` parse errors:"))?;
        for s in rs_error_samples.as_slice() {
            output_line(format_args!("  - {s}"))?;
        }
    }
    if toml_total == 0 || rs_total == 0 || toml_errors > 0 || rs_parse_errors > 0
        || sm_duplicate_names > 0 || sm_bounded_unreachables > 0 {
        return Err("verification failed or workspace is incomplete".to_owned());
    }
    Ok(())
}
