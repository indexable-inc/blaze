//! Thin CLI driver for `blaze-bstd-convert`.
//!
//! All analysis, decision planning, state-machine compilation, and AST/manifest rewriting happen
//! in the pure sans-IO library crate; this binary only reads files, prompts stdin/stdout in `ask`
//! mode, and writes converted files to the requested output directory.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use syntax::{AstNode, ast::{self, HasName}};

use blaze_bstd_convert::{
    Decisions, SmAllocMode, WorkspaceSnapshot, analyze_workspace, build_questions,
    compile_file_functions_opts, convert_workspace,
    report::{
        render_analysis_json, render_analysis_markdown, render_conversion_markdown,
        render_questions_markdown,
    },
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

#[expect(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "thin CLI driver prints reports and diagnostics to stdout/stderr"
)]
fn main() -> ExitCode {
    let mut args = Vec::new();
    for arg in std::env::args_os().skip(1) {
        let Ok(arg) = arg.into_string() else {
            eprintln!("error: arguments must be UTF-8");
            return ExitCode::FAILURE;
        };
        args.push(arg);
    }
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print!("{USAGE}");
        return ExitCode::SUCCESS;
    }

    // The program's entry takes the process heap once (D102) and hands its handle down: the
    // scratch every manifest and JSON document is parsed and written in.
    let heap = blaze_own::Heap::process();
    match run(&args, heap.alloc()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}

#[expect(
    clippy::print_stdout,
    reason = "thin CLI driver writes command output to stdout"
)]
fn run(args: &[String], alloc: blaze_own::Alloc<'_>) -> Result<(), String> {
    match args[0].as_str() {
        "analyze" => {
            let root = args.get(1).ok_or_else(|| "analyze requires <workspace-dir>".to_owned())?;
            let json = args.iter().any(|a| a == "--json");
            let snap = load_analysis_inputs(Path::new(root), alloc)?;
            let analysis = analyze_workspace(&snap, alloc);
            if json {
                println!("{}", render_analysis_json(&analysis, alloc).map_err(|e| e.to_string())?);
            } else {
                print!("{}", render_analysis_markdown(&analysis));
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
                write_new(Path::new(path), &json)?;
                println!("Wrote recommended decisions template ({} questions) to {path}", questions.len());
            } else {
                print!("{}", render_questions_markdown(&questions));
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
            write_new(Path::new(out_path), &json)?;
            println!("\nSaved {} answers to {out_path}.", decisions.answers.len());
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
            let src = fs::read_to_string(file).map_err(|e| format!("read {file}: {e}"))?;
            let machines =
                compile_file_functions_opts(&src, only_fn, None, mode).map_err(|refusal| format!("lift {file}: {refusal}"))?;
            if machines.is_empty() {
                return Err(format!("no effectful / IO functions found in {file}"));
            }
            for sm in &machines {
                println!("// ==========================================================================");
                println!(
                    "// Function `{}` -> `{}` ({} states, max {} live vars saved / {} total locals)",
                    sm.fn_name,
                    sm.machine_name,
                    sm.state_count,
                    sm.liveness.max_live_at_suspend,
                    sm.liveness.total_locals
                );
                println!("// ==========================================================================\n");
                println!("{}", sm.sans_io_code);
                println!("{}", sm.bstd_driver_code);
                println!("{}", sm.sim_test_code);
            }
            Ok(())
        }
        "verify" => {
            let root = args.get(1).ok_or_else(|| "verify requires <converted-dir>".to_owned())?;
            let snap = load_workspace(Path::new(root))?;
            verify_converted_workspace(&snap, alloc)
        }
        "no-std-core" => {
            if let Some(bad) = args.iter().find(|a| a.starts_with("--") && *a != "--write") {
                return Err(format!("unknown no-std-core option {bad}"));
            }
            let write = args.iter().any(|a| a == "--write");
            let dirs: Vec<&str> = args[1..]
                .iter()
                .filter(|a| !a.starts_with("--"))
                .map(String::as_str)
                .collect();
            if dirs.is_empty() {
                return Err("no-std-core requires at least one <crate-dir>".to_owned());
            }
            for dir in dirs {
                convert_crate_dir_no_std_core(Path::new(dir), write, alloc)?;
            }
            Ok(())
        }
        "convert" => {
            validate_convert_args(args)?;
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
                let text = fs::read_to_string(dpath).map_err(|e| format!("read {dpath}: {e}"))?;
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
                Some(only_crates.into_iter().collect::<BTreeSet<_>>())
            };

            let result = convert_workspace(&snap, &analysis, &decisions, filter.as_ref(), alloc);
            write_output_dir(Path::new(out_dir), &result.files, filter.as_ref(), &analysis)?;
            print!("{}", render_conversion_markdown(&result));
            println!("\nConverted Rust sources and Cargo.toml files written to `{out_dir}`. Assets and other files are excluded.");
            Ok(())
        }
        other => Err(format!("unknown subcommand `{other}`\n\n{USAGE}")),
    }
}

fn validate_convert_args(args: &[String]) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    let mut iter = args.iter().skip(2);
    while let Some(arg) = iter.next() {
        if arg != "--crate" && !seen.insert(arg.as_str()) {
            return Err(format!("duplicate option {arg}"));
        }
        match arg.as_str() {
            "--defaults" => {}
            "--out" | "--decisions" | "--bstd-path" | "--crate" => {
                if !iter.next().is_some_and(|v| !v.is_empty() && !v.starts_with("--")) {
                    return Err(format!("{arg} requires a value"));
                }
            }
            other => return Err(format!("unknown convert option {other}")),
        }
    }
    if seen.contains("--decisions") && seen.contains("--defaults") {
        return Err("choose either --decisions or --defaults".to_owned());
    }
    Ok(())
}

fn flag_value<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].as_str())
}

fn repeated_flag_values(args: &[String], flag: &str) -> Vec<String> {
    args.windows(2)
        .filter(|w| w[0] == flag)
        .map(|w| w[1].clone())
        .collect()
}

#[expect(
    clippy::print_stdout,
    reason = "interactive Q&A prompts the user on stdout"
)]
fn run_interactive_qa(questions: &[blaze_bstd_convert::Question]) -> Result<Decisions, String> {
    let stdin = io::stdin();
    let mut lines = stdin.lock().lines();
    let mut answers = BTreeMap::new();

    println!("Interactive `blaze-bstd-convert` Q&A ({} decisions). Press Enter for recommended.\n", questions.len());
    for (idx, q) in questions.iter().enumerate() {
        println!("[{}/{}] {} ({})", idx + 1, questions.len(), q.id, q.category.as_str());
        println!("  {}", q.prompt);
        for (oi, opt) in q.options.iter().enumerate() {
            let rec = if opt.recommended { " [default]" } else { "" };
            println!("    {}) {}{} — {}", oi + 1, opt.label, rec, opt.impact);
        }
        print!("  Choice [1-{} / Enter for default]: ", q.options.len());
        io::stdout().flush().map_err(|e| format!("prompt {}: {e}", q.id))?;
        let input = lines.next().ok_or_else(|| format!("EOF answering {}", q.id))?
            .map_err(|e| format!("read answer for {}: {e}", q.id))?;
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
        println!("  -> selected `{chosen}`\n");
        answers.insert(q.id.clone(), chosen);
    }

    Ok(Decisions { answers, bstd_path: None })
}

// The analysis API cannot carry manifest diagnostics. Keep opaque nested
// manifests from silently turning into missing crates in CLI conversions.
fn load_analysis_inputs(root: &Path, alloc: blaze_own::Alloc<'_>) -> Result<WorkspaceSnapshot, String> {
    let snapshot = load_workspace(root)?;
    for (path, text) in &snapshot.files {
        if path == "Cargo.toml" || path.ends_with("/Cargo.toml") {
            let valid = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, alloc, |doc| {
                match doc.root().get("package") {
                    Some(package) => package.get("name").and_then(|name| name.as_str()).is_some(),
                    None => doc.root().get("workspace").is_some(),
                }
            }).map_err(|error| format!("parse {path}: {error:?}"))?;
            if !valid {
                return Err(format!("{path} needs a package name or a workspace table"));
            }
        }
    }
    Ok(snapshot)
}

fn load_workspace(root: &Path) -> Result<WorkspaceSnapshot, String> {
    if !root.is_dir() {
        return Err(format!("workspace directory not found: {}", root.display()));
    }
    let mut files = BTreeMap::new();
    let mut stack: Vec<PathBuf> = vec![root.to_path_buf()];
    let mut visited = 0usize;
    const MAX_DIRS: usize = 50_000;

    while let Some(dir) = stack.pop() {
        visited += 1;
        if visited > MAX_DIRS {
            return Err(format!("exceeded {MAX_DIRS} directories walking {}", root.display()));
        }
        let entries = fs::read_dir(&dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
        let under_src = dir.strip_prefix(root).map_err(|e| format!("relative path {dir:?}: {e}"))?
            .iter().any(|part| part == "src");
        for entry in entries {
            let entry = entry.map_err(|e| format!("dir entry: {e}"))?;
            let path = entry.path();
            let name = entry.file_name();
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
                stack.push(path);
            } else if ftype.is_file() && (name_str == "Cargo.toml" || name_str.ends_with(".rs")) {
                let text = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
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

fn write_new(path: &Path, text: &str) -> Result<(), String> {
    let mut options = fs::OpenOptions::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.create_new(true).write(true).open(path)
        .map_err(|e| format!("create {}: {e}", path.display()))?;
    file.write_all(text.as_bytes()).and_then(|()| file.sync_all())
        .map_err(|e| format!("write {}: {e}", path.display()))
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
    if let Some(selected) = only_crates {
        let names: BTreeSet<_> = analysis.crates.iter().map(|c| c.name.as_str()).collect();
        for name in selected {
            if !names.contains(name.as_str()) {
                return Err(format!("unknown crate {name}"));
            }
        }
    }
    // Never traverse an existing output subtree, including symlinked directories.
    fs::create_dir_all(out_dir).map_err(|e| format!("create {}: {e}", out_dir.display()))?;
    let meta = fs::symlink_metadata(out_dir).map_err(|e| format!("stat {}: {e}", out_dir.display()))?;
    let mut entries = fs::read_dir(out_dir).map_err(|e| format!("read {}: {e}", out_dir.display()))?;
    if !meta.is_dir() || entries.next().is_some() {
        return Err(format!("output must be an empty directory: {}", out_dir.display()));
    }

    for (rel, content) in files {
        let path = Path::new(rel);
        if path.components().any(|c| !matches!(c, std::path::Component::Normal(_))) {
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
        write_new(&dest, content)?;
    }
    Ok(())
}

#[expect(
    clippy::print_stdout,
    reason = "no-std-core subcommand prints per-crate conversion summary"
)]
fn convert_crate_dir_no_std_core(crate_dir: &Path, write: bool, alloc: blaze_own::Alloc<'_>) -> Result<(), String> {
    let src_dir = crate_dir.join("src");
    if !src_dir.is_dir() {
        return Err(format!("no src/ directory in {}", crate_dir.display()));
    }
    let snap = load_workspace(crate_dir)?;
    if let Some(nested) = snap.files.keys().find(|p| p.starts_with("src/") && p.ends_with("/Cargo.toml")) {
        return Err(format!("nested crate at {nested} under {}", crate_dir.display()));
    }
    let toml = snap.files.get("Cargo.toml").ok_or_else(|| format!("missing {}/Cargo.toml", crate_dir.display()))?;
    let is_proc_macro = blaze_toml::Document::with_parsed(toml, blaze_toml::Limits::CARGO, alloc, |doc| {
        if doc.root().get("package").is_none() {
            return Err("missing package");
        }
        let lib = doc.root().get("lib");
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
        require_valid_source(rel, content)?;
        let (new_src, edits, rem_std, needs_alloc) = blaze_bstd_convert::rewrite::rewrite_rust_no_std_core(content);
        total_edits += edits;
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
            let with_hdr = blaze_bstd_convert::rewrite::insert_no_std_header(&lib_src, any_needs_alloc);
            if with_hdr != lib_src {
                rewritten_files.insert(lib_rel, with_hdr);
                graduated = true;
            }
        }
    }

    if write {
        let library = rewritten_files.get("src/lib.rs").or_else(|| snap.files.get("src/lib.rs"))
            .ok_or_else(|| format!("{}: missing src/lib.rs", crate_dir.display()))?;
        if any_remaining_std || !has_no_std_header(&syntax::SourceFile::parse(library, syntax::Edition::CURRENT).tree()) {
            return Err(format!("{}: incomplete no_std library conversion, no files written", crate_dir.display()));
        }
        let mut planned = Vec::new();
        for (rel, content) in &rewritten_files {
            require_valid_source(rel, content)?;
            let dest = crate_dir.join(rel);
            let meta = fs::symlink_metadata(&dest).map_err(|e| format!("stat {}: {e}", dest.display()))?;
            let current = fs::read_to_string(&dest).map_err(|e| format!("read {}: {e}", dest.display()))?;
            if !meta.is_file() || meta.permissions().readonly() || snap.files.get(rel) != Some(&current) {
                return Err(format!("source changed or unwritable: {}", dest.display()));
            }
            let tmp = dest.with_extension(format!("rs.{}.tmp", std::process::id()));
            planned.push((tmp, dest, content, meta));
        }
        // Stage every file before publishing any. A failed write must never
        // truncate the original or modify another hard link to that inode.
        for (tmp, _, content, meta) in &planned {
            write_new(tmp, content)?;
            fs::set_permissions(tmp, meta.permissions()).map_err(|e| format!("chmod {}: {e}", tmp.display()))?;
        }
        for (tmp, dest, _, _) in planned {
            fs::rename(&tmp, &dest).map_err(|e| format!("replace {} from {}: {e}", dest.display(), tmp.display()))?;
        }
    }

    println!(
        "{}: {} AST edits across {} files | remaining_std={} | needs_alloc={} | graduated_no_std={} ({})",
        crate_dir.display(),
        total_edits,
        rewritten_files.len(),
        any_remaining_std,
        any_needs_alloc,
        graduated,
        if write { "WROTE" } else { "dry-run" }
    );
    Ok(())
}

fn require_valid_source(path: &str, content: &str) -> Result<(), String> {
    let parsed = syntax::SourceFile::parse(content, syntax::Edition::CURRENT);
    if let Some(error) = parsed.errors_with_bodies().first() {
        return Err(format!("parse {path}: {error}"));
    }
    Ok(())
}

fn has_no_std_header(file: &syntax::SourceFile) -> bool {
    file.syntax().children().filter_map(ast::Attr::cast).any(|attr| {
        let text = attr.syntax().text().to_string();
        let compact: String = text.split_whitespace().collect();
        matches!(compact.as_str(), "#![no_std]" | "#![cfg_attr(not(test),no_std)]")
    })
}

#[expect(
    clippy::print_stdout,
    reason = "verify subcommand prints structured verification summary to stdout"
)]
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

    let mut sm_error_samples: Vec<String> = Vec::new();
    let mut rs_error_samples: Vec<String> = Vec::new();
    for (rel, content) in &snap.files {
        if rel.ends_with("Cargo.toml") {
            toml_total += 1;
            if blaze_toml::Document::with_parsed(content, blaze_toml::Limits::CARGO, alloc, |_| ()).is_err() {
                toml_errors += 1;
            }
        } else if rel.ends_with(".rs") {
            rs_total += 1;
            let parsed = syntax::SourceFile::parse(content, syntax::Edition::CURRENT);
            let errors = parsed.errors_with_bodies();
            let errs = errors.len();
            if errs > 0 {
                rs_parse_errors += 1;
                if rs_error_samples.len() < 10 && !rel.ends_with("/sans_io_machines.rs") {
                    let first = &errors[0];
                    let off: usize = first.range().start().into();
                    let line = blaze_bstd_convert::analyze::line_of_offset(content, off);
                    let snippet = content.lines().nth(line.saturating_sub(1)).unwrap_or("").trim();
                    rs_error_samples.push(format!("{rel}:{line}: {first} | `{snippet}`"));
                }
            }
            if (rel == "src/lib.rs" || rel.ends_with("/src/lib.rs")) && has_no_std_header(&parsed.tree()) {
                no_std_crates += 1;
            }
            if rel.ends_with("/sans_io_machines.rs") {
                sm_files += 1;
                if errs > 0 {
                    sm_parse_errors += 1;
                    if sm_error_samples.len() < 10 {
                        let first = &errors[0];
                        let off: usize = first.range().start().into();
                        let line = blaze_bstd_convert::analyze::line_of_offset(content, off);
                        let snippet = content.lines().nth(line.saturating_sub(1)).unwrap_or("").trim();
                        sm_error_samples.push(format!("{rel}:{line}: {first} | `{snippet}`"));
                    }
                }
                if parsed.tree().syntax().descendants().filter_map(ast::MacroCall::cast)
                    .any(|call| call.syntax().text().to_string().starts_with("unreachable!(\"bounded CFG")) {
                    sm_bounded_unreachables += 1;
                }
                let mut seen = BTreeSet::new();
                for item in parsed.tree().syntax().children().filter_map(ast::Struct::cast) {
                    if let Some(ident) = item.name() {
                        let name = ident.text().to_string();
                        if name.ends_with("Machine") && !seen.insert(name) {
                            sm_duplicate_names += 1;
                        }
                    }
                }
            }
        }
    }

    println!("# blaze-bstd-convert Verification Report\n");
    println!("- **Cargo.toml files parsed cleanly**: {} / {toml_total} ({toml_errors} errors)", toml_total - toml_errors);
    println!("- **Rust `.rs` files parsed cleanly**: {} / {rs_total} ({rs_parse_errors} files with syntax errors)", rs_total - rs_parse_errors);
    println!("- **Generated `sans_io_machines.rs` files**: {sm_files} ({sm_parse_errors} parse errors, {sm_duplicate_names} duplicate machine names, {sm_bounded_unreachables} depth-limit hits)");
    println!("- **Crates graduated to `no_std`**: {no_std_crates}");
    if !sm_error_samples.is_empty() {
        println!("\nSample `sans_io_machines.rs` parse errors:");
        for s in &sm_error_samples {
            println!("  - {s}");
        }
    }
    if !rs_error_samples.is_empty() {
        println!("\nSample rewritten `.rs` parse errors:");
        for s in &rs_error_samples {
            println!("  - {s}");
        }
    }
    if toml_total == 0 || rs_total == 0 || toml_errors > 0 || rs_parse_errors > 0
        || sm_duplicate_names > 0 || sm_bounded_unreachables > 0 {
        return Err("verification failed or workspace is incomplete".to_owned());
    }
    Ok(())
}
