//! `blaze inspect <file.rs[:start-end|::item]> [--lines <start-end>] [--json] [--no-docs]
//! [--no-outline] [--no-types] [--all-exprs] [--no-coercions] [--no-defaults] [--no-try]
//! [--no-bindings] [--edition <ed>]`:
//!
//! LLM-first file and slice viewer combining `blaze-zir` outlines, `front2` semantic inlay
//! hints, and workspace-aware LSP-style inline hover documentation.
//!
//! Filesystem reads use `bstd::fs::Fs` and `bstd::fs::Dir`. Output lives in the request frame or heap.

use blaze_hash::cap::Set;
use blaze_ladder::front2::inspect::BLAZE_EDITION;
use blaze_ladder::front2::inspect_view::{
    ContextFile, InspectTarget, LineRange, ViewOpts, collect_import_hints, inspect_file_view,
    render_llm_json, render_llm_view,
};
use blaze_own::cap::String;
use blaze_own::{Alloc, Box as OwnBox};
use blaze_tool_rt::cli_util::format_usage_text;
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};
use blaze_tool_rt::checkout::checked_path;
use bstd::args::Args;
use bstd::cli::ParseOutcome;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::fs::{Dir, EntryKind, Fs, FsKind, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;

/// Maximum workspace/sibling context files read for cross-file hover documentation.
const MAX_CONTEXT_FILES: usize = 32;

/// Maximum combined bytes across all loaded context files (rule 18 bounded work).
const MAX_CONTEXT_BYTES: usize = 2 * 1024 * 1024;

// Leave space in the request frame for indexes, import hints and rendering.
const MAX_SOURCE_BYTES: usize = 8 << 20;
const MAX_CONTEXT_HINTS: usize = 256;
const MAX_PATH_BYTES: usize = 4096;

// Bound names before copying them into every candidate in the request frame.
fn check_name(raw: &str) -> Result<(), CliError> {
    if raw.len() > MAX_PATH_BYTES || raw.chars().any(char::is_control) {
        return Err(CliError::Usage("inspect paths and selectors must fit in 4096 bytes and contain no control characters"));
    }
    Ok(())
}

fn read_source(cx: &Cx, dir: &Dir<ReadWrite>, path: &Path, out: &mut Bytes<'_>) -> Result<(), CliError> {
    let before = dir.look(cx, path)?;
    if before.look.kind != EntryKind::File {
        return Err(CliError::UsageText(format_usage_text(
            &format_args!("expected regular inspect source `{}`, found {:?}", path.as_str(), before.look.kind),
        )));
    }
    let len = match usize::try_from(before.look.len) {
        Ok(n) if n <= MAX_SOURCE_BYTES => n,
        Ok(_) | Err(_) => return Err(CliError::Text { what: "inspect source exceeds the 8 MiB input limit" }),
    };
    if dir.read_range_confined(cx, path, 0, len + 1, out)? != len
        || out.len() != len || dir.look(cx, path)? != before
    {
        return Err(CliError::Text { what: "inspect source file changed during read" });
    }
    Ok(())
}

/// Splits `<path[::item_filter]>` or `<path:line-range>` into `(path, target_slice)`.
fn split_target<'a>(raw: &'a str, lines_flag: Option<LineRange>) -> Result<(&'a str, InspectTarget<'a>), CliError> {
    check_name(raw)?;
    if raw.is_empty() || raw.starts_with(':') {
        return Err(CliError::Usage("blaze inspect requires a nonempty path before a slice"));
    }
    if let Some((path, item)) = raw.split_once("::") {
        if item.split("::").any(|part| part.trim().is_empty()) {
            return Err(CliError::Usage("blaze inspect requires an item name after `::`"));
        }
        if lines_flag.is_some() {
            return Err(CliError::Usage("blaze inspect accepts either an item or --lines"));
        }
        return Ok((path, InspectTarget::Item(item)));
    }
    // Check trailing `:start-end` / `:42` (only after the last `/`, so drive letters/paths aren't split).
    if let Some((path, spec)) = raw.rsplit_once(':').filter(|(_, spec)| !spec.contains('/')) {
        if let Some(range) = LineRange::parse(spec) {
            if lines_flag.is_some_and(|lines| lines != range) {
                return Err(CliError::Usage("blaze inspect: path slice conflicts with --lines"));
            }
            return Ok((path, InspectTarget::Lines(range)));
        }
        return Err(CliError::Usage(
            "`blaze inspect`: invalid `:line` slice (expected `:42`, `:10-80`, or `:10..=80`)",
        ));
    }
    Ok((raw, lines_flag.map_or(InspectTarget::WholeFile, InspectTarget::Lines)))
}

/// Reads `src/main.{bl,rs}` if present in `dir`, otherwise `src/lib.{bl,rs}`, returning the
/// relative file name. Refuses ambiguous dual `.bl` + `.rs` entry files explicitly.
fn read_dir_entry(cx: &Cx, dir: &Dir<ReadWrite>, out: &mut Bytes<'_>) -> Result<&'static str, CliError> {
    let exists = |rel: &str| -> Result<bool, CliError> {
        let p = Path::new(rel)?;
        match dir.look(cx, &p) {
            Ok(stamp) => Ok(!matches!(stamp.look.kind, EntryKind::Gone | EntryKind::Dir)),
            Err(e) if matches!(e.kind, FsKind::NotFound) => Ok(false),
            Err(e) => Err(e.into()),
        }
    };
    let (main_bl, main_rs) = (exists("src/main.bl")?, exists("src/main.rs")?);
    if main_bl && main_rs {
        return Err(CliError::Text { what: "ambiguous package entry: both `src/main.bl` and `src/main.rs` exist" });
    }
    if main_bl {
        read_source(cx, dir, &Path::new("src/main.bl")?, out)?;
        return Ok("src/main.bl");
    }
    if main_rs {
        read_source(cx, dir, &Path::new("src/main.rs")?, out)?;
        return Ok("src/main.rs");
    }
    let (lib_bl, lib_rs) = (exists("src/lib.bl")?, exists("src/lib.rs")?);
    if lib_bl && lib_rs {
        return Err(CliError::Text { what: "ambiguous package entry: both `src/lib.bl` and `src/lib.rs` exist" });
    }
    if lib_bl {
        read_source(cx, dir, &Path::new("src/lib.bl")?, out)?;
        return Ok("src/lib.bl");
    }
    read_source(cx, dir, &Path::new("src/lib.rs")?, out)?;
    Ok("src/lib.rs")
}

/// Reads an absolute `.rs` file or directory entry (`src/main.rs` / `src/lib.rs`) using pure `bstd::fs`.
fn read_absolute<'f>(
    cx: &Cx,
    fs: &Fs,
    raw: &str,
    out: &mut Bytes<'_>,
) -> Result<Guarded<'f, String>, CliError> using alloc: Alloc<'f> {
    let trimmed = raw.trim_end_matches('/');
    let Some((folder, leaf)) = trimmed.rsplit_once('/') else {
        return Err(CliError::Text { what: "inspect target path has no folder" });
    };
    if edition::is_source_path(leaf) {
        let dir = fs.home(cx, "/", &checked_path(folder.trim_start_matches('/'))?)
            .map_err(|e| CliError::UsageText(format_usage_text(&e)))?;
        read_source(cx, &dir, &checked_path(leaf)?, out)?;
        Ok(guard(String::from_str(trimmed), alloc))
    } else {
        let dir = fs.home(cx, "/", &checked_path(trimmed.trim_start_matches('/'))?)
            .map_err(|e| CliError::UsageText(format_usage_text(&e)))?;
        let entry = read_dir_entry(cx, &dir, out)?;
        Ok(join_rel(trimmed, entry))
    }
}

/// Reads the target file (or `src/main.rs` / `src/lib.rs` inside a directory) through `bstd::fs`,
/// returning its clean display path (relative to workspace root when possible).
fn read_target_source<'f>(
    cx: &Cx,
    fs: &Fs,
    path_arg: Option<&str>,
    out: &mut Bytes<'_>,
) -> Result<(Guarded<'f, String>, bool), CliError> using alloc: Alloc<'f> {
    let Some(raw) = path_arg else {
        let root = fs.root();
        let entry = read_dir_entry(cx, &root, out)?;
        return Ok((guard(String::from_str(entry), alloc), true));
    };
    if raw.starts_with('/') {
        let display = read_absolute(cx, fs, raw, out)?;
        return Ok((display, false));
    }
    let mut clean = guard(String::with_capacity(raw.len()), alloc);
    for part in raw.split('/').filter(|p| !p.is_empty() && *p != ".") {
        if !clean.is_empty() {
            clean.0.push('/');
        }
        clean.0.push_str(part);
    }
    if clean.is_empty() {
        let root = fs.root();
        let entry = read_dir_entry(cx, &root, out)?;
        return Ok((guard(String::from_str(entry), alloc), true));
    }
    let rel_path = checked_path(clean.as_str())?;
    let root = fs.root();
    if root.look(cx, &rel_path)?.look.kind == EntryKind::Dir {
        let sub = root.subdir(&rel_path);
        let entry = read_dir_entry(cx, &sub, out)?;
        clean.0.push('/');
        clean.0.push_str(entry);
        return Ok((clean, true));
    }
    read_source(cx, &root, &rel_path, out)?;
    Ok((clean, true))
}

/// Loads referenced sibling modules and workspace crate source files through `bstd::fs::Dir`
/// (bounded by [`MAX_CONTEXT_FILES`] and [`MAX_CONTEXT_BYTES`]) so `inspect_file_view` can attach
/// cross-file LSP hover documentation.
fn load_workspace_context<'f>(
    cx: &Cx,
    fs: &Fs,
    target_rel: &str,
    source: &str,
    edition: edition::PackageEdition,
    frame: &'f Frame,
) -> Result<Scratch<'f, ContextFile<'f>>, CliError> using alloc: Alloc<'f> {
    let mut loaded = Scratch::new();
    let mut seen = guard(Set::<&str>::new(), alloc);
    // Deduplication and the view share each immutable path in the request frame.
    let keep = |text: &str| frame.arena().try_put_str(text)
        .map_err(|err| CliError::UsageText(format_usage_text(&err)));
    seen.0.try_insert(keep(target_rel)?)
        .map_err(|err| CliError::UsageText(format_usage_text(&err.why)))?;

    let root = fs.root();
    let hints = collect_import_hints(source, edition, frame);
    let (target_dir, target_leaf) = target_rel.rsplit_once('/').unwrap_or(("", target_rel));
    let target_stem = edition::strip_source_ext(target_leaf).map_or(target_leaf, |(s, _)| s);
    let crate_src_dir = find_crate_src_dir(target_rel);

    let mut total_bytes = 0usize;

    let mut try_load = |rel: &str, crate_name: &str| -> Result<(), CliError> {
        if loaded.len() >= MAX_CONTEXT_FILES || total_bytes >= MAX_CONTEXT_BYTES {
            return Ok(());
        }
        check_name(rel)?;
        let cleaned = clean_rel_path(rel);
        // An import can expand to many paths with the same missing prefix.
        // Cache misses and over-budget files too, before performing any I/O.
        if cleaned.is_empty() || seen.0.contains(cleaned.as_str()) {
            return Ok(());
        }
        let relative = keep(cleaned.as_str())?;
        seen.0.try_insert(relative)
            .map_err(|err| CliError::UsageText(format_usage_text(&err.why)))?;
        let path = checked_path(relative)?;
        let stamp = match root.look(cx, &path) {
            Ok(stamp) => match stamp.look.kind {
                EntryKind::File => stamp,
                EntryKind::Dir | EntryKind::Gone => return Ok(()),
                EntryKind::Link | EntryKind::Other | EntryKind::Unknown => {
                    return Err(CliError::UsageText(format_usage_text(
                        &format_args!("expected regular inspect context `{}`", path.as_str()),
                    )));
                }
            },
            // These are speculative candidates, e.g. both foo.rs and foo/mod.rs.
            Err(e) if matches!(e.kind, FsKind::NotFound | FsKind::NotADirectory | FsKind::IsADirectory) => {
                return Ok(());
            }
            Err(e) => return Err(e.into()),
        };
        let Ok(len) = usize::try_from(stamp.look.len) else {
            return Ok(()); // Larger than the address space and thus the context budget.
        };
        if len > MAX_CONTEXT_BYTES - total_bytes {
            return Ok(());
        }
        // Read one sentinel byte beyond the stated length, bounding even a growing file.
        let mut buf = Bytes::new_in(frame, "inspect context");
        // A positive stamp commits us to this candidate. A subsequent disappearance
        // or replacement is a failed read, not a speculative miss.
        if root.read_range_confined(cx, &path, 0, len + 1, &mut buf)? != len {
            return Err(CliError::Text { what: "inspect context file changed length during read" });
        }
        let text_str = context_text(buf.as_slice(), len)?;
        if root.look(cx, &path)? != stamp {
            return Err(CliError::Text { what: "inspect context file changed during read" });
        }
        total_bytes += len;
        loaded.try_push(ContextFile {
            path: relative,
            crate_name: keep(crate_name)?,
            text: keep(text_str)?,
        }).map_err(|err| CliError::UsageText(format_usage_text(&err.why)))?;
        Ok(())
    };

    // Unannotated children of foo.rs live under foo/, whereas #[path] is
    // relative to the source file's directory even for non-root modules.
    let dir_name = target_dir.rsplit('/').next().unwrap_or("");
    let standalone = matches!(dir_name, "tests" | "examples" | "benches")
        && crate_src_dir.is_none();
    let child_dir = if target_dir.is_empty() || standalone
        || target_dir == "src/bin" || target_dir.ends_with("/src/bin")
        || matches!(target_leaf, "build.rs" | "build.bl") && crate_src_dir.is_none()
        || edition::is_root_file_name(target_leaf) || edition::is_mod_file_name(target_leaf)
    {
        guard(String::from_str(target_dir), alloc)
    } else {
        join_rel(target_dir, target_stem)
    };
    // Missing candidates also consume path storage and filesystem probes.
    for (mod_name, explicit_path) in hints.mods.iter().take(MAX_CONTEXT_HINTS) {
        if let Some(explicit) = explicit_path {
            check_name(explicit.as_str())?;
            if explicit.as_str().starts_with('/') {
                continue;
            }
            let joined = join_rel(target_dir, explicit.as_str());
            try_load(joined.as_str(), "crate")?;
            continue;
        }
        check_name(mod_name.as_str())?;
        for ext in edition::SOURCE_EXTENSIONS {
            let mut c1 = join_rel(child_dir.as_str(), mod_name.as_str());
            c1.0.push_str(ext);
            try_load(c1.as_str(), "crate")?;

            let mut c2 = join_rel(child_dir.as_str(), mod_name.as_str());
            c2.0.push_str("/mod");
            c2.0.push_str(ext);
            try_load(c2.as_str(), "crate")?;
        }
    }

    // 2. Expanded `use` paths (`crate::...`, `super::...`, and workspace crates `crates/<kebab>/src/...`).
    let mut saw_crate_or_super = false;
    for path_segs in hints.use_paths.iter().take(MAX_CONTEXT_HINTS) {
        let Some(first) = path_segs.first().map(|segment| segment.as_str()) else { continue };
        let second = path_segs.get(1).map(|segment| segment.as_str());
        let third = path_segs.get(2).map(|segment| segment.as_str());
        for segment in [Some(first), second, third].into_iter().flatten() {
            check_name(segment)?;
        }

        if first == "crate" {
            saw_crate_or_super = true;
            if let Some(src_dir) = crate_src_dir {
                if let Some(s) = second {
                    for ext in edition::SOURCE_EXTENSIONS {
                        let mut p1 = join_rel(src_dir, s);
                        p1.0.push_str(ext);
                        try_load(p1.as_str(), "crate")?;

                        let mut p2 = join_rel(src_dir, s);
                        p2.0.push_str("/mod");
                        p2.0.push_str(ext);
                        try_load(p2.as_str(), "crate")?;

                        if let Some(t) = third {
                            let mut p3 = join_rel(src_dir, s);
                            p3.0.push('/');
                            p3.0.push_str(t);
                            p3.0.push_str(ext);
                            try_load(p3.as_str(), "crate")?;
                        }
                    }
                }
                for root_name in ["lib.bl", "lib.rs"] {
                    let root_lib = join_rel(src_dir, root_name);
                    try_load(root_lib.as_str(), "crate")?;
                }
            }
        } else if first == "super" {
            saw_crate_or_super = true;
            let parent_dir = target_dir.rsplit_once('/').map_or("", |(p, _)| p);
            if let Some(s) = second {
                for ext in edition::SOURCE_EXTENSIONS {
                    let mut p1 = join_rel(parent_dir, s);
                    p1.0.push_str(ext);
                    try_load(p1.as_str(), "crate")?;

                    let mut p2 = join_rel(target_dir, s);
                    p2.0.push_str(ext);
                    try_load(p2.as_str(), "crate")?;
                }
            }
            if !target_dir.is_empty() {
                for ext in edition::SOURCE_EXTENSIONS {
                    let mut parent_file = guard(String::from_str(target_dir), alloc);
                    parent_file.0.push_str(ext);
                    try_load(parent_file.as_str(), "crate")?;
                }
                for mod_name in ["mod.bl", "mod.rs"] {
                    let parent_mod = join_rel(target_dir, mod_name);
                    try_load(parent_mod.as_str(), "crate")?;
                }
            }
        } else if !matches!(first, "core" | "alloc" | "std" | "self") {
            // Map Rust crate ident (`blaze_core`, `bstd`) to workspace crate folder (`crates/blaze-core`, `crates/blaze-std`).
            let folder_name = workspace_crate_folder(first);
            let mut ws_src = guard(String::with_capacity(7 + folder_name.0.len() + 4), alloc);
            ws_src.0.push_str("crates/");
            ws_src.0.push_str(folder_name.as_str());
            ws_src.0.push_str("/src");

            if let Some(s) = second {
                for ext in edition::SOURCE_EXTENSIONS {
                    let mut m1 = join_rel(ws_src.as_str(), s);
                    m1.0.push_str(ext);
                    try_load(m1.as_str(), first)?;

                    let mut m2 = join_rel(ws_src.as_str(), s);
                    m2.0.push_str("/mod");
                    m2.0.push_str(ext);
                    try_load(m2.as_str(), first)?;

                    if let Some(t) = third {
                        let mut m3 = join_rel(ws_src.as_str(), s);
                        m3.0.push('/');
                        m3.0.push_str(t);
                        m3.0.push_str(ext);
                        try_load(m3.as_str(), first)?;
                    }
                }
            }
            for root_name in ["lib.bl", "lib.rs"] {
                let ws_lib = join_rel(ws_src.as_str(), root_name);
                try_load(ws_lib.as_str(), first)?;
            }
        }
    }

    // If the file is inside a crate and didn't already load its crate root, load `lib.{bl,rs}` once.
    if let Some(src_dir) = crate_src_dir.filter(|_| !saw_crate_or_super) {
        for root_name in ["lib.bl", "lib.rs"] {
            let root_lib = join_rel(src_dir, root_name);
            try_load(root_lib.as_str(), "crate")?;
        }
    }

    Ok(loaded)
}

fn context_text(bytes: &[u8], stated_len: usize) -> Result<&str, CliError> {
    if bytes.len() != stated_len {
        return Err(CliError::Text { what: "inspect context file changed length during read" });
    }
    core::str::from_utf8(bytes).map_err(|err| CliError::UsageText(format_usage_text(
        &format_args!("inspect context file is not valid UTF-8: {err}"),
    )))
}

fn find_crate_src_dir(rel: &str) -> Option<&str> {
    if let Some(idx) = rel.find("/src/") {
        return rel.get(..idx + 4);
    }
    if rel.starts_with("src/") {
        return Some("src");
    }
    None
}

fn workspace_crate_folder<'f>(ident: &str) -> Guarded<'f, String> using alloc: Alloc<'f> {
    if ident == "bstd" {
        return guard(String::from_str("blaze-std"), alloc);
    }
    let mut out = guard(String::with_capacity(ident.len()), alloc);
    for ch in ident.chars() {
        out.0.push(if ch == '_' { '-' } else { ch });
    }
    out
}

fn join_rel<'f>(dir: &str, leaf: &str) -> Guarded<'f, String> using alloc: Alloc<'f> {
    if dir.is_empty() {
        return guard(String::from_str(leaf), alloc);
    }
    let capacity = dir.len().saturating_add(leaf.len()).min(MAX_PATH_BYTES) + 1;
    let mut out = guard(String::with_capacity(capacity), alloc);
    out.0.push_str(dir);
    out.0.push('/');
    out.0.push_str(leaf);
    out
}

fn clean_rel_path<'f>(raw: &str) -> Guarded<'f, String> using alloc: Alloc<'f> {
    // Source-provided paths must never redirect a probe through a parent.
    if raw.starts_with('/') || raw.contains('\\') || raw.split('/').any(|seg| seg == "..") {
        return guard(String::new(), alloc);
    }
    let mut out = guard(String::with_capacity(raw.len().min(MAX_PATH_BYTES)), alloc);
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if !out.is_empty() {
            out.0.push('/');
        }
        out.0.push_str(seg);
    }
    out
}

/// Runs `blaze inspect`.
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    out: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let alloc = heap.alloc();
    let parsed = match crate::entry::parse(args, alloc)? {
        ParseOutcome::Matched(parsed) => parsed,
        ParseOutcome::Help { .. } => return crate::entry::print_help(cx, Some("inspect"), out),
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(Status::OK);
        }
    };
    let target_arg = match parsed.positionals() {
        [] => None,
        &[target] => Some(target),
        _extra => return Err(CliError::Usage("blaze inspect takes at most one target")),
    };
    let lines = parsed.opt("lines").map(|val| LineRange::parse(val).ok_or(CliError::Usage(
        "`blaze inspect --lines` expects a 1-based range like `10-80`, `10..=80`, or `42`",
    ))).transpose()?;
    let edition = match parsed.opt("edition") {
        Some(val) => edition::PackageEdition::of_manifest(val).map_err(|err| CliError::UsageText(format_usage_text(
            &format_args!("blaze inspect --edition: {err} (expected 2015, 2018, 2021, 2024, or blaze-2026.11)"),
        )))?,
        None => BLAZE_EDITION,
    };
    let mut opts = ViewOpts::default();
    opts.show_docs = !parsed.flag("no-docs");
    opts.show_outline = !parsed.flag("no-outline");
    opts.show_types = !parsed.flag("no-types");
    opts.inspect.all_exprs = parsed.flag("all-exprs");
    opts.inspect.coercions = !parsed.flag("no-coercions");
    opts.inspect.defaults = !parsed.flag("no-defaults");
    opts.inspect.try_sites = !parsed.flag("no-try");
    opts.inspect.bindings = !parsed.flag("no-bindings");
    let frame = cx.frame();
    let (path_arg, target) = match target_arg {
        Some(raw) => {
            let (p, t) = split_target(raw, lines)?;
            (Some(p), t)
        }
        None => (None, lines.map_or(InspectTarget::WholeFile, InspectTarget::Lines)),
    };

    let mut raw_bytes = Bytes::new_in(frame, "inspect source");
    let (display_path, is_workspace_rel) = with alloc = frame.arena().alloc() {
        read_target_source(cx, fs, path_arg, &mut raw_bytes)?
    };
    let source = core::str::from_utf8(raw_bytes.as_slice()).map_err(|err| CliError::UsageText(format_usage_text(
        &format_args!("inspect target file is not valid UTF-8: {err}"),
    )))?;

    let ctx_refs = with alloc = frame.arena().alloc() {
        if opts.show_docs && is_workspace_rel {
            load_workspace_context(cx, fs, display_path.as_str(), source, edition, frame)?
        } else {
            Scratch::new()
        }
    };

    let store_alloc = heap.alloc();
    let view = inspect_file_view(
        display_path.as_str(),
        source,
        edition,
        target,
        ctx_refs.as_slice(),
        opts,
        store_alloc,
        frame,
    )
    .map_err(|e| CliError::Tool(OwnBox::new_in(e, store_alloc)))?;

    let rendered = if parsed.flag("json") {
        render_llm_json(&view, frame)
    } else {
        render_llm_view(&view, frame)
    };
    out.write_all(cx, rendered.as_bytes())?;
    Ok(Status::OK)
}

#[cfg(test)]
mod tests {
    use super::{LineRange, clean_rel_path, context_text, split_target};

    #[test]
    fn context_paths_reject_parent_and_root_components() -> Result<(), bstd::mem::MemError> {
        let frame = bstd::mem::Frame::with_reserve(64 << 10, bstd::mem::Tag::Other)?;
        with alloc = frame.arena().alloc() {
            for path in ["/absolute.rs", "../escape.rs", "src/../sibling.rs", r"src\..\escape.rs"] {
                assert!(clean_rel_path(path).is_empty());
            }
            assert_eq!(clean_rel_path("src/./a//é.rs").as_str(), "src/a/é.rs");
        }
        Ok(())
    }

    #[test]
    fn invalid_slices_do_not_select_the_current_project_or_drop_an_item() {
        for target in ["", ":42", "::foo", "file.rs::", "file.rs::x::", "file.rs:: ", "a\0b", "a\nb"] {
            assert!(split_target(target, None).is_err());
        }
        assert!(split_target("file.rs::foo", Some(LineRange { start: 1, end: 2 })).is_err());
    }

    #[test]
    fn target_limit_counts_bytes_and_preserves_qualified_names() {
        let mut path = "é".repeat(super::MAX_PATH_BYTES / 2);
        assert!(split_target(&path, None).is_ok());
        path.push('x');
        assert!(split_target(&path, None).is_err());
        assert!(split_target("é.rs::Type::method", None).is_ok());
    }

    #[test]
    fn context_requires_the_stated_byte_length_and_valid_utf8() {
        assert!(context_text(b"a", 2).is_err());
        assert!(context_text(b"ab", 1).is_err());
        assert!(context_text(&[0xc3], 1).is_err());
        assert!(matches!(context_text("é".as_bytes(), 2), Ok("é")));
        assert!(matches!(context_text(b"", 0), Ok("")));
    }
}
