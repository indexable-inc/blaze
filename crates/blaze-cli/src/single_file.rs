//! Single-file Rust & Blaze script runner (`blaze run script.rs [-- args...]`,
//! `blaze check script.rs`, `blaze test script.rs`).
//!
//! Supports:
//! - Optional `#!...` shebang (e.g. `#!/usr/bin/env -S blaze run`), replaced with a blank line
//!   so diagnostic line numbers match the original `.rs` file 1-to-1.
//! - Optional RFC 3424 frontmatter (`---` ... `---` TOML block), also blanked in `src/main.rs`
//!   for exact line-number preservation.
//! - Automatic edition detection when frontmatter does not declare `edition`:
//!   `blaze-2026.11` for `bstd` scripts (`fn main(cx: ...)` / `bstd::`), `2024` otherwise.
//! - Deterministic content-addressed workspace under `<home>/.blaze/scripts/<stem>-<hash16>/`,
//!   written only on content change so warm runs hit Blaze's cache immediately.

use blaze_ids::Hasher;
pub(crate) use blaze_driver::single_file::is_script_arg;
use blaze_own::String as OwnString;
use bstd::cx::Cx;
use bstd::fs::{Content, Dir, Durable, Fs, FsKind, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::CliError;
use crate::run_package::Located;
use crate::store::Home;

/// Identity of a script workspace and both files materialized there.
const SCRIPT_PATH_DOMAIN: &str = "blaze-cli single-file workspace 2";

/// Write `bytes` to `dir/path` only if the existing file is missing or differs in content.
fn write_if_changed(cx: &Cx, dir: &Dir<ReadWrite>, path: &str, bytes: &[u8], frame: &Frame) -> Result<(), CliError> {
    let p = Path::new(path)?;
    let mut existing = Bytes::new_in(frame, "single_file existing");
    match dir.read_all_confined(cx, &p, &mut existing) {
        Ok(_) if existing.as_slice() == bytes => return Ok(()),
        Ok(_) => {}
        Err(err) if matches!(err.kind, FsKind::NotFound) => {}
        Err(err) => return Err(err.into()),
    }
    dir.publish(cx, &p, Content::bytes(bytes), Durable::No)?;
    Ok(())
}

/// Read an absolute script path through `Fs::home` over its parent directory (pure `bstd::fs`).
fn read_absolute(cx: &Cx, fs: &Fs, raw: &str, out: &mut Bytes<'_>) -> Result<(), CliError> {
    let Some((folder, file)) = raw.rsplit_once('/') else {
        return Err(CliError::Text { what: "single-file script path has no folder" });
    };
    let Some((parent, name)) = folder.rsplit_once('/') else {
        return Err(CliError::Text { what: "single-file script folder is not beneath a directory" });
    };
    let parent = if parent.is_empty() { "/" } else { parent };
    let dir = fs.home(cx, parent, &Path::new(name)?)
        .map_err(|error| CliError::Store(crate::store::StoreFailure::Home(error)))?;
    dir.read_all(cx, &Path::new(file)?, out)?;
    Ok(())
}

/// Materialize a single `.rs` script into `<home>/.blaze/scripts/<stem>-<hash16>/` and return
/// its `Located` workspace root so `blaze run`, `blaze check`, and `blaze test` execute it directly.
pub(crate) fn prepare<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: Option<crate::store::HomeRoot<'_>>,
    raw: &str,
    frame: &'f Frame,
) -> Result<Located<'f>, CliError> {
    let mut raw_bytes = Bytes::new_in(frame, "single_file source");
    let key_str: &str = if raw.starts_with('/') {
        read_absolute(cx, fs, raw, &mut raw_bytes)?;
        raw
    } else {
        let mut clean = OwnString::with_capacity_in(raw.len(), frame);
        for part in raw.split('/').filter(|p| !p.is_empty() && *p != ".") {
            if !clean.is_empty() {
                clean.push('/');
            }
            clean.push_str(part);
        }
        let rel = crate::work::held_str(clean.as_str(), frame);
        fs.root().read_all(cx, &Path::new(rel)?, &mut raw_bytes)?;
        rel
    };

    let raw_text = core::str::from_utf8(raw_bytes.as_slice()).map_err(|_| CliError::Text {
        what: "single-file script is not valid UTF-8",
    })?;

    let synth = blaze_driver::single_file::synthesize(raw, raw_text, blaze_own::Alloc::of(frame));

    // Concurrent invocations may use the same relative path from different checkouts.
    // Only identical workspace contents can share the two independently published files.
    let mut workspace = Hasher::new(SCRIPT_PATH_DOMAIN);
    for field in [key_str.as_bytes(), synth.manifest.as_bytes(), synth.source.as_bytes()] {
        workspace.update(&bstd::int::Cast::<usize, u64>::widen(field.len()).to_le_bytes()).update(field);
    }
    let id = workspace.finish();
    let mut hex = OwnString::with_capacity_in(16, frame);
    blaze_hex::encode_append(&id.0[..8], &mut hex);
    let rel_ws = blaze_own::text::format(frame, core::format_args!("scripts/{}-{}", synth.package_name.as_str(), hex.as_str()));
    let manifest_rel = blaze_own::text::format(frame, core::format_args!("{}/Cargo.toml", rel_ws.as_str()));
    let main_rel = blaze_own::text::format(frame, core::format_args!("{}/src/main.{}", rel_ws.as_str(), synth.extension));

    let home = Home::of(cx, fs, home_root)?;
    write_if_changed(cx, home.dir(), manifest_rel.as_str(), synth.manifest.as_bytes(), frame)?;
    write_if_changed(cx, home.dir(), main_rel.as_str(), synth.source.as_bytes(), frame)?;
    let ws_dir = home.dir().subdir(&Path::new(rel_ws.as_str())?);

    let abs_at = match home_root {
        Some(root) => root.format_subpath(rel_ws.as_str(), frame),
        None => blaze_own::text::format(frame, core::format_args!(".blaze/{}", rel_ws.as_str())),
    };
    let at = crate::work::held_str(abs_at.as_str(), frame);
    Ok(Located { root: ws_dir, at, member: "", manifest: None, source_tree: None })
}
