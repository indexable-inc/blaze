//! Copy only a checkout's pinned shelf into an isolated verification home.

use std::path::Path;
use blaze_toolchain::{ToolchainId, ToolchainView};

/// Seeds `dst_toolchain` with ONLY the checkout's `PINNED` toolchain manifest and its verified
/// referenced packs from `src_toolchain` (hardlinking on the same filesystem, falling back to
/// copying across devices so `openat2(RESOLVE_NO_SYMLINKS)` in `HomeShelf` works cleanly).
/// Returns `Ok(true)` when the full pinned shelf was seeded, `Ok(false)` when `PINNED` or any
/// referenced pack is absent in `src_toolchain` (leaving `blaze` to cut/fetch as usual).
pub(super) fn seed_pinned_toolchain_shelf(root: &Path, src_toolchain: &Path, dst_toolchain: &Path) -> Result<bool, String> {
    let pinned_path = root.join("crates/blaze-toolchain/PINNED");
    let raw_pin = match std::fs::read_to_string(&pinned_path) {
        Ok(s) => s,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", pinned_path.display())),
    };
    let pin_hex = raw_pin.trim();
    let mut expected_bytes = [0u8; 32];
    if pin_hex.len() != 64 || !matches!(blaze_hex::decode_into(pin_hex.as_bytes(), &mut expected_bytes), Ok(32)) {
        return Err(format!("{}: invalid PINNED toolchain hex `{pin_hex}`", pinned_path.display()));
    }
    let expected_id = ToolchainId(expected_bytes);
    let src_manifest = src_toolchain.join(pin_hex);
    match src_manifest.symlink_metadata() {
        Ok(meta) if meta.is_file() => {}
        Ok(_) => return Err(format!("{}: expected a regular manifest", src_manifest.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", src_manifest.display())),
    }
    let manifest_bytes = match std::fs::read(&src_manifest) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", src_manifest.display())),
    };
    let view = ToolchainView::open(&manifest_bytes, expected_id)
        .map_err(|e| format!("{}: invalid pinned toolchain manifest: {e:?}", src_manifest.display()))?;
    let mut pack_names = std::collections::BTreeSet::new();
    for krate in view.crates() {
        pack_names.insert(blaze_hex::Hex(&krate.pack).to_string());
    }
    for name in &pack_names {
        let pack = src_toolchain.join(name);
        match pack.symlink_metadata() {
            Ok(meta) if meta.is_file() => {}
            Ok(_) => return Err(format!("{}: expected a regular pack", pack.display())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
            Err(e) => return Err(format!("{}: {e}", pack.display())),
        }
    }
    std::fs::create_dir_all(dst_toolchain).map_err(|e| format!("{}: {e}", dst_toolchain.display()))?;
    let link_or_copy = |name: &str| -> Result<(), String> {
        let src = src_toolchain.join(name);
        let dst = dst_toolchain.join(name);
        match std::fs::hard_link(&src, &dst) {
            Ok(()) => Ok(()),
            Err(link) => {
                let copy = || -> std::io::Result<u64> {
                    let mut source = std::fs::File::open(&src)?;
                    let mut target = std::fs::OpenOptions::new().create_new(true).write(true).open(&dst)?;
                    std::io::copy(&mut source, &mut target)
                };
                copy().map(|_| ()).map_err(|e| format!("linking {} to {}: {link}; copying: {e}", src.display(), dst.display()))
            }
        }
    };
    for pack in &pack_names {
        link_or_copy(pack)?;
    }
    // Install the manifest last, matching `ensure.rs`'s atomic ordering invariant.
    link_or_copy(pin_hex)?;
    Ok(true)
}
