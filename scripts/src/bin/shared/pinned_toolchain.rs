//! Copy only a checkout's verified pinned shelf into an isolated verification home.

use std::{fs::File, path::Path};
use blaze_toolchain::{Shelf, ToolchainId, ToolchainView, shelf};
use super::atomic;

struct AmbientShelf<'a>(&'a Path);

impl Shelf for AmbientShelf<'_> {
    type Error = std::io::Error;
    type Bytes = Vec<u8>;

    fn at(&self) -> shelf::ShelfAt {
        shelf::ShelfAt::Elsewhere
    }

    fn size(&mut self, name: &str) -> std::io::Result<Option<u64>> {
        match self.0.join(name).symlink_metadata() {
            Ok(meta) if meta.is_file() => Ok(Some(meta.len())),
            Ok(_) => Err(std::io::Error::other("expected a regular shelf file")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn read(&mut self, name: &str, size: u64) -> std::io::Result<Vec<u8>> {
        use std::io::Read;
        let mut bytes = Vec::new();
        File::open(self.0.join(name))?.take(size).read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}

/// Seeds `dst_toolchain` with private copies of the verified `PINNED` manifest and its packs.
/// Keep the verified bytes until every claim passes so a missing pack leaves no partial shelf.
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
    let mut source = AmbientShelf(src_toolchain);
    let manifest_bytes = match shelf::open_manifest(&mut source, expected_id) {
        Ok(bytes) => bytes,
        Err(e) if e.why == shelf::Why::Absent => return Ok(false),
        Err(e) => return Err(format!("{}: invalid pinned toolchain manifest: {e}", src_manifest.display())),
    };
    let view = ToolchainView::open(&manifest_bytes, expected_id)
        .map_err(|e| format!("{}: invalid pinned toolchain manifest: {e:?}", src_manifest.display()))?;
    let mut packs = std::collections::BTreeMap::new();
    for krate in view.crates() {
        // Multiple crates can share a source pack, but must agree on its kind and size.
        let name = blaze_hex::Hex(&krate.pack).to_string();
        let claim = (krate.pack_kind, krate.pack_len);
        if let Some((prior, _)) = packs.get(&name) {
            if *prior != claim {
                return Err(format!("{}: conflicting claims for pack {name}", src_manifest.display()));
            }
        } else {
            let bytes = match shelf::open_pack(&mut source, expected_id, &krate) {
                Ok(bytes) => bytes,
                Err(e) if e.why == shelf::Why::Absent => return Ok(false),
                Err(e) => return Err(format!("{}: invalid pinned toolchain pack: {e}", src_toolchain.display())),
            };
            packs.insert(name, (claim, bytes));
        }
    }
    std::fs::create_dir_all(dst_toolchain).map_err(|e| format!("{}: {e}", dst_toolchain.display()))?;
    let publish = |name: &str, bytes: &[u8]| {
        use std::io::Write;
        let dst = dst_toolchain.join(name);
        atomic::publish_with(&dst, false, |file| {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                file.set_permissions(std::fs::Permissions::from_mode(0o600))?;
            }
            file.write_all(bytes)
        })
        .map_err(|e| format!("publishing {}: {e}", dst.display()))
    };
    for (name, (_, bytes)) in packs {
        publish(&name, &bytes)?;
    }
    // Install the manifest last, matching `ensure.rs`'s atomic ordering invariant.
    publish(pin_hex, &manifest_bytes)?;
    Ok(true)
}
