//! Transaction staging for the source overlay.

use super::*;
use crate::format::{
    SnapshotAssetRow, SnapshotCrateRow, SnapshotInput, SnapshotModuleRow, SnapshotOriginRow,
    encode_blob_record, encode_snapshot_record,
};
use blaze_id::ContentId;

impl<'id> DiffOverlay<'_, 'id> {
    /// Stages a complete snapshot over this overlay's base in an empty transaction.
    /// Preparation stays in memory. On error the caller's transaction is untouched.
    pub fn flush_to_snapshot<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        &self,
        db: &mut CodeDb<'id, B, P>,
        tx: &mut CodeDbTx<'id>,
        brand: &BrandedAlloc<'id, A>,
    ) -> Result<SnapshotDigest, CodeDbError> {
        let parent = self.base.snapshot_digest();
        if tx.base_snapshot() != parent || !tx.is_empty() {
            return Err(CodeDbError::Overlay { what: "flush requires an empty transaction over the overlay base" });
        }
        let dirty = &self.state.dirty;
        if dirty.is_empty() {
            return Ok(parent);
        }

        let original = if parent.is_empty() {
            None
        } else {
            Some(LinearGuard::new(
                db.read_record(RecordKind::Snapshot, parent.as_bytes(), brand)?,
                |bytes| bytes.free(brand),
            ))
        };
        let base = original.as_ref().map(|bytes| VerifiedSnapshot::open(bytes.as_slice())).transpose()?;
        let erased = Erased::new(brand.alloc());
        let cap = erased.handle();
        let mut staged = LinearGuard::new(CodeDbTx::begin(parent), |tx| tx.abort(brand));
        staged.set_timestamp_ns(tx.timestamp_ns());
        let mut modules = LinearGuard::new(CompactVec::new(), |v: CompactVec<SnapshotModuleRow<'_>>| v.drop_with(cap));
        let mut assets = LinearGuard::new(CompactVec::new(), |v: CompactVec<SnapshotAssetRow<'_>>| v.drop_with(cap));
        let mut origins = LinearGuard::new(CompactVec::new(), |v: CompactVec<SnapshotOriginRow<'_>>| v.drop_with(cap));
        let mut crates = LinearGuard::new(CompactVec::new(), |v: CompactVec<SnapshotCrateRow<'_>>| v.drop_with(cap));

        with alloc = cap {
            if let Some(base) = base {
                for row in base.modules() {
                    if !dirty.contains_key(&path_key(row.rel_path)) {
                        modules.try_push(row).map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
                for row in base.assets() {
                    if !dirty.contains_key(&path_key(row.rel_path)) {
                        assets.try_push(row).map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
                for row in base.origin_map() {
                    if !dirty.contains_key(&path_key(row.rel_path)) {
                        origins.try_push(row).map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
                for row in base.crates() {
                    crates.try_push(row).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
            for dirty in dirty.values() {
                let path = dirty.path.as_str();
                let Some(file) = dirty.file.as_ref() else { continue };
                let bytes = file.bytes.as_slice();
                if let Some((name, edition)) = &file.rust {
                    let source = core::str::from_utf8(bytes).map_err(|_| CodeDbError::InvalidUtf8)?;
                    let module = import_rust_file(&mut staged, name.as_str(), path, source, *edition, brand)?;
                    modules.try_push(SnapshotModuleRow {
                        rel_path: path,
                        module_digest: module.module_digest,
                        tree_digest: module.tree_digest,
                    }).map_err(|_| CodeDbError::AllocFailure)?;
                    if !crates.as_slice().iter().any(|row| row.crate_name == name.as_str()) {
                        crates.try_push(SnapshotCrateRow {
                            crate_name: name.as_str(),
                            root_tree: module.tree_digest,
                            module_count: 1,
                        }).map_err(|_| CodeDbError::AllocFailure)?;
                    }
                    let (content_id, blob) = encode_blob_record(bytes, brand)?;
                    let blob = LinearGuard::new(blob, |bytes| bytes.free(brand));
                    staged.put_raw_record(RecordKind::Blob, content_id.0, blob.as_slice(), brand)?;
                    origins.try_push(SnapshotOriginRow {
                        rel_path: path,
                        original_bytes_id: content_id,
                    }).map_err(|_| CodeDbError::AllocFailure)?;
                } else {
                    let (content_id, blob) = encode_blob_record(bytes, brand)?;
                    let blob = LinearGuard::new(blob, |bytes| bytes.free(brand));
                    staged.put_raw_record(RecordKind::Blob, content_id.0, blob.as_slice(), brand)?;
                    assets.try_push(SnapshotAssetRow {
                        rel_path: path,
                        content_id,
                        byte_len: bytes.len() as u64,
                    }).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }

        let parents = [parent];
        let manifest_digest = assets.as_slice().iter()
            .find(|row| row.rel_path == "Cargo.toml")
            .map_or_else(
                || if dirty.contains_key(&path_key("Cargo.toml")) {
                    ContentId([0; 32])
                } else {
                    base.map_or(ContentId([0; 32]), |base| base.manifest_digest())
                },
                |row| row.content_id,
            );
        let (snapshot, record) = encode_snapshot_record(&SnapshotInput {
            parents: if parent.is_empty() { &[] } else { &parents },
            timestamp_ns: staged.timestamp_ns(),
            manifest_digest,
            attestation_digest: None,
            crates: crates.as_slice(),
            modules: modules.as_slice(),
            assets: assets.as_slice(),
            origin_map: origins.as_slice(),
        }, brand)?;
        let record = LinearGuard::new(record, |bytes| bytes.free(brand));
        staged.put_raw_record(RecordKind::Snapshot, snapshot.0, record.as_slice(), brand)?;
        tx.install_snapshot(&mut staged, snapshot, brand)?;
        Ok(snapshot)
    }
}
