//! A folder of build-script stored files as readers read them ([`StoredFiles`]): the one
//! `blaze_build_script::outputs::StoredBytes` over files on disk, for the command (the home's
//! `<home>/.blaze/build-script/files`) and for the examples that read exported records
//! (`<dir>/files` beside `tempo_scripts export`'s records).

use std::path::PathBuf;

use blaze_build_script::outputs::{StoredBytes, StoredError, StoredRef, StoredWhy};

/// Stored files, each mapped read-only from `<folder>/<sha256 hex>` the first time a reader
/// asks it, and never before. Opening a record maps nothing, so `check` of a crate that
/// includes a native script's `bindings.rs` maps that one file and never the 810 MB archive
/// beside it; a link maps the archive. Each mapping is verified once before publication.
pub struct StoredFiles {
    /// `None`: there is no area (the command has no home, or an exported folder has no
    /// `files`): each ask is refused [`StoredWhy::NoArea`].
    folder: Option<PathBuf>,
    /// One slot per stored file the readers may ask, by digest, sorted and each once.
    #[expect(clippy::disallowed_types, reason = "a slot of one file, mapped on its first ask and read by every reader after: per value, not global state")]
    files: std::vec::Vec<([u8; 32], std::sync::OnceLock<Result<blaze_core::Mapping, StoredWhy>>)>,
}

impl StoredFiles {
    /// The files of these digests (any order, repeats allowed) in `folder`: nothing mapped yet.
    /// A digest not given here is answered [`StoredWhy::NotThere`].
    pub fn new(folder: Option<PathBuf>, digests: impl IntoIterator<Item = [u8; 32]>) -> StoredFiles {
        #[expect(clippy::disallowed_types, reason = "see the field")]
        let mut files: std::vec::Vec<([u8; 32], std::sync::OnceLock<Result<blaze_core::Mapping, StoredWhy>>)> =
            digests.into_iter().map(|digest| (digest, std::sync::OnceLock::new())).collect();
        files.sort_by(|a, b| a.0.cmp(&b.0));
        files.dedup_by(|a, b| a.0 == b.0);
        StoredFiles { folder, files }
    }
}

impl StoredBytes for StoredFiles {
    fn bytes(&self, file: &StoredRef<'_>) -> Result<&[u8], StoredError> {
        let refused = |why: StoredWhy| StoredError { sha256: *file.sha256, why };
        let folder = self.folder.as_ref().ok_or(refused(StoredWhy::NoArea))?;
        let at = self.files.binary_search_by(|(digest, _)| digest.cmp(file.sha256)).map_err(|_| refused(StoredWhy::NotThere))?;
        let (_, slot) = self.files.get(at).ok_or_else(|| refused(StoredWhy::NotThere))?;
        let mapped = slot.get_or_init(|| {
            let mut name = [0u8; 64];
            match blaze_core::Mapping::map_file(&folder.join(blaze_hex::encode_array_str(file.sha256, &mut name))) {
                Ok(mapping) if blaze_fetch::peer::sha256(mapping.bytes()) == *file.sha256 => Ok(mapping),
                Ok(_) => Err(StoredWhy::Unreadable),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => Err(StoredWhy::NotThere),
                Err(_) => Err(StoredWhy::Unreadable),
            }
        });
        let bytes = mapped.as_ref().map_err(|why| refused(*why))?.bytes();
        // Length is a claim of the individual record, not a property of the digest slot.
        let found = u64::try_from(bytes.len()).map_err(|_| refused(StoredWhy::Unreadable))?;
        if found != file.len {
            return Err(refused(StoredWhy::Length { found }));
        }
        Ok(bytes)
    }
}

#[cfg(test)]
mod tests {
    use blaze_build_script::guarded::GuardedVec;
    use blaze_build_script::outputs::{FileLimits, FileMode, OutFileRef, Outputs, StoredBytes, StoredRef, StoredWhy};
    use blaze_unit_graph::UnitId;

    use super::StoredFiles;
    use crate::ScriptRecords;

    /// An exported folder's records read their stored files from `<dir>/files` (the census's
    /// `--scripts` reader): the bytes equal; no area is `NoArea`; a file the area lacks is
    /// `NotThere`, each a typed error naming the digest, never an empty file.
    #[test]
    fn exported_records_read_their_stored_files_from_the_folder() {
        let alloc = blaze_own::testing::heap().alloc();
        let dir = std::env::temp_dir().join(std::format!("blaze-world-stored-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        if let Err(err) = std::fs::create_dir_all(dir.join("files")) {
            panic!("a test folder: {err:?}");
        }
        let bytes = b"pub const X: u32 = 1;\n";
        let len = match u64::try_from(bytes.len()) {
            Ok(len) => len,
            Err(err) => panic!("fixture length: {err:?}"),
        };
        let digest = blaze_fetch::peer::sha256(bytes);
        let mut hex = [0u8; 64];
        if let Err(err) = std::fs::write(dir.join("files").join(blaze_hex::encode_array_str(&digest, &mut hex)), bytes) {
            panic!("the stored file: {err:?}");
        }
        let mut outputs = Outputs::new_in("/target/debug/build/x-0/out", alloc);
        if let Err(err) = outputs.add_stored("bindings.rs", len, FileMode::Plain, digest, FileLimits::DEFAULT, alloc) {
            panic!("a stored file: {err:?}");
        }
        if let Err(err) = outputs.add_stored("gone.rs", 3, FileMode::Plain, [7; 32], FileLimits::DEFAULT, alloc) {
            panic!("a stored file: {err:?}");
        }
        let mut record = GuardedVec::new_in(alloc);
        outputs.encode_into(&mut record);

        let read = |folder: Option<std::path::PathBuf>| {
            let records = match ScriptRecords::new([(UnitId(3), record.as_slice())], alloc) {
                Ok(records) => records,
                Err(err) => panic!("a record: {err:?}"),
            };
            let area = StoredFiles::new(folder, records.stored_digests());
            let Some(opened) = records.with_area(&area).outputs(UnitId(3)) else { panic!("unit 3's record") };
            let file = |name: &str| match opened.file(name) {
                Some(OutFileRef::Stored(stored)) => opened.bytes_of(OutFileRef::Stored(stored)).map(<[u8]>::to_vec).map_err(|e| e.why),
                other => panic!("{name}: {other:?}"),
            };
            (file("bindings.rs"), file("gone.rs"))
        };
        let (with, gone) = read(Some(dir.join("files")));
        let (without, _) = read(None);
        {
            let area = StoredFiles::new(Some(dir.join("files")), [digest, digest]);
            let mut file = StoredRef { name: "bindings.rs", len: 1, mode: FileMode::Plain, sha256: &digest };
            let Err(err) = area.bytes(&file) else { panic!("expected a length error") };
            assert_eq!(err.why, StoredWhy::Length { found: len });
            file.len = len;
            assert_eq!(area.bytes(&file), Ok(bytes.as_slice()));
        }
        let path = dir.join("files").join(blaze_hex::encode_array_str(&digest, &mut hex));
        if let Err(err) = std::fs::write(path, b"pub const X: u32 = 2;\n") {
            panic!("same-length corruption: {err:?}");
        }
        assert_eq!(read(Some(dir.join("files"))).0, Err(StoredWhy::Unreadable));
        if let Err(err) = std::fs::remove_dir_all(&dir) {
            panic!("remove stored files: {err:?}");
        }
        assert_eq!(with, Ok(bytes.to_vec()));
        assert_eq!(gone, Err(StoredWhy::NotThere));
        assert_eq!(without, Err(StoredWhy::NoArea));
    }
}
