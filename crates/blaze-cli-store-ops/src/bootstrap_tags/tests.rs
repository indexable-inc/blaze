use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;

use blaze_core::temp::TempDir;

use super::{
    BootstrapProvenance, BootstrapSelector, BootstrapTagError, BootstrapTagStore, PublishBootstrapRequest,
};

type TestResult = Result<(), std::boxed::Box<dyn core::error::Error>>;

fn scratch(binary_path: &Path) -> PublishBootstrapRequest<'_> {
    PublishBootstrapRequest {
        binary_path,
        launcher_path: None,
        fact_shim_path: None,
        version: "0.1",
        git_commit: "123456789abc1111111111111111111111111111",
        tree_digest: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        target_triple: "aarch64-apple-darwin",
        provenance: BootstrapProvenance::FromScratch,
        published_at_epoch_s: 1000,
        set_latest: true,
    }
}

#[test]
fn latest_advances_and_prior_tags_survive_reopen() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-tags-");
    let store = BootstrapTagStore::from_user_home(base.path());
    let binary = base.join("blaze");
    fs::write(&binary, b"first")?;
    let first = scratch(&binary);
    let old = store.publish(&first, alloc)?;
    let latest = BootstrapSelector::parse("latest")?;
    assert_eq!(store.resolve(&latest, None, alloc)?.entry, old.entry);

    fs::write(&binary, b"second")?;
    let second = PublishBootstrapRequest {
        version: "0.2-dev",
        git_commit: "123456789abc2222222222222222222222222222",
        tree_digest: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
        target_triple: "x86_64-unknown-linux-gnu",
        provenance: BootstrapProvenance::FromPrior { parent_digest: old.entry.binary_digest.clone() },
        published_at_epoch_s: 2000,
        ..scratch(&binary)
    };
    let new = store.publish(&second, alloc)?;
    let reopened = BootstrapTagStore::from_user_home(base.path());
    let (entries, current) = reopened.list(alloc)?;
    assert_eq!(current.as_deref(), Some(new.entry.binary_digest.as_str()));
    assert_eq!(entries.len(), 2);
    assert!(entries.contains(&old.entry) && entries.contains(&new.entry));
    assert_eq!(old.entry.provenance, first.provenance);
    assert_eq!(new.entry.provenance, second.provenance);
    assert_eq!(reopened.resolve(&latest, None, alloc)?.entry, new.entry);
    assert_eq!(reopened.resolve(&latest, Some(first.target_triple), alloc)?.entry, old.entry);
    assert_eq!(reopened.resolve(&latest, Some(second.target_triple), alloc)?.entry, new.entry);
    assert!(matches!(
        reopened.resolve(&latest, Some("aarch64-unknown-linux-gnu"), alloc),
        Err(BootstrapTagError::TagNotFound { .. })
    ));
    assert_eq!(fs::read(old.binary_path)?, b"first");
    assert_eq!(fs::read(new.binary_path)?, b"second");
    for raw in [
        first.version,
        first.git_commit,
        "123456789abc11",
        old.entry.binary_digest.get(..16).ok_or("short binary digest")?,
        first.tree_digest.get(..16).ok_or("short tree digest")?,
    ] {
        let selector = BootstrapSelector::parse(raw)?;
        assert_eq!(reopened.resolve(&selector, None, alloc)?.entry, old.entry, "{raw}");
    }
    let version = BootstrapSelector::parse(second.version)?;
    assert_eq!(reopened.resolve(&version, None, alloc)?.entry, new.entry);
    assert!(matches!(
        reopened.resolve(&version, Some(first.target_triple), alloc),
        Err(BootstrapTagError::TagNotFound { .. })
    ));
    let shared = BootstrapSelector::parse("123456789abc")?;
    assert!(matches!(
        reopened.resolve(&shared, None, alloc),
        Err(BootstrapTagError::AmbiguousSelector { .. })
    ));
    assert_eq!(reopened.resolve(&shared, Some(first.target_triple), alloc)?.entry, old.entry);
    Ok(())
}

#[test]
fn verifies_each_executable_and_refuses_to_reuse_corrupt_blobs() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-integrity-");
    let store = BootstrapTagStore::from_user_home(base.path());
    let binary = base.join("blaze");
    let launcher = base.join("launcher");
    let shim = base.join("shim");
    fs::write(&binary, b"compiler")?;
    fs::write(&launcher, b"launcher")?;
    fs::write(&shim, b"shim")?;
    let request = PublishBootstrapRequest {
        launcher_path: Some(&launcher),
        fact_shim_path: Some(&shim),
        ..scratch(&binary)
    };
    let published = store.publish(&request, alloc)?;
    let latest = BootstrapSelector::parse("latest")?;
    let resolved = store.resolve(&latest, None, alloc)?;
    assert_eq!(published.entry, resolved.entry);
    for (path, expected) in [
        (resolved.launcher_path.as_deref().ok_or("missing launcher")?, b"launcher".as_slice()),
        (resolved.fact_shim_path.as_deref().ok_or("missing fact shim")?, b"shim".as_slice()),
        (resolved.binary_path.as_path(), b"compiler".as_slice()),
    ] {
        assert_eq!(fs::read(path)?, expected);
        let permissions = fs::metadata(path)?.permissions();
        assert_eq!(permissions.mode() & 0o777, 0o555);
        fs::set_permissions(path, fs::Permissions::from_mode(0o444))?;
        assert!(matches!(
            store.resolve(&latest, None, alloc),
            Err(BootstrapTagError::InvalidPermissions { path: found }) if found == path
        ));
        assert!(matches!(
            store.publish(&request, alloc),
            Err(BootstrapTagError::BlobConflict { path: found }) if found == path
        ));
        fs::remove_file(path)?;
        fs::write(path, b"tampered")?;
        fs::set_permissions(path, permissions.clone())?;
        assert!(matches!(
            store.resolve(&latest, None, alloc),
            Err(BootstrapTagError::DigestMismatch { .. })
        ));
        assert!(matches!(store.publish(&request, alloc), Err(BootstrapTagError::BlobConflict { .. })));
        fs::remove_file(path)?;
        fs::write(path, expected)?;
        fs::set_permissions(path, permissions)?;
    }
    fs::remove_file(resolved.binary_path)?;
    assert!(matches!(store.resolve(&latest, None, alloc), Err(BootstrapTagError::MissingBinary { .. })));
    Ok(())
}

#[test]
fn invalid_publication_leaves_registry_empty() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-empty-");
    let store = BootstrapTagStore::from_user_home(base.path());
    let binary = base.join("blaze");
    fs::write(&binary, b"compiler")?;
    let invalid = PublishBootstrapRequest { git_commit: "not-hex", ..scratch(&binary) };
    assert!(matches!(store.publish(&invalid, alloc), Err(BootstrapTagError::InvalidField { .. })));
    let placeholder = PublishBootstrapRequest { version: "0.0.0", ..scratch(&binary) };
    assert!(matches!(store.publish(&placeholder, alloc), Err(BootstrapTagError::InvalidField { field: "version" })));
    let latest = BootstrapSelector::parse("latest")?;
    assert!(matches!(store.resolve(&latest, None, alloc), Err(BootstrapTagError::EmptyRegistry)));
    for raw in ["", " ", "dev build", "dev\0", "latest\n"] {
        assert!(matches!(BootstrapSelector::parse(raw), Err(BootstrapTagError::InvalidField { .. })));
    }
    fs::write(&binary, b"")?;
    assert!(matches!(store.publish(&scratch(&binary), alloc), Err(BootstrapTagError::InvalidField { .. })));
    Ok(())
}

#[test]
fn normalizes_and_deduplicates_without_moving_latest() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-dedup-");
    let store = BootstrapTagStore::from_store_dir(base.join("store"));
    let binary = base.join("compiler");
    fs::write(&binary, b"first")?;
    let hex = "ABCD".repeat(16);
    let request = PublishBootstrapRequest {
        git_commit: &hex,
        tree_digest: &hex,
        set_latest: false,
        ..scratch(&binary)
    };
    let first = store.publish(&request, alloc)?;
    assert_eq!(first.entry.git_commit_short, "abcdabcdabcd");
    assert_eq!(first.entry.tree_digest, hex.to_ascii_lowercase());
    let later = PublishBootstrapRequest { published_at_epoch_s: 3000, ..request };
    assert_eq!(store.publish(&later, alloc)?, first);
    fs::write(&binary, b"second")?;
    let second = store.publish(&later, alloc)?;
    let (entries, latest) = store.list(alloc)?;
    assert_eq!(entries.len(), 2);
    assert_eq!(latest.as_ref(), Some(&first.entry.binary_digest));
    assert_eq!(store.resolve(&BootstrapSelector::Latest, Some(later.target_triple), alloc)?, first);
    let selector = BootstrapSelector::parse(&second.entry.binary_digest)?;
    assert_eq!(store.resolve(&selector, None, alloc)?, second);
    Ok(())
}

#[test]
fn rejects_oversized_index_before_parsing() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-size-");
    let store = BootstrapTagStore::from_blaze_dir(base.path());
    fs::create_dir_all(store.tags_root())?;
    fs::File::create(store.tags_root().join(".lock"))?;
    let limit = u64::try_from(bstd::json::Limits::SHIPPED.most_bytes)?;
    fs::File::create(store.index_path())?.set_len(limit + 1)?;
    assert!(matches!(store.list(alloc), Err(BootstrapTagError::InvalidIndex(..))));
    Ok(())
}

#[test]
fn rejects_symlink_before_creating_store_directories() -> TestResult {
    let base = TempDir::for_test("bootstrap-parent-");
    let link = base.join("link");
    symlink(base.path(), &link)?;
    assert!(matches!(
        super::create_dir_durable(&link.join("missing/store")),
        Err(BootstrapTagError::InvalidIndex(..))
    ));
    assert!(!base.join("missing").try_exists()?);
    Ok(())
}

#[test]
fn rejects_empty_or_dangling_indexes_without_overwriting_them() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-index-");
    let store = BootstrapTagStore::from_blaze_dir(base.path());
    let binary = base.join("compiler");
    fs::write(&binary, b"compiler")?;
    let latest = BootstrapSelector::parse("latest")?;
    let installed = store.publish(&scratch(&binary), alloc)?;
    let target = Some(installed.entry.target_triple.as_str());
    let index = super::Index { latest: Some("0".repeat(64)), entries: vec![installed.entry.clone()] };
    let dangling = super::index::encode(&index, alloc)?;
    for bytes in [b"".as_slice(), dangling.as_bytes()] {
        fs::write(store.index_path(), bytes)?;
        assert!(matches!(store.list(alloc), Err(BootstrapTagError::InvalidIndex(..))));
        assert!(matches!(store.resolve(&latest, None, alloc), Err(BootstrapTagError::InvalidIndex(..))));
        assert!(matches!(store.resolve(&latest, target, alloc), Err(BootstrapTagError::InvalidIndex(..))));
        assert!(matches!(store.publish(&scratch(&binary), alloc), Err(BootstrapTagError::InvalidIndex(..))));
        assert_eq!(fs::read(store.index_path())?, bytes);
    }
    let missing = super::Index { latest: None, ..index };
    fs::write(store.index_path(), super::index::encode(&missing, alloc)?.as_bytes())?;
    assert!(matches!(store.resolve(&latest, None, alloc), Err(BootstrapTagError::InvalidIndex(..))));
    assert_eq!(store.resolve(&latest, target, alloc)?, installed);
    Ok(())
}

#[test]
fn target_latest_breaks_timestamp_ties_by_publication_order() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-target-");
    let store = BootstrapTagStore::from_user_home(base.path());
    let binary = base.join("blaze");
    let mac = scratch(&binary);
    fs::write(&binary, b"first")?;
    let first = store.publish(&mac, alloc)?;
    fs::write(&binary, b"second")?;
    let second = store.publish(&mac, alloc)?;
    fs::write(&binary, b"older")?;
    let older = PublishBootstrapRequest { published_at_epoch_s: 999, ..scratch(&binary) };
    let third = store.publish(&older, alloc)?;
    fs::write(&binary, b"linux")?;
    let linux = PublishBootstrapRequest { target_triple: "x86_64-unknown-linux-gnu", ..scratch(&binary) };
    let global = store.publish(&linux, alloc)?;
    let latest = BootstrapSelector::parse("latest")?;
    assert_ne!(first, second);
    assert_ne!(third, second);
    assert_eq!(store.resolve(&latest, None, alloc)?, global);
    assert_eq!(store.resolve(&latest, Some(mac.target_triple), alloc)?, second);
    Ok(())
}

#[test]
fn registry_rejects_symlinks_even_when_their_contents_are_valid() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let base = TempDir::for_test("bootstrap-links-");
    let store = BootstrapTagStore::from_user_home(base.path());
    let binary = base.join("compiler");
    let launcher = base.join("launcher");
    let shim = base.join("shim");
    fs::write(&binary, b"compiler")?;
    fs::write(&launcher, b"launcher")?;
    fs::write(&shim, b"shim")?;
    let request = PublishBootstrapRequest {
        launcher_path: Some(&launcher),
        fact_shim_path: Some(&shim),
        ..scratch(&binary)
    };
    let published = store.publish(&request, alloc)?;
    let latest = BootstrapSelector::parse("latest")?;
    let root = store.tags_root();
    let lock = root.join(".lock");
    let index = store.index_path();
    let bytes = fs::read(&index)?;
    let moved = base.join("moved");
    for path in [
        store.store_dir().to_owned(),
        root.clone(),
        index.clone(),
        lock.clone(),
        root.join(super::BOOTSTRAP_TAGS_BLOBS),
        store.blob_dir(&published.entry.binary_digest),
        published.binary_path.clone(),
        published.launcher_path.clone().ok_or("missing launcher")?,
        published.fact_shim_path.clone().ok_or("missing fact shim")?,
    ] {
        fs::rename(&path, &moved)?;
        symlink(&moved, &path)?;
        if path == store.store_dir() || path == root || path == index || path == lock
            || path == root.join(super::BOOTSTRAP_TAGS_BLOBS)
        {
            assert!(store.list(alloc).is_err(), "listed through {path:?}");
        }
        assert!(store.resolve(&latest, None, alloc).is_err(), "resolved through {path:?}");
        assert!(store.publish(&request, alloc).is_err(), "published through {path:?}");
        assert_eq!(fs::read_link(&path)?, moved);
        assert_eq!(fs::read(&index)?, bytes);
        fs::remove_file(&path)?;
        fs::rename(&moved, &path)?;
        assert_eq!(store.resolve(&latest, None, alloc)?, published);
    }
    fs::remove_file(&lock)?;
    assert!(matches!(store.list(alloc), Err(BootstrapTagError::InvalidIndex(..))));
    assert!(matches!(store.resolve(&latest, None, alloc), Err(BootstrapTagError::InvalidIndex(..))));
    assert!(!lock.try_exists()?);
    Ok(())
}
