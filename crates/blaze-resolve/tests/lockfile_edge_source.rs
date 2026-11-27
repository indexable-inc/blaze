//! A lock file's dependency edge whose source is no source cargo can name is the error cargo
//! gives (its `EncodablePackageId` parses the source as the file is read), never an edge left
//! out, which would resolve the dependency as if it were not locked.

use blaze_resolve::lockfile::{self, PathDeps};

const LOCK: &str = r#"
[[package]]
name = "foo"
version = "0.0.1"
source = "registry+https://github.com/rust-lang/crates.io-index"
dependencies = [
 "bar 0.1.0 (registry+mailto:nobody)",
]

[[package]]
name = "bar"
version = "0.1.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
"#;

/// `registry+mailto:nobody` is a URL (the lock file's parse keeps it) that names no source
/// (`SourceId::from_url` refuses a URL that cannot be a base). Removing the `?` on
/// `SourceId::from_url` in `lookup_id` (lockfile.rs, the `.ok()?` it replaced) makes the read
/// succeed with `foo`'s edge to `bar` dropped, and this test fail.
#[test]
fn an_edge_with_an_unnamable_source_is_an_error() {
    let toml = lockfile::parse(LOCK).expect("the lock file parses: its sources are URLs");
    let read = lockfile::into_resolve(toml, LOCK, &PathDeps::default());
    assert!(read.is_err(), "an edge whose source names no source was read as no edge");
}
