//! The files a proc macro called in a crate is shown: the one home of "a crate's sandbox files
//! from its place", for every caller (blaze-world's `names` example, blaze-real's `names_load`,
//! and the command line's expansion task once it runs proc macros).
//!
//! THE RULE: a macro called in crate C sees C's own package directory and manifest where C's
//! `CARGO_MANIFEST_DIR` names it, whoever C is: a registry package at the sandbox's one stable
//! path ([`blaze_proc_macro::sandbox::PACKAGE`], `/package`), alone; a git package in its
//! repository at `/repo/<dir>` (D230: the commit's record whole, as Cargo's checkout and the
//! package's build script see it); a workspace member at `/workspace/<dir>`. Never the
//! workspace's root as a dependency's package.
//!
//! Why it matters: cargo documents `CARGO_MANIFEST_DIR` as "The directory containing the
//! manifest of your package". proc-macro-crate's `crate_name` (jsonrpsee's `#[rpc(server)]`,
//! through `find_jsonrpsee_crate`) reads `$CARGO_MANIFEST_DIR/Cargo.toml` and looks only in its
//! `[dependencies]` tables. Shown a virtual workspace root's manifest (tempo's: `[workspace]`
//! only), the lookup fails, the macro emits `compile_error!`, and `EthApiServer` (with reth's
//! other `*ApiServer` traits) is never made: census 13's 87 `ItemKey(e97737e3dcaa)` lines.

use std::path::Path;
use std::string::{String, ToString};
use std::sync::Arc;
use std::vec::Vec;

use blaze_fetch::{FileBytes, PackView};
use blaze_proc_macro::sandbox::{Files, ListedBytes, ScriptRoot};

/// Where one crate's package is, as the caller already knows it from loading the crate's own
/// files (the same place its sources are read from).
#[derive(Clone, Copy)]
pub enum PackageAt<'a> {
    /// A workspace member: its folder on disk (the folder holding its `Cargo.toml`).
    Disk(&'a Path),
    /// A fetched package: its fetch record, and the package's folder inside it (`""` for a
    /// registry crate, whose record is its package; a git package's folder in its commit).
    /// The folder may be written with or without a trailing `/`.
    Pack { view: PackView<'static>, dir: &'a str, alloc: blaze_own::SharedAlloc<'static> },
    /// A toolchain crate (core, alloc, std, proc_macro): it calls no proc macro of a package,
    /// so it is shown no files.
    Toolchain,
}

/// The sandbox files of the package at `at`: a member's own folder, a fetched package's files
/// read in place from ITS fetch record (by their path from the package's folder, in the
/// record's order, which is sorted by path with each path once: blaze-fetch's pack form, so
/// stripping one common folder keeps both), a toolchain crate's none.
///
/// The rule this function is the home of: a macro called in crate C sees C's own package
/// directory and manifest where its `CARGO_MANIFEST_DIR` names it (a git package's record is
/// listed whole, by path from the repository's root, as [`Files::Repo`]).
///
/// A file of the package's record that cannot be read from it fails the listing, naming the
/// file ([`SandboxFilesError`]); it is never left out of what the macro is shown (a macro
/// reading it would see it absent).
pub fn sandbox_files(at: PackageAt<'_>) -> Result<Files, SandboxFilesError> {
    match at {
        PackageAt::Disk(dir) => Ok(Files::Folder(dir.to_path_buf())),
        PackageAt::Pack { view, dir, alloc } => {
            let dir = if dir == "/" { dir } else { dir.strip_suffix('/').unwrap_or(dir) };
            let root = ScriptRoot::git(dir).map_err(|error| SandboxFilesError::RepoDir { dir: error.dir.to_string() })?;
            // A git package sees its repository (D230): the record whole, by path from its root.
            let git = view.kind() == blaze_fetch::pack::Kind::Git;
            let mut prefix = String::with_capacity(dir.len() + 1);
            if !git && !dir.is_empty() {
                prefix.push_str(dir);
                prefix.push('/');
            }
            let mut listed: Vec<(String, ListedBytes)> = Vec::new();
            for entry in view.entries() {
                let Some(rel) = entry.path.strip_prefix(prefix.as_str()) else { continue };
                let bytes = if entry.mode == blaze_fetch::Mode::Submodule {
                    match entry.submodule_commit() {
                        Some(commit) => ListedBytes::Submodule(commit),
                        None => return Err(SandboxFilesError::SubmoduleCommit { path: entry.path.to_string() }),
                    }
                } else {
                    match entry.read_in(alloc) {
                        Ok(FileBytes::Borrowed(s)) => ListedBytes::Static(s),
                        Ok(FileBytes::Owned(v)) => ListedBytes::Owned(v),
                        Err(why) => return Err(SandboxFilesError::Unread { path: entry.path.to_string(), why }),
                    }
                };
                listed.push((rel.to_string(), bytes));
            }
            if git {
                return Ok(Files::Repo { files: Arc::from(listed), root });
            }
            Ok(Files::Listed(Arc::from(listed)))
        }
        PackageAt::Toolchain => Ok(Files::Listed(Arc::from(Vec::new()))),
    }
}

/// Why a fetched package's sandbox files could not be listed: each names the file by its path
/// in the package's fetch record.
#[derive(Debug)]
pub enum SandboxFilesError {
    /// The file's bytes could not be read from the record (a compressed file that does not
    /// inflate, the allocator refused): `why` is the pack's refusal.
    Unread { path: String, why: blaze_fetch::PackRefused },
    /// A submodule entry whose stored commit is not 20 bytes: the record's writer's bug.
    SubmoduleCommit { path: String },
    /// A git package's folder in its commit is not a plain path under the repository, so it
    /// cannot be served at `/repo/<dir>` (D230).
    RepoDir { dir: String },
}

impl core::fmt::Display for SandboxFilesError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SandboxFilesError::Unread { path, why } => {
                write!(f, "the package file `{path}` could not be read from its fetch record ({why:?}), so the macro's files cannot be listed")
            }
            SandboxFilesError::SubmoduleCommit { path } => {
                write!(f, "the submodule `{path}` in the package's fetch record holds no 20-byte commit")
            }
            SandboxFilesError::RepoDir { dir } => {
                write!(f, "the git package's folder `{dir}` is not a plain path under its repository (no `.`, `..`, `\\`, leading or trailing `/`), so it cannot be served at /repo/<dir> (D230)")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    //! A dependency crate and a member crate each get their own directory and manifest. The
    //! oracle (`shown_manifest`) reads `Cargo.toml` from what a macro would be shown, as
    //! proc-macro-crate reads `$CARGO_MANIFEST_DIR/Cargo.toml`; a planted copy of the old
    //! `names_load::procs_of` mapping (every crate that is not a member shown the workspace's
    //! root) must fail it.
    //!
    //! Expected line (`cargo test -p blaze-world --features procs --lib procs::files`):
    //! `test procs::files::tests::each_crate_is_shown_its_own_package ... ok`

    use std::path::{Path, PathBuf};
    use std::string::{String, ToString};
    use std::vec::Vec;
    use std::{format, vec};

    use blaze_fetch::PackView;
    use blaze_proc_macro::sandbox::Files;

    use super::{PackageAt, sandbox_files};
    use crate::fixture::pack;

    /// A git commit's record (kind `Git`) of `files`, under a made-up commit.
    fn git_record(files: &[(&str, &str)]) -> Vec<u8> {
        use blaze_fetch::pack::{Builder, Kind, Limits};
        let limits = Limits { most_files: 64, most_bytes: 1 << 20, most_path: 256 };
        let total: u64 = files.iter().map(|(_, text)| match u64::try_from(text.len()) {
            Ok(len) => len,
            Err(err) => panic!("fixture length: {err:?}"),
        }).sum();
        let mut digest = [0u8; 32];
        digest[..20].copy_from_slice(&[0x95; 20]);
        let mut builder = match Builder::new(Kind::Git, digest, limits, total, blaze_own::testing::heap().alloc()) {
            Ok(builder) => builder,
            Err(err) => panic!("a builder: {err:?}"),
        };
        for (path, text) in files {
            if let Err(err) = builder.file(path, blaze_fetch::Mode::File, text.as_bytes()) {
                panic!("a row: {err:?}");
            }
        }
        match builder.finish() {
            Ok(record) => record.as_slice().to_vec(),
            Err(err) => panic!("a record: {err:?}"),
        }
    }

    /// tempo's root manifest's shape: a virtual workspace, jsonrpsee only in
    /// `[workspace.dependencies]`.
    const ROOT_MANIFEST: &str = "[workspace]\nmembers = [\"crates/node\"]\n\n[workspace.dependencies]\njsonrpsee = \"0.26\"\n";
    /// reth-rpc-eth-api's manifest's shape: jsonrpsee in its own `[dependencies]`.
    const DEP_MANIFEST: &str = "[package]\nname = \"reth-rpc-eth-api\"\n\n[dependencies]\njsonrpsee = { version = \"0.26\", features = [\"server\", \"macros\"] }\n";
    /// A sibling package in the same git commit: never shown to the dependency's macros.
    const SIBLING_MANIFEST: &str = "[package]\nname = \"reth-rpc-api\"\n";

    /// What the macro sees as `$CARGO_MANIFEST_DIR/Cargo.toml`: a listed record's file, or a
    /// folder's (read from disk only to compare paths here: the test names the folder).
    enum Shown {
        Listed(Option<Vec<u8>>),
        Folder(PathBuf),
    }

    fn shown_manifest(files: &Files) -> Shown {
        match files {
            Files::Listed(files) => Shown::Listed(
                files.binary_search_by(|(path, _)| path.as_str().cmp("Cargo.toml")).ok().map(|at| files[at].1.to_vec()),
            ),
            Files::Folder(dir) => Shown::Folder(dir.clone()),
            // D96 (3): a member's manifest is at its dir in its workspace.
            Files::Member { workspace, root } => Shown::Folder(workspace.join(root.seen().folder())),
            // D230: a git package's manifest is at its dir in its repository.
            Files::Repo { files, root } => {
                let folder = root.seen().folder();
                let manifest = if folder.is_empty() { String::from("Cargo.toml") } else { format!("{folder}/Cargo.toml") };
                Shown::Listed(files.binary_search_by(|(path, _)| path.as_str().cmp(manifest.as_str())).ok().map(|at| files[at].1.to_vec()))
            }
        }
    }

    /// The old mapping, planted: a member's folder, else the workspace's root (`root.join("")`).
    fn planted(at: PackageAt<'_>, root: &Path) -> Files {
        match at {
            PackageAt::Disk(dir) => Files::Folder(dir.to_path_buf()),
            PackageAt::Pack { .. } | PackageAt::Toolchain => Files::Folder(root.join("")),
        }
    }

    /// Whether `files` show the package its caller named: the member's own folder, or the
    /// dependency's own manifest and nothing of its sibling.
    fn own_package(files: &Files, want: &Want<'_>) -> Result<(), String> {
        match (shown_manifest(files), want) {
            (Shown::Folder(dir), Want::Folder(member)) if dir == *member => Ok(()),
            (Shown::Listed(Some(bytes)), Want::Manifest(text)) if bytes == text.as_bytes() => {
                let Files::Listed(listed) = files else { return Err(String::from("not a listing")) };
                match listed.iter().find(|(path, _)| path.contains("rpc-api") || path.starts_with("crates/")) {
                    Some((path, _)) => Err(format!("a file of another package is shown: {path}")),
                    None => Ok(()),
                }
            }
            (Shown::Folder(dir), _) => Err(format!("shown the folder {}", dir.display())),
            (Shown::Listed(Some(bytes)), _) => Err(format!("shown another manifest: {}", String::from_utf8_lossy(&bytes))),
            (Shown::Listed(None), _) => Err(String::from("shown no Cargo.toml")),
        }
    }

    enum Want<'a> {
        Folder(&'a Path),
        Manifest(&'a str),
    }

    /// Cargo's book, "Environment variables Cargo sets for crates": `CARGO_MANIFEST_DIR` is
    /// "The directory containing the manifest of your package". A tree record (kind `Tree`)
    /// holding several packages: the one asked for is shown alone, its folder written either
    /// way. A git commit's record (kind `Git`) is shown whole at `/repo` with the package at its
    /// dir (D230), the last block.
    #[test]
    fn each_crate_is_shown_its_own_package() {
        let root = PathBuf::from("/checkout/tempo");
        let member = root.join("crates/node");
        let git = pack(&[
            ("Cargo.toml", ROOT_MANIFEST),
            ("crates/rpc/rpc-api/Cargo.toml", SIBLING_MANIFEST),
            ("crates/rpc/rpc-api/src/lib.rs", "pub trait Web3Api {}"),
            ("crates/rpc/rpc-eth-api/Cargo.toml", DEP_MANIFEST),
            ("crates/rpc/rpc-eth-api/src/core.rs", "pub trait EthApi {}"),
            ("crates/rpc/rpc-eth-api/src/lib.rs", "mod core;"),
        ], blaze_own::testing::heap().alloc());
        let git: &'static [u8] = std::boxed::Box::leak(git.into_boxed_slice());
        let git = match PackView::open_verified(git) {
            Ok(view) => view,
            Err(err) => panic!("a pack: {err:?}"),
        };
        let registry = pack(&[("Cargo.toml", DEP_MANIFEST), ("src/lib.rs", "")], blaze_own::testing::heap().alloc());
        let registry: &'static [u8] = std::boxed::Box::leak(registry.into_boxed_slice());
        let registry = match PackView::open_verified(registry) {
            Ok(view) => view,
            Err(err) => panic!("a pack: {err:?}"),
        };

        let alloc = blaze_own::testing::heap().shared();
        let cases: Vec<(&str, PackageAt<'_>, Want<'_>)> = vec![
            ("member", PackageAt::Disk(&member), Want::Folder(&member)),
            ("a package of a tree record", PackageAt::Pack { view: git, dir: "crates/rpc/rpc-eth-api", alloc }, Want::Manifest(DEP_MANIFEST)),
            ("a package of a tree record, folder with `/`", PackageAt::Pack { view: git, dir: "crates/rpc/rpc-eth-api/", alloc }, Want::Manifest(DEP_MANIFEST)),
            ("registry dependency", PackageAt::Pack { view: registry, dir: "", alloc }, Want::Manifest(DEP_MANIFEST)),
        ];
        for (what, at, want) in &cases {
            let listing = match sandbox_files(*at) {
                Ok(listing) => listing,
                Err(err) => panic!("a listing: {err:?}"),
            };
            if let Err(why) = own_package(&listing, want) {
                panic!("{what}: {why}");
            }
        }
        // The tree record's package listing is its own files, by path from its folder, in order.
        let Ok(Files::Listed(listed)) = sandbox_files(cases[1].1) else { panic!("a tree record's package is not a listing") };
        let paths: Vec<&str> = listed.iter().map(|(path, _)| path.as_str()).collect();
        assert_eq!(paths, ["Cargo.toml", "src/core.rs", "src/lib.rs"]);
        // A toolchain crate is shown nothing.
        let Ok(Files::Listed(none)) = sandbox_files(PackageAt::Toolchain) else { panic!("a toolchain crate is not a listing") };
        assert!(none.is_empty(), "a toolchain crate is shown {} files", none.len());

        // D230: a git commit's record (kind `Git`) is its repository whole, served at `/repo`
        // with the package at its dir: the root its crate's `CARGO_MANIFEST_DIR` names
        // (blaze-scope `fetched_seen`), so the sandbox's row check accepts the crate's value
        // and refuses `/package` (CONTROL: before D230 the git record was cut to its package
        // at `/package`, and the crate's `/repo/<dir>` was refused by `Package::new`).
        let repo = git_record(&[
            ("Cargo.toml", ROOT_MANIFEST),
            ("crates/rpc/rpc-api/Cargo.toml", SIBLING_MANIFEST),
            ("crates/rpc/rpc-eth-api/Cargo.toml", DEP_MANIFEST),
            ("crates/rpc/rpc-eth-api/src/lib.rs", "mod core;"),
        ]);
        let repo = match PackView::open(std::boxed::Box::leak(repo.into_boxed_slice())) {
            Ok(view) => view,
            Err(err) => panic!("a git record: {err:?}"),
        };
        for dir in ["/", "/crates", "crates//", "crates/../rpc"] {
            assert!(matches!(sandbox_files(PackageAt::Pack { view: repo, dir, alloc }), Err(super::SandboxFilesError::RepoDir { .. })));
        }
        let served = match sandbox_files(PackageAt::Pack { view: repo, dir: "crates/rpc/rpc-eth-api/", alloc }) {
            Ok(files) => files,
            Err(err) => panic!("a git listing: {err:?}"),
        };
        // `repo_root`, not `root`: the planted control below takes the workspace's `root`.
        let Files::Repo { files, root: repo_root } = &served else { panic!("a git package is not served as its repository: {served:?}") };
        assert_eq!(repo_root.seen().to_string(), "/repo/crates/rpc/rpc-eth-api");
        let paths: Vec<&str> = files.iter().map(|(path, _)| path.as_str()).collect();
        assert_eq!(paths, ["Cargo.toml", "crates/rpc/rpc-api/Cargo.toml", "crates/rpc/rpc-eth-api/Cargo.toml", "crates/rpc/rpc-eth-api/src/lib.rs"]);
        assert!(matches!(shown_manifest(&served), Shown::Listed(Some(bytes)) if bytes == DEP_MANIFEST.as_bytes()), "the package's own manifest at its dir");
        let env_of = |dir: &str| {
            let set = vec![(String::from("CARGO_MANIFEST_DIR"), String::from(dir))];
            match blaze_proc_macro::package_env::PackageEnv::new(set, Vec::new(), Vec::new()) {
                Ok(env) => env,
                Err(err) => panic!("an environment: {err:?}"),
            }
        };
        assert!(blaze_proc_macro::sandbox::Package::new(served.clone(), env_of("/repo/crates/rpc/rpc-eth-api")).is_ok(), "the crate's root is the row's");
        assert!(blaze_proc_macro::sandbox::Package::new(served, env_of("/package")).is_err(), "CONTROL: `/package` is not where a git package is served");

        // The planted bug: every crate that is not a member shown the workspace's root. The
        // member still passes; each dependency must fail.
        for (what, at, want) in &cases {
            let caught = own_package(&planted(*at, &root), want).is_err();
            match want {
                Want::Folder(_) => assert!(!caught, "{what}: the planted mapping keeps members right"),
                Want::Manifest(_) => assert!(caught, "{what}: the planted root-for-every-dependency mapping was not caught"),
            }
        }
    }
}
