//! What the tempo examples share: the module store read through identities, a package's
//! folder, a checkout's `.rs` files and a file's package.

use std::io;
use std::path::{Path, PathBuf};

use blaze_build_script::guarded::GuardedString;
use blaze_proc_macro::{
    module::{CrateId, LockedPackages, ModuleRecord, Source, package_files_digest_in, read_module},
    record::DirStore,
    sandbox::{Files, Package},
};

/// The expansion records under the folder `store`, reusing the entry's `fs_root` capability.
pub fn expansion_records(fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>, store: &Path) -> io::Result<DirStore> {
    let absolute = std::path::absolute(store)?;
    let path = absolute.to_str().ok_or_else(|| io::Error::other("non-UTF-8 expansion store"))?;
    DirStore::expansions_under(fs_root, path).map_err(|e| io::Error::other(e.to_string()))
}

/// Typed error returned from example entry points so failures exit non-zero cleanly without
/// ambient `eprintln!` or `process::exit`.
pub struct RunError(pub GuardedString<'static>);

impl RunError {
    pub fn new(alloc: blaze_own::Alloc<'static>, args: core::fmt::Arguments<'_>) -> Self {
        let mut out = GuardedString::new_in(alloc);
        blaze_own::text::format_into(&mut out, args);
        Self(out)
    }
}

impl core::fmt::Debug for RunError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.0.as_str())
    }
}

/// The modules in the store, read through their identities: a key the crate computes
/// differently from the builder's reads as missing.
pub fn modules(
    store: &Path,
    checkout: &Path,
    locked: &LockedPackages<'_, '_>,
    alloc: blaze_own::Alloc<'static>,
) -> Result<Vec<ModuleRecord>, RunError> {
    let mut out = Vec::new();
    let root = store.join("proc-macro/modules");
    let failed = |e: io::Error| RunError::new(alloc, format_args!("{}: {e}", root.display()));
    let mut dirs = std::fs::read_dir(&root).map_err(failed)?
        .map(|entry| entry.map(|it| it.path()))
        .collect::<io::Result<Vec<_>>>().map_err(failed)?;
    dirs.sort();
    for dir in dirs {
        let identity = std::fs::read_to_string(dir.join("identity"))
            .map_err(|e| RunError::new(alloc, format_args!("identity in {}: {e}", dir.display())))?;
        let field = |name: &str| identity.lines().find_map(|line| line.strip_prefix(name).and_then(|it| it.strip_prefix(' '))).unwrap_or("").to_owned();
        let (name, version, checksum, git, files, features) =
            (field("name"), field("version"), field("checksum"), field("git"), field("files"), field("features"));
        let features: Vec<&str> = features.split(',').filter(|it| !it.is_empty()).collect();
        // A path package's digest is computed here from the checkout as it is, never taken from
        // the identity: an edit to the macro crate reads as a missing module.
        let digest;
        let source = if !files.is_empty() {
            let dir = package_dir(checkout, &name)
                .map_err(|e| RunError::new(alloc, format_args!("package {name}: {e}")))?;
            digest = package_files_digest_in(&dir, alloc)
                .map_err(|e| RunError::new(alloc, format_args!("the path package's files: {e}")))?;
            Source::Path { files_sha256: digest.as_str() }
        } else if !git.is_empty() {
            let (commit, path) = git.split_once(' ')
                .ok_or_else(|| RunError::new(alloc, format_args!("invalid git identity in {}", dir.display())))?;
            Source::Git { commit, path }
        } else {
            Source::Registry { checksum: &checksum }
        };
        let deps = locked.closure(&name, &version)
            .map_err(|e| RunError::new(alloc, format_args!("closure of {name} {version}: {e}")))?;
        let id = CrateId { name: &name, version: &version, source, deps: &deps, features: &features, compiler: "" };
        match read_module(store, &id) {
            // The identity of a record an older builder keyed otherwise now names another
            // folder of the store (visited in its own turn): this one is no module of today's.
            Ok(module) if Some(module.key.as_str()) != dir.file_name().and_then(|it| it.to_str()) => {
                println!("module {}: its identity is keyed {} today: skipped", dir.display(), module.key);
            }
            Ok(module) => out.push(module),
            Err(error) => println!("module {}: {error}", dir.display()),
        }
    }
    Ok(out)
}

/// The folder of the package named `name` in the checkout: the one whose `Cargo.toml` says
/// `name = "<name>"` in its `[package]`.
pub fn package_dir(checkout: &Path, name: &str) -> io::Result<PathBuf> {
    let wanted = format!("name = {name:?}");
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![checkout.to_owned()];
    while let Some(dir) = stack.pop() {
        if !visited.insert(std::fs::canonicalize(&dir)?) {
            continue;
        }
        for entry in std::fs::read_dir(&dir)? {
            let entry = entry?;
            let path = entry.path();
            let kind = std::fs::metadata(&path)?;
            let base = entry.file_name();
            if kind.is_dir() {
                if base != "target" && base != ".git" {
                    stack.push(path);
                }
            } else if kind.is_file() && base == "Cargo.toml" {
                let text = std::fs::read_to_string(&path)?;
                let mut package = false;
                for line in text.lines().map(str::trim) {
                    if line.starts_with('[') {
                        package = line == "[package]";
                    } else if package && line == wanted {
                        return Ok(dir);
                    }
                }
            }
        }
    }
    Err(io::Error::new(io::ErrorKind::NotFound, format!("package {name} under {}", checkout.display())))
}

/// Every `.rs` file under `root`, sorted, excluding `target` and `.git`.
pub fn sources(root: &Path) -> io::Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    // Keep sibling aliases as distinct source paths, pruning only links back to ancestors.
    let mut ancestors = Vec::new();
    let mut stack = vec![(root.to_owned(), 0usize)];
    while let Some((dir, depth)) = stack.pop() {
        ancestors.truncate(depth);
        let canonical = std::fs::canonicalize(&dir)?;
        if ancestors.contains(&canonical) {
            continue;
        }
        ancestors.push(canonical);
        for entry in std::fs::read_dir(&dir)? {
            let entry = entry?;
            let path = entry.path();
            let kind = std::fs::metadata(&path)?;
            let name = entry.file_name();
            if kind.is_dir() {
                if name != "target" && name != ".git" {
                    stack.push((path, ancestors.len()));
                }
            } else if kind.is_file() && path.extension().is_some_and(|it| it == "rs") {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The package of `file`: its nearest manifest's folder, from the checkout's root, and the
/// variables cargo gives its crate.
pub fn package_of(root: &Path, file: &Path) -> io::Result<Package> {
    let mut dir = file.parent();
    while let Some(at) = dir {
        if at.join("Cargo.toml").try_exists()? || at == root {
            break;
        }
        dir = at.parent();
    }
    let dir = dir.unwrap_or(root);
    let folder = dir.strip_prefix(root).map_err(io::Error::other)?
        .to_str().ok_or_else(|| io::Error::other("non-UTF-8 package path"))?;
    let manifest = std::fs::read_to_string(dir.join("Cargo.toml"))?;
    let name = manifest
        .lines()
        .find_map(|line| line.trim().strip_prefix("name").map(|it| it.trim().trim_start_matches('=').trim().trim_matches('"').to_owned()))
        .unwrap_or_default();
    // A member (D96 (3)): its workspace served at `/workspace`, the member at its dir in it;
    // the path variable is the row's (src/sandbox/seen_env.rs).
    let files = Files::Member {
        workspace: root.to_path_buf(),
        root: blaze_proc_macro::script_sandbox::ScriptRoot::member(folder)
            .map_err(|e| io::Error::other(format!("{}: {e}", dir.display())))?,
    };
    let mut env = vec![
        ("CARGO_MANIFEST_DIR".to_owned(), files.seen().to_string()),
        ("CARGO_PKG_NAME".to_owned(), name.clone()),
        ("CARGO_CRATE_NAME".to_owned(), name.replace('-', "_")),
    ];
    // The `[package]` keys cargo passes as `CARGO_PKG_*`, a `.workspace = true` one taken from
    // the root's `[workspace.package]`.
    let root_manifest = std::fs::read_to_string(root.join("Cargo.toml"))?;
    let table = |text: &str, header: &str, key: &str| -> Option<String> {
        let body = text.split(&format!("\n{header}\n")).nth(1).or_else(|| text.strip_prefix(&format!("{header}\n")))?;
        let body = body.split("\n[").next()?;
        body.lines().find_map(|line| {
            let (k, v) = line.split_once('=')?;
            (k.trim() == key).then(|| v.trim().to_owned())
        })
    };
    for (key, var) in [
        ("version", "CARGO_PKG_VERSION"),
        ("authors", "CARGO_PKG_AUTHORS"),
        ("description", "CARGO_PKG_DESCRIPTION"),
        ("homepage", "CARGO_PKG_HOMEPAGE"),
        ("repository", "CARGO_PKG_REPOSITORY"),
        ("license", "CARGO_PKG_LICENSE"),
        ("rust-version", "CARGO_PKG_RUST_VERSION"),
    ] {
        let own = table(&manifest, "[package]", key);
        let inherited = table(&manifest, "[package]", &format!("{key}.workspace")).is_some();
        let raw = if inherited { table(&root_manifest, "[workspace.package]", key) } else { own };
        let value = match raw {
            // `authors` is a list: cargo joins it with `:`.
            Some(list) if list.starts_with('[') => {
                list.trim_matches(|c| c == '[' || c == ']').split(',').map(|it| it.trim().trim_matches('"')).filter(|it| !it.is_empty()).collect::<Vec<_>>().join(":")
            }
            Some(text) => text.trim_matches('"').to_owned(),
            None => String::new(),
        };
        env.push((var.to_owned(), value));
    }
    let env = blaze_proc_macro::package_env::PackageEnv::set_only(env)
        .map_err(|e| io::Error::other(format!("the variables of `{folder}`: {e}")))?;
    Package::new(files, env).map_err(|e| io::Error::other(format!("{}: {e}", dir.display())))
}
