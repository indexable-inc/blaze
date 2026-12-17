//! A git dependency's build script sees its repository (decision D230,
//! docs/plan/design/git-dep-root.md): the repository is served at `/repo`, the package at
//! `/repo/<dir>`, so `CARGO_MANIFEST_DIR/../..` reads a file of the repository (flecs-c's
//! `../../vendor/flecs/distr/flecs.c`, a submodule's file), as Cargo's checkout allows, while a
//! path that leaves the repository is refused by name. And [`fetched_tree`], the one mount plan
//! of a fetched package: a git commit's record whole, each gitlink filled from the record of its
//! own commit, never from another's, and never an empty folder in place of a missing one.

use crate::TestValue;
use std::sync::Arc;

use blaze_build_script::key::{CMode, RunLimits};
use blaze_fetch::pack::{Builder, Kind, Limits, Mode, PackView};
use blaze_ids::ContentId;
use crate::vfs::{Errno, Open, ROOT_FD, System};

use super::{FetchedTreeError, Populated, Script, ScriptRoot, ScriptSandbox, Tree, fetched_tree, mem_tree};
use crate::script_sandbox::dep_mount::DepViews;

const OUT: &str = "/target/debug/build/flecs-c-0000000000000000/out";
const FLECS_C: &[u8] = b"/* flecs.c */";
const SECRET: &[u8] = b"the host's secret";
const READ: Open = Open { dirflags: 0, oflags: 0, rights_base: 1 << 1, rights_inheriting: 0, fdflags: 0 };

/// flecs-opinionated at a commit, as one record holds it with its submodule filled.
fn repo_files() -> Vec<(&'static str, &'static [u8])> {
    vec![
        ("Cargo.toml", b"[workspace]\n".as_slice()),
        ("crates/flecs-c/Cargo.toml", b"[package]\nname = \"flecs-c\"\n".as_slice()),
        ("crates/flecs-c/build.rs", b"fn main() {}\n".as_slice()),
        ("crates/flecs-c/csrc/glue.c", b"/* glue */".as_slice()),
        ("vendor/flecs/distr/flecs.c", FLECS_C),
        // A link of the repository whose target leaves it: a fetched record keeps a link's
        // target as its bytes, served as a file, never followed.
        ("vendor/escape", b"../../../etc".as_slice()),
    ]
}

fn sandbox(tree: Tree, root: ScriptRoot) -> ScriptSandbox {
    ScriptSandbox::new(Arc::new(Script {
        package: "flecs-c 0.1.0".to_owned(),
        tree,
        root,
        env: vec![("OUT_DIR".to_owned(), OUT.to_owned())],
        target: "aarch64-apple-darwin".to_owned(),
        host: "aarch64-apple-darwin".to_owned(),
        c_mode: CMode::Deferred,
        limits: RunLimits::STANDARD,
        table: Arc::new(Vec::new()),
        probes: None,
        c_probes: None,
        spawner: None,
        step: ContentId::default(),
        spawn_setting: Arc::new(crate::spawn_route::SpawnSetting::off()),
        deps: Arc::new(DepViews::none()),
    }))
}

/// The bytes of `path`, its errno, or the sandbox's words when it stopped the script.
fn read(sandbox: &mut ScriptSandbox, path: &str) -> Result<Result<Vec<u8>, Errno>, String> {
    let fd = match sandbox.open(ROOT_FD, path.as_bytes(), READ) {
        Ok(Ok(fd)) => fd,
        Ok(Err(errno)) => return Ok(Err(errno)),
        Err(stop) => return Err(stop.0),
    };
    let mut buf = vec![0u8; 256];
    match sandbox.read(fd, &mut buf) {
        Ok(Ok(n)) => {
            buf.truncate(n);
            Ok(Ok(buf))
        }
        Ok(Err(errno)) => Ok(Err(errno)),
        Err(stop) => Err(stop.0),
    }
}

/// flecs-c's read, `CARGO_MANIFEST_DIR/../../vendor/flecs/distr/flecs.c`: served from the
/// repository under the git root, listed in the run's reads by its path from the repository
/// (virtual: nothing of the machine). CONTROL (rule 23): the plan before D230, the package's
/// files alone at `/package`, stops the same read with today's words ("climbs above the
/// root"): remove the git root and the effect goes. Prints nothing; passes.
#[test]
fn a_git_dependency_s_script_reads_its_repository_above_its_package() {
    let root = ScriptRoot::git("crates/flecs-c").required("a plain dir");
    let manifest_dir = root.seen().to_string();
    assert_eq!(manifest_dir, "/repo/crates/flecs-c");
    let mut git = sandbox(mem_tree(repo_files(), "", None), root);
    let written = format!("{manifest_dir}/../../vendor/flecs/distr/flecs.c");
    assert_eq!(read(&mut git, &written), Ok(Ok(FLECS_C.to_vec())));
    assert_eq!(read(&mut git, &format!("{manifest_dir}/csrc/glue.c")), Ok(Ok(b"/* glue */".to_vec())));
    assert!(git.reads.iter().any(|read| read.subject == "file:vendor/flecs/distr/flecs.c" && read.digest.is_some()), "the read is in the run's reads by its path from the repository");
    assert!(git.reads.iter().all(|read| !read.subject.contains("/repo") && !read.subject.contains("/Users")), "a read names no mount and no host path");

    let mut before = sandbox(mem_tree(repo_files(), "crates/flecs-c", None), ScriptRoot::package());
    let stopped = read(&mut before, "/package/../../vendor/flecs/distr/flecs.c").expect_err("the package alone has no repository above it");
    assert!(stopped.contains("climbs above the root"), "{stopped}");
}

/// What a git dependency's script may not reach: a path that climbs out of the repository
/// (refused by name, either as above `/` or as outside `/repo` and `OUT_DIR`), an absolute
/// host path, the `/package` mount (a git dependency has none), and a link whose target leaves
/// the repository (its target is never followed: nothing under it exists). Each control reads
/// a file that IS there for the host (`/etc/passwd`'s place), so a pass is not an empty tree's.
/// Prints nothing; passes.
#[test]
fn a_git_dependency_s_script_is_refused_what_leaves_its_repository() {
    let mut files = repo_files();
    // Were the sandbox to serve the tree's root for a path out of `/repo`, this would answer.
    files.push(("etc/passwd", SECRET));
    let root = ScriptRoot::git("crates/flecs-c").required("a plain dir");
    let mut git = sandbox(mem_tree(files, "", None), root);
    for (path, words) in [
        ("/repo/crates/flecs-c/../../../etc/passwd", "outside /repo and OUT_DIR"),
        ("/repo/../../etc/passwd", "climbs above the root"),
        ("/repo/C:dir/../Cargo.toml", "forbidden character"),
        ("/repo/dir\\file", "forbidden character"),
        ("/repo/dir\0file", "forbidden character"),
        ("/repo/dir\nfile", "forbidden character"),
        ("/Users/someone/.ssh/id_ed25519", "outside /repo and OUT_DIR"),
        ("/etc/passwd", "outside /repo and OUT_DIR"),
        ("/package/build.rs", "outside /repo and OUT_DIR"),
    ] {
        let stopped = read(&mut git, path).expect_err(path);
        assert!(stopped.contains(words), "{path}: {stopped}");
    }
    let mut git = sandbox(mem_tree(repo_files(), "", None), ScriptRoot::git("crates/flecs-c").required("a plain dir"));
    assert_eq!(read(&mut git, "/repo/vendor/escape/passwd"), Ok(Err(Errno::NOENT)), "a link out is not followed");
    assert_eq!(read(&mut git, "/repo/etc/passwd"), Ok(Err(Errno::NOENT)));
}

/// A record of `kind` for `source` (a commit's id, then twelve zeros) with `files`, gitlinks
/// given as `Mode::Submodule` rows of their commit's 20 bytes.
fn record(source: [u8; 20], files: &[(&str, Mode, &[u8])]) -> Vec<u8> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut digest = [0u8; 32];
    digest[..20].copy_from_slice(&source);
    let total: u64 = files.iter().map(|(_, _, bytes)| u64::try_from(bytes.len()).required("file length")).sum();
    let limits = Limits { most_files: 64, most_bytes: 1 << 20, most_path: 256 };
    let mut builder = Builder::new(Kind::Git, digest, limits, total, alloc).required("a builder");
    for &(path, mode, bytes) in files {
        builder.file(path, mode, bytes).required("a row");
    }
    builder.finish().required("a record").as_slice().to_vec()
}

const SUPER: [u8; 20] = [0x95; 20];
const FLECS: [u8; 20] = [0xf1; 20];
const OTHER: [u8; 20] = [0x0e; 20];

fn superproject() -> Vec<u8> {
    record(SUPER, &[
        ("crates/flecs-c/build.rs", Mode::File, b"fn main() {}\n"),
        ("crates/flecs-c/csrc/glue.c", Mode::File, b"/* glue */"),
        ("vendor/flecs", Mode::Submodule, &FLECS),
    ])
}

/// The mount plan of a git dependency: the superproject's record whole at `/repo`, the
/// package at its dir, the gitlink `vendor/flecs` filled from the record of the commit it
/// names. CONTROLS: a record of another commit handed for it is refused by name (remove the
/// commit comparison in `fetched_tree` and the second assertion block fails: the wrong tree
/// is served); with none handed the submodule stays unpopulated and a read in it is refused,
/// never an empty folder; a record handed for a path no gitlink names is refused; a registry
/// crate (`git` `None`) is its package at `/package`. Prints nothing; passes.
#[test]
fn a_git_dependency_s_tree_is_its_repository_with_each_submodule_at_its_gitlink() {
    let alloc = blaze_own::testing::heap().alloc();
    let (super_bytes, flecs_bytes, other_bytes) = (superproject(), record(FLECS, &[("distr/flecs.c", Mode::File, FLECS_C)]), record(OTHER, &[("distr/flecs.c", Mode::File, SECRET)]));
    let view = PackView::open(&super_bytes).required("the superproject's record");
    let commit = Some(blaze_build_script::git::Oid(SUPER));
    let flecs = Populated { path: "vendor/flecs", view: PackView::open(&flecs_bytes).required("flecs's record") };

    let (tree, root) = fetched_tree(&view, "crates/flecs-c", commit, &[flecs], alloc).required("the repository's tree");
    assert_eq!(root.seen().to_string(), "/repo/crates/flecs-c");
    assert_eq!(tree.file_bytes("vendor/flecs/distr/flecs.c").required("vendor source").as_deref(), Some(FLECS_C));
    assert_eq!(tree.file_bytes("crates/flecs-c/build.rs").required("member script").as_deref(), Some(b"fn main() {}\n".as_slice()));

    let other = Populated { path: "vendor/flecs", view: PackView::open(&other_bytes).required("another record") };
    let refused = fetched_tree(&view, "crates/flecs-c", commit, &[other], alloc).err().required("another commit's record");
    assert!(matches!(&refused, FetchedTreeError::SubmoduleCommit { path, gitlink } if path == "vendor/flecs" && *gitlink == FLECS), "{refused}");

    let (unfilled, _) = fetched_tree(&view, "crates/flecs-c", commit, &[], alloc).required("the repository's tree");
    let mut script = sandbox(unfilled, ScriptRoot::git("crates/flecs-c").required("a plain dir"));
    let stopped = read(&mut script, "/repo/vendor/flecs/distr/flecs.c").expect_err("an unpopulated submodule");
    assert!(stopped.contains("unpopulated git submodule `vendor/flecs`"), "{stopped}");

    let stray = Populated { path: "vendor/none", view: PackView::open(&flecs_bytes).required("flecs's record") };
    let refused = fetched_tree(&view, "crates/flecs-c", commit, &[flecs, stray], alloc).err().required("a record no gitlink names");
    assert!(matches!(&refused, FetchedTreeError::SubmoduleUnlinked { path } if path == "vendor/none"), "{refused}");

    let (crate_tree, crate_root) = fetched_tree(&view, "", None, &[], alloc).required("a crate's tree");
    assert_eq!(crate_root, ScriptRoot::package());
    assert!(crate_tree.file_bytes("crates/flecs-c/build.rs").required("crate script").is_some());
}
