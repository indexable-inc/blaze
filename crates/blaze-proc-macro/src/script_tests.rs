//! The build-script runner against small command modules written here byte by byte (the
//! vendored Wasmtime takes no WAT text): each hostile script stopped by its own limit with a
//! typed error naming the package. Invalidation is not tested here: the runner keeps nothing
//! (its only cache is the command's `Script` task record, D115).

use core::sync::atomic::{AtomicU32, Ordering};
use std::{
    env,
    fs::{self, Permissions},
    os::unix::fs::{PermissionsExt as _, symlink},
    path::{Path, PathBuf},
    process,
    sync::Arc,
};

use blaze_build_script::{
    Env,
    key::{CMode, RunLimits},
};

use crate::{
    script::{LoadedScript, ScriptError, ScriptLimit, ScriptRuntime, ScriptWhy},
    script_sandbox::{GitView, Read, Refusal, Script, SpawnRefusal, Tree, answer_now},
};
use blaze_build_script::git;

/// The runtime over the folder `store` (its compiled modules).
fn runtime_at(store: &Path) -> Result<ScriptRuntime, String> {
    ScriptRuntime::new(store).map_err(|error| error.to_string())
}

/// A fresh folder under the system's temporary one, by this process and a count.
fn folder(name: &str) -> PathBuf {
    static COUNT: AtomicU32 = AtomicU32::new(0);
    let n = COUNT.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("blaze-build-script-test-{}-{name}-{n}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("a temporary folder");
    dir
}

fn uleb(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        if value == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

fn sleb(mut value: i64, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        let done = (value == 0 && byte & 0x40 == 0) || (value == -1 && byte & 0x40 != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            return;
        }
    }
}

fn i32c(value: i64) -> Vec<u8> {
    let mut out = vec![0x41];
    sleb(value, &mut out);
    out
}

fn i64c(value: i64) -> Vec<u8> {
    let mut out = vec![0x42];
    sleb(value, &mut out);
    out
}

fn call(index: u8) -> [u8; 2] {
    [0x10, index]
}

const LOOP: [u8; 2] = [0x03, 0x40];
const END: u8 = 0x0b;
const BR0: [u8; 2] = [0x0c, 0];
const BR_IF0: [u8; 2] = [0x0d, 0];
const DROP: u8 = 0x1a;
const GROW: [u8; 2] = [0x40, 0];
const NE: u8 = 0x47;
const UNREACHABLE: u8 = 0x00;
const LOAD: [u8; 3] = [0x28, 2, 0];

/// The imports, in function-index order.
const FD_WRITE: u8 = 0;
const PATH_OPEN: u8 = 1;
const SPAWN: u8 = 2;

/// Where the module's data sits.
const A_TXT: (i64, i64) = (1024, 15);
const B_TXT: (i64, i64) = (1056, 15);
const ESCAPE: (i64, i64) = (1088, 26);
const BIG: (i64, i64) = (1152, 7);
const CFG_IOV: i64 = 512;
const BIG_IOV: i64 = 528;
const WRITTEN: i64 = 600;
const OPENED: i64 = 604;
const GIT: i64 = 1280;
/// One write's bytes: 64 KiB of zeros from address 65536.
const CHUNK: i64 = 64 << 10;

/// The spawn request of `git rev-parse` in the shim's encoding.
fn git_request() -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&2u32.to_le_bytes());
    for arg in ["git", "rev-parse"] {
        out.extend_from_slice(&(arg.len() as u32).to_le_bytes());
        out.extend_from_slice(arg.as_bytes());
    }
    out.push(0);
    out.extend_from_slice(&0u32.to_le_bytes());
    out.push(0);
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&[2, 2]);
    out
}

fn section(id: u8, body: &[u8], out: &mut Vec<u8>) {
    out.push(id);
    uleb(body.len() as u64, out);
    out.extend_from_slice(body);
}

fn name(text: &str, out: &mut Vec<u8>) {
    uleb(text.len() as u64, out);
    out.extend_from_slice(text.as_bytes());
}

/// A command module whose `_start` runs `body`. Its memory is two pages; the data: the
/// paths `workspace/a.txt`, `workspace/b.txt`, `workspace/../../etc/passwd` and `out/big`,
/// the iovec of `cargo:rustc-cfg=x\n` at [`CFG_IOV`], the iovec of a [`CHUNK`] of zeros at
/// [`BIG_IOV`], and the request of `git rev-parse` at [`GIT`].
fn wasm(body: &[u8]) -> Vec<u8> {
    const I32: u8 = 0x7f;
    const I64: u8 = 0x7e;
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    // Types: 0 fd_write, 1 path_open, 2 spawn, 3 `_start`.
    let types: [(&[u8], &[u8]); 4] =
        [(&[I32, I32, I32, I32], &[I32]), (&[I32, I32, I32, I32, I32, I64, I64, I32, I32], &[I32]), (&[I32, I32], &[I32]), (&[], &[])];
    let mut s = vec![types.len() as u8];
    for (params, results) in types {
        s.push(0x60);
        s.push(params.len() as u8);
        s.extend_from_slice(params);
        s.push(results.len() as u8);
        s.extend_from_slice(results);
    }
    section(1, &s, &mut out);
    let mut s = vec![3];
    for (module, field, ty) in [("wasi_snapshot_preview1", "fd_write", 0), ("wasi_snapshot_preview1", "path_open", 1), ("blaze_build_script", "spawn", 2)] {
        name(module, &mut s);
        name(field, &mut s);
        s.extend_from_slice(&[0x00, ty]);
    }
    section(2, &s, &mut out);
    section(3, &[1, 3], &mut out);
    section(5, &[1, 0x00, 2], &mut out);
    let mut s = vec![2];
    for (field, kind, index) in [("memory", 2u8, 0u8), ("_start", 0, 3)] {
        name(field, &mut s);
        s.extend_from_slice(&[kind, index]);
    }
    section(7, &s, &mut out);
    let mut code = vec![0];
    code.extend_from_slice(body);
    code.push(END);
    let mut s = vec![1];
    uleb(code.len() as u64, &mut s);
    s.extend(code);
    section(10, &s, &mut out);
    let mut cfg_iov = 1200u32.to_le_bytes().to_vec();
    cfg_iov.extend_from_slice(&18u32.to_le_bytes());
    let mut big_iov = 65536u32.to_le_bytes().to_vec();
    big_iov.extend_from_slice(&(CHUNK as u32).to_le_bytes());
    let git = git_request();
    let data: [(i64, &[u8]); 8] = [
        (A_TXT.0, b"workspace/a.txt"),
        (B_TXT.0, b"workspace/b.txt"),
        (ESCAPE.0, b"workspace/../../etc/passwd"),
        (BIG.0, b"out/big"),
        (CFG_IOV, &cfg_iov),
        (BIG_IOV, &big_iov),
        (1200, b"cargo:rustc-cfg=x\n"),
        (GIT, &git),
    ];
    let mut s = vec![data.len() as u8];
    for (at, bytes) in data {
        s.push(0);
        s.extend(i32c(at));
        s.push(END);
        uleb(bytes.len() as u64, &mut s);
        s.extend_from_slice(bytes);
    }
    section(11, &s, &mut out);
    out
}

/// `fd_write(fd, iov, 1, WRITTEN)`, its errno dropped.
fn write(fd: Vec<u8>, iov: i64) -> Vec<u8> {
    let mut out = fd;
    out.extend(i32c(iov));
    out.extend(i32c(1));
    out.extend(i32c(WRITTEN));
    out.extend(call(FD_WRITE));
    out.push(DROP);
    out
}

/// Opens the `len`-byte path at `at` from the root (fd 3), `oflags` and rights given, into
/// [`OPENED`]; its errno dropped.
fn open((at, len): (i64, i64), oflags: i64, rights: i64) -> Vec<u8> {
    let mut out = Vec::new();
    for arg in [3, 0, at, len, oflags] {
        out.extend(i32c(arg));
    }
    out.extend(i64c(rights));
    out.extend(i64c(0));
    out.extend(i32c(0));
    out.extend(i32c(OPENED));
    out.extend(call(PATH_OPEN));
    out.push(DROP);
    out
}

/// Prints `cargo:rustc-cfg=x`.
fn print_cfg() -> Vec<u8> {
    write(i32c(1), CFG_IOV)
}

/// `body` forever.
fn forever(body: Vec<u8>) -> Vec<u8> {
    let mut out = LOOP.to_vec();
    out.extend(body);
    out.extend(BR0);
    out.push(END);
    out
}

const LIMITS: RunLimits = RunLimits { fuel: 1 << 26, memory: 16 << 20, out_dir_bytes: 1 << 20, out_dir_files: 16, output: 1 << 20, line: 256 << 10 };

/// The environment of the scripts here: `OUT_DIR` at `/out` and `X`.
fn env_of(x: &str) -> Vec<(String, String)> {
    vec![("OUT_DIR".to_owned(), "/out".to_owned()), ("X".to_owned(), x.to_owned())]
}

fn as_env(vars: &[(String, String)]) -> Env<'static> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = blaze_own::Vec::new_in(alloc);
    for (name, value) in vars {
        out.push((blaze_own::String::from_str_in(name, alloc), blaze_own::String::from_str_in(value, alloc)));
    }
    Env { vars: out }
}

fn tree(a: u8, b: u8) -> Tree {
    Tree::Mem { files: Arc::new(vec![("a.txt".to_owned(), vec![b'a', a]), ("b.txt".to_owned(), vec![b'b', b])]), submodules: Arc::from([]), git: None }
}

/// D96: a dependency's script runs in `/package` and a member's in `/workspace/<dir>`, and a
/// member dir that leaves the workspace is refused; the plan as data, nothing run. Remove the
/// `ScriptRoot` mount (serve every tree at `/workspace` again) and the first assert fails.
/// Prints nothing; passes.
#[test]
fn script_root_mounts_a_dependency_at_package_and_a_member_in_its_workspace() {
    use crate::script_sandbox::ScriptRoot;
    let dependency = Script { root: ScriptRoot::package(), ..Script::clone(&script("dep", Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: None }, Vec::new())) };
    assert_eq!(dependency.cwd(), "/package");
    let member = Script { root: ScriptRoot::member("crates/app").expect("a plain dir"), ..Script::clone(&dependency) };
    assert_eq!(member.cwd(), "/workspace/crates/app");
    assert_eq!(ScriptRoot::member("").expect("the root package").seen().to_string(), "/workspace");
    assert!(ScriptRoot::member("../x").is_err());
}

fn script(name: &str, tree: Tree, env: Vec<(String, String)>) -> Arc<Script> {
    Arc::new(Script {
        package: format!("{name} 0.0.0"),
        tree,
        // The workspace's root package: the wasm fixtures name `workspace/a.txt`.
        root: crate::script_sandbox::ScriptRoot::member("").expect("the root package"),
        env,
        target: "aarch64-apple-darwin".to_owned(),
        host: "aarch64-apple-darwin".to_owned(),
        c_mode: CMode::Deferred,
        limits: LIMITS,
        table: Arc::new(Vec::new()),
        probes: None,
        c_probes: None,
        spawner: None,
        step: blaze_ids::ContentId::default(),
        spawn_setting: Arc::new(crate::spawn_route::SpawnSetting::off()),
        deps: Arc::new(crate::script_sandbox::dep_mount::DepViews::none()),
    })
}

fn load(runtime: &ScriptRuntime, name: &str, body: &[u8]) -> LoadedScript {
    runtime.load(&format!("{name} 0.0.0"), &wasm(body)).unwrap_or_else(|e| panic!("{e}"))
}

/// The error of running `body` as the package `name`.
fn stopped(name: &str, body: &[u8]) -> ScriptError {
    let alloc = blaze_own::testing::heap().alloc();
    let runtime = runtime_at(&folder("store")).expect("the runtime");
    let loaded = load(&runtime, name, body);
    let vars = env_of("0");
    match runtime.run(&loaded, script(name, tree(0, 0), vars.clone()), &as_env(&vars), alloc) {
        Ok(_) => panic!("{name} ran to its end"),
        Err(error) => {
            assert_eq!(error.package, format!("{name} 0.0.0"), "the error names the package: {error}");
            error
        }
    }
}

/// A run is a function of its inputs (rule 25): two runs of one script give equal outputs
/// bytes and equal reads; the runner keeps nothing between them.
#[test]
fn a_well_behaved_script_runs_and_two_runs_are_equal() {
    let alloc = blaze_own::testing::heap().alloc();
    let runtime = runtime_at(&folder("store")).expect("the runtime");
    let mut body = open(A_TXT, 0, 2);
    body.extend(print_cfg());
    let loaded = load(&runtime, "good", &body);
    let vars = env_of("0");
    let first = runtime.run(&loaded, script("good", tree(0, 0), vars.clone()), &as_env(&vars), alloc).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(first.outputs.cfgs.len(), 1);
    assert_eq!(first.reads.iter().map(|r| r.subject.as_str()).collect::<Vec<_>>(), ["file:a.txt"]);
    let second = runtime.run(&loaded, script("good", tree(0, 0), vars.clone()), &as_env(&vars), alloc).unwrap_or_else(|e| panic!("{e}"));
    let (mut a, mut b) = (blaze_own::Vec::new_in(alloc), blaze_own::Vec::new_in(alloc));
    first.outputs.encode(&mut a);
    second.outputs.encode(&mut b);
    assert_eq!(&a[..], &b[..], "two runs of one script gave other outputs");
    assert_eq!(first.reads, second.reads);
    assert_eq!(first.base, second.base);
}

#[test]
fn an_endless_loop_is_stopped_by_fuel() {
    let error = stopped("looper", &forever(Vec::new()));
    assert!(matches!(error.why, ScriptWhy::Limit(ScriptLimit::Fuel, _)), "{error}");
}

#[test]
fn a_memory_balloon_is_stopped_by_the_memory_limit() {
    let mut body = LOOP.to_vec();
    body.extend(i32c(16));
    body.extend(GROW);
    body.extend(i32c(-1));
    body.push(NE);
    body.extend(BR_IF0);
    body.push(END);
    body.push(UNREACHABLE);
    let error = stopped("balloon", &body);
    assert!(matches!(error.why, ScriptWhy::Limit(ScriptLimit::Memory, _)), "{error}");
}

#[test]
fn a_huge_out_dir_file_is_stopped_by_the_out_dir_limit() {
    // `out/big` created and truncated, opened to write (right 6, `fd_write`), then written
    // forever.
    let mut body = open(BIG, 1 | 8, 1 << 6);
    let mut fd = i32c(OPENED);
    fd.extend(LOAD);
    body.extend(forever(write(fd, BIG_IOV)));
    let error = stopped("filler", &body);
    assert!(matches!(error.why, ScriptWhy::Limit(ScriptLimit::OutDir, _)), "{error}");
}

#[test]
fn a_megabyte_line_is_stopped_by_the_line_limit() {
    let error = stopped("shouter", &forever(write(i32c(1), BIG_IOV)));
    assert!(matches!(&error.why, ScriptWhy::Limit(ScriptLimit::Output, why) if why.contains("line")), "{error}");
}

#[test]
fn a_path_out_of_the_package_is_refused() {
    let error = stopped("escaper", &open(ESCAPE, 0, 2));
    assert!(matches!(error.why, ScriptWhy::Refused(Refusal::Path(_))), "{error}");
}

#[test]
fn a_git_question_blaze_cannot_answer_is_refused_by_name() {
    let mut body = i32c(GIT);
    body.extend(i32c(git_request().len() as i64));
    body.extend(call(SPAWN));
    body.push(DROP);
    let error = stopped("spawner", &body);
    assert!(
        matches!(&error.why, ScriptWhy::Refused(Refusal::Spawn(SpawnRefusal::Git { command, why: git::Refused::CannotAnswerYet })) if command == "rev-parse"),
        "{error}"
    );
}

const COMMIT_A: &str = "1939939b0c2d4e6f8a1b3c5d7e9f0a2b4c6d8e0f";
const COMMIT_B: &str = "defa64b2aa11bb22cc33dd44ee55ff6600778899";

/// A checkout written by hand into a fresh folder (never by running `git`): `(path, text)` each.
fn checkout(name: &str, files: &[(&str, &str)]) -> (PathBuf, Tree) {
    let root = folder(name);
    for (path, text) in files {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("a parent")).expect("a folder");
        fs::write(&path, text).expect("a fixture file");
    }
    // The resolved root (on macOS the temporary folder is behind `/var -> private/var`): an
    // absolute gitdir a test writes names the tree as its reads see it.
    let real = crate::script_sandbox::RealRoot::resolve(&root).expect("the fixture's folder resolves");
    (real.path().to_owned(), Tree::Dir(real))
}

/// `git <args>` asked in `folder` of `tree`: the answer's code and output, and the reads.
fn ask(tree: &Tree, folder: &str, args: &[&str]) -> (Result<(i32, String), git::Refused>, Vec<Read>) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut reads = Vec::new();
    let answered = git::answer(git::question(args), folder, tree.vcs(), &mut GitView::new(tree, &mut reads, alloc), alloc);
    (answered.map(|answer| (answer.code, answer.stdout.as_str().to_owned())), reads)
}

/// A link standing for a folder inside the served tree leads nowhere: what lies behind it is
/// absent to stat, list and ranged read (git: `has_symlink_leading_path`, the entry ` D`), and
/// the link itself stats as a link. Remove the per-folder `lstat` in `GitView::inside` and the
/// outside file is reached.
#[test]
fn git_view_never_passes_through_a_linked_folder() {
    use blaze_build_script::git::GitFiles;
    let alloc = blaze_own::testing::heap().alloc();
    let outside = folder("git-view-outside");
    fs::write(outside.join("secret"), "outside").expect("a fixture file");
    let (root, tree) = checkout("git-view-link", &[("inner/f", "inside")]);
    symlink(&outside, root.join("link")).expect("a link");
    symlink(outside.join("secret"), root.join("inner/last")).expect("a link");
    let mut reads = Vec::new();
    let mut view = GitView::new(&tree, &mut reads, alloc);
    assert_eq!(view.stat("inner/f").map(|stat| (stat.kind, stat.size)), Some((git::FileKind::File, 6)));
    assert_eq!(view.stat("link").map(|stat| stat.kind), Some(git::FileKind::Symlink));
    assert_eq!(view.stat("inner/last").map(|stat| stat.kind), Some(git::FileKind::Symlink));
    assert!(view.stat("link/secret").is_none());
    assert!(view.stat("inner/../link/secret").is_none());
    let mut names = blaze_own::Vec::new_in(alloc);
    view.list("link", alloc, &mut names);
    assert!(names.is_empty());
    view.list("inner", alloc, &mut names);
    assert_eq!(names.iter().map(|name| name.as_str()).collect::<Vec<_>>(), ["f", "last"]);
    let mut bytes = blaze_own::Vec::new_in(alloc);
    assert!(!view.read_range("link/secret", 0, 7, &mut bytes));
    assert!(!view.read_range("inner/last", 0, 7, &mut bytes));
    assert!(view.read_range("inner/f", 0, 6, &mut bytes));
    assert_eq!(&bytes[..], b"inside");
}

fn read_of<'r>(reads: &'r [Read], path: &str) -> Option<&'r Read> {
    reads.iter().find(|read| read.subject == format!("file:{path}"))
}

#[test]
fn git_answers_a_loose_ref_and_a_new_commit_changes_exactly_its_reads() {
    let (root, tree) = checkout("git-loose", &[(".git/HEAD", "ref: refs/heads/main\n"), (".git/refs/heads/main", &format!("{COMMIT_A}\n")), ("crates/node/build.rs", "")]);
    let (head, reads) = ask(&tree, "crates/node", &["rev-parse", "HEAD"]);
    assert_eq!(head, Ok((0, format!("{COMMIT_A}\n"))));
    assert_eq!(ask(&tree, "crates/node", &["rev-parse", "--abbrev-ref", "HEAD"]).0, Ok((0, "main\n".to_owned())));
    assert_eq!(ask(&tree, "", &["symbolic-ref", "HEAD"]).0, Ok((0, "refs/heads/main\n".to_owned())));
    assert_eq!(ask(&tree, "", &["branch", "--show-current"]).0, Ok((0, "main\n".to_owned())));
    assert_eq!(ask(&tree, "", &["rev-parse", "--is-inside-work-tree"]).0, Ok((0, "true\n".to_owned())));
    assert_eq!(ask(&tree, "", &["--version"]).0, Ok((0, format!("{}\n", git::VERSION))));
    // Every place looked at is a read: the absent `.git` of the package's folders too.
    for absent in ["crates/node/.git", "crates/node/.git/HEAD", "crates/.git", ".git/commondir"] {
        assert_eq!(read_of(&reads, absent).map(|read| read.digest), Some(None), "{absent} in {reads:?}");
    }
    let loose = read_of(&reads, ".git/refs/heads/main").expect("the loose ref is a read").clone();
    let head_file = read_of(&reads, ".git/HEAD").expect("HEAD is a read").clone();
    // A new commit: the ref's read answers differently now, HEAD's the same.
    fs::write(root.join(".git/refs/heads/main"), format!("{COMMIT_B}\n")).expect("the new commit");
    assert_ne!(answer_now(&tree, &loose.subject), Ok(loose.digest), "the commit reruns the script");
    assert_eq!(answer_now(&tree, &head_file.subject), Ok(head_file.digest));
    assert_eq!(ask(&tree, "crates/node", &["rev-parse", "HEAD"]).0, Ok((0, format!("{COMMIT_B}\n"))));
}

#[test]
fn git_answers_a_packed_ref_and_a_detached_head() {
    let packed = format!("# pack-refs with: peeled fully-peeled sorted\n{COMMIT_B} refs/heads/other\n{COMMIT_A} refs/heads/main\n^{COMMIT_B}\n");
    let (_, tree) = checkout("git-packed", &[(".git/HEAD", "ref: refs/heads/main\n"), (".git/packed-refs", &packed)]);
    let (head, reads) = ask(&tree, "", &["rev-parse", "HEAD"]);
    assert_eq!(head, Ok((0, format!("{COMMIT_A}\n"))));
    assert_eq!(read_of(&reads, ".git/refs/heads/main").map(|read| read.digest), Some(None), "the absent loose ref is a read: {reads:?}");
    assert!(read_of(&reads, ".git/packed-refs").is_some_and(|read| read.digest.is_some()), "{reads:?}");

    let (_, tree) = checkout("git-detached", &[(".git/HEAD", &format!("{COMMIT_B}\n"))]);
    assert_eq!(ask(&tree, "", &["rev-parse", "HEAD"]).0, Ok((0, format!("{COMMIT_B}\n"))));
    assert_eq!(ask(&tree, "", &["rev-parse", "--abbrev-ref", "--symbolic-full-name", "HEAD"]).0, Ok((0, "HEAD\n".to_owned())));
    assert_eq!(ask(&tree, "", &["branch", "--show-current"]).0, Ok((0, String::new())));
    assert_eq!(ask(&tree, "", &["symbolic-ref", "HEAD"]).0, Ok((128, String::new())));
}

#[test]
fn git_follows_a_linked_worktree_to_its_common_folder() {
    let (root, tree) = checkout(
        "git-worktree",
        &[
            ("main/.git/HEAD", "ref: refs/heads/main\n"),
            ("main/.git/refs/heads/main", &format!("{COMMIT_A}\n")),
            ("main/.git/refs/heads/feature", &format!("{COMMIT_B}\n")),
            ("main/.git/worktrees/wt/HEAD", "ref: refs/heads/feature\n"),
            ("main/.git/worktrees/wt/commondir", "../..\n"),
            ("wt/.git", "gitdir: ../main/.git/worktrees/wt\n"),
        ],
    );
    let (head, reads) = ask(&tree, "wt", &["rev-parse", "HEAD"]);
    assert_eq!(head, Ok((0, format!("{COMMIT_B}\n"))));
    for read in ["wt/.git", "main/.git/worktrees/wt/HEAD", "main/.git/worktrees/wt/commondir", "main/.git/refs/heads/feature"] {
        assert!(read_of(&reads, read).is_some_and(|read| read.digest.is_some()), "{read} in {reads:?}");
    }
    assert_eq!(ask(&tree, "wt", &["rev-parse", "--abbrev-ref", "HEAD"]).0, Ok((0, "feature\n".to_owned())));
    // git writes the gitdir absolute: it is followed while it stays inside the served tree.
    let absolute = format!("gitdir: {}/main/.git/worktrees/wt\n", root.display());
    fs::write(root.join("wt/.git"), absolute).expect("the absolute gitdir");
    assert_eq!(ask(&tree, "wt", &["rev-parse", "HEAD"]).0, Ok((0, format!("{COMMIT_B}\n"))));
    fs::write(root.join("wt/.git"), "gitdir: /elsewhere/.git/worktrees/wt\n").expect("a gitdir outside");
    assert_eq!(ask(&tree, "wt", &["rev-parse", "HEAD"]).0, Err(git::Refused::Outside(git::GitFile::Gitdir)));
}

/// turso_core's build.rs (2026-11-21) on a copy with no `.git`: it asks `rev-parse --git-dir`,
/// then `rev-parse --git-common-dir`, `rev-parse HEAD` and `show -s --format=%ct HEAD`, and
/// treats a failure as "no git" (its comment: "Silently ignored if git unavailable"); blaze
/// stopped it with `CannotAnswerYet`. The real case, reduced: from the member folder `core` of a
/// tree with no `.git`, every question gets git's own answer, exit 128 and "fatal: not a git
/// repository", and the asking read `core/.git` and `.git` (each absent: a read of the record,
/// so a repository made later changes the answer). Twin: the same tree with a `.git` answers
/// `../.git` from `core`, `.git` from the top (git's own form there), and the commit. Control:
/// `--version` needs no repository and is answered in both. Prints each answer.
#[test]
fn no_repository_is_gits_own_answer() {
    let alloc = blaze_own::testing::heap().alloc();
    let full = |tree: &Tree, folder: &str, args: &[&str]| {
        let mut reads = Vec::new();
        let answered = git::answer(git::question(args), folder, tree.vcs(), &mut GitView::new(tree, &mut reads, alloc), alloc);
        let answer = answered.unwrap_or_else(|why| panic!("git {args:?} in {folder:?}: {why}"));
        (answer.code, answer.stdout.as_str().to_owned(), answer.stderr, reads)
    };
    let (_, bare) = checkout("git-none", &[("core/build.rs", "fn main() {}\n")]);
    for args in [&["rev-parse", "--git-dir"][..], &["rev-parse", "--git-common-dir"], &["rev-parse", "HEAD"], &["show", "-s", "--format=%ct", "HEAD"]] {
        let (code, stdout, stderr, reads) = full(&bare, "core", args);
        println!("no repository, git {args:?}: {code} {stderr:?}");
        assert_eq!((code, stdout.as_str(), stderr), (128, "", git::NOT_A_REPOSITORY));
        let subjects: Vec<&str> = reads.iter().map(|read| read.subject.as_str()).collect();
        for looked in ["core/.git", ".git"] {
            assert!(subjects.contains(&format!("file:{looked}").as_str()), "{looked} is not among the reads {subjects:?}");
        }
    }

    let (_, repo) = checkout(
        "git-some",
        &[("core/build.rs", "fn main() {}\n"), (".git/HEAD", "ref: refs/heads/main\n"), (".git/refs/heads/main", &format!("{COMMIT_A}\n"))],
    );
    assert_eq!(ask(&repo, "core", &["rev-parse", "--git-dir"]).0, Ok((0, "../.git\n".to_owned())));
    assert_eq!(ask(&repo, "", &["rev-parse", "--git-dir"]).0, Ok((0, ".git\n".to_owned())));
    assert_eq!(ask(&repo, "core", &["rev-parse", "--git-common-dir"]).0, Ok((0, "../.git\n".to_owned())));
    assert_eq!(ask(&repo, "core", &["rev-parse", "HEAD"]).0, Ok((0, format!("{COMMIT_A}\n"))));
    println!("a repository, git rev-parse --git-dir in core: ../.git");

    for tree in [&bare, &repo] {
        assert_eq!(ask(tree, "core", &["--version"]).0, Ok((0, format!("{}\n", git::VERSION))));
    }
    // `--format=` is `tformat:`, a newline after the commit; `--pretty=format:` has none.
    let terminated = |args: &[&str]| match git::question(args) {
        git::Question::Log(Ok(format)) => format.terminated(),
        other => panic!("{args:?} read as {other:?}"),
    };
    assert!(terminated(&["show", "-s", "--format=%ct", "HEAD"]));
    assert!(terminated(&["log", "-1", "--format=%H"]));
    assert!(!terminated(&["log", "-1", "--pretty=format:%H"]));
    assert_eq!(git::relative_to("a/b", "a/c/.git", alloc).as_str(), "../c/.git");
    assert_eq!(git::relative_to(".git", ".git", alloc).as_str(), ".");
}

#[test]
fn git_refuses_by_name_what_it_cannot_answer_exactly() {
    let alloc = blaze_own::testing::heap().alloc();
    let (_, unborn) = checkout("git-refusals", &[(".git/HEAD", "ref: refs/heads/unborn\n")]);
    assert_eq!(ask(&unborn, "", &["rev-parse", "HEAD"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["rev-parse", "--short", "HEAD"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["rev-parse", "--short=8", "HEAD"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["status", "--porcelain"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["status", "--short"]).0, Err(git::Refused::Dirty));
    // `--dirty` is answered (from the tracked status); another mark is not.
    assert_eq!(ask(&unborn, "", &["describe", "--always", "--dirty"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["describe", "--always", "--dirty=+"]).0, Err(git::Refused::Dirty));
    assert_eq!(ask(&unborn, "", &["describe", "--always", "--tags"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["log", "-1", "--pretty=format:%cI"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["log", "-1", "--pretty=format:%an"]).0, Err(git::Refused::Placeholder(*b"an")));
    // No `.git` served: git's own failure, an answer (no_repository_is_gits_own_answer).
    assert_eq!(ask(&tree(0, 0), "", &["rev-parse", "HEAD"]).0, Ok((128, String::new())));
    assert_eq!(ask(&tree(0, 0), "", &["status", "--porcelain"]).0, Ok((128, String::new())));
    let words = |command: &str| git::shell_git(command, alloc).map(|words| words.iter().map(|w| w.as_str().to_owned()).collect::<Vec<_>>());
    assert_eq!(words("git rev-parse --abbrev-ref --symbolic-full-name HEAD").expect("plain"), ["rev-parse", "--abbrev-ref", "--symbolic-full-name", "HEAD"]);
    // smolgen's quoted forms, read as `sh` reads them.
    assert_eq!(words("git log -1 --pretty=format:'%cI'").expect("quoted"), ["log", "-1", "--pretty=format:%cI"]);
    assert_eq!(words("git describe --always --tags --match \"tempo/v[0-9]*\"").expect("quoted"), ["describe", "--always", "--tags", "--match", "tempo/v[0-9]*"]);
    assert_eq!(git::question(&["status", "--porcelain", "--untracked-files=no"]), git::Question::Status { untracked: false, all: false });
    assert_eq!(git::question(&["status", "--porcelain", "-uno"]), git::Question::Status { untracked: false, all: false });
    assert_eq!(git::question(&["status", "--porcelain", "-uall"]), git::Question::Status { untracked: true, all: true });
    for refused in ["git status; rm -rf /", "git log \"$HOME\"", "git log 'open", "git describe --match v*", "sh -c git"] {
        assert!(words(refused).is_none(), "{refused}");
    }
}

#[test]
fn git_answers_a_fetched_source_from_its_commit() {
    let commit = git::Oid::parse_hex(COMMIT_A.as_bytes()).expect("hex");
    let fetched = Tree::Mem { files: Arc::new(vec![("crates/node/core/build.rs".to_owned(), Vec::new())]), submodules: Arc::from([]), git: Some(commit) };
    let (head, reads) = ask(&fetched, "crates/node/core", &["rev-parse", "HEAD"]);
    assert_eq!(head, Ok((0, format!("{COMMIT_A}\n"))));
    assert!(reads.is_empty(), "no `.git` is looked for: {reads:?}");
    assert_eq!(ask(&fetched, "", &["rev-parse", "--is-inside-work-tree"]).0, Ok((0, "true\n".to_owned())));
    // The served files are the commit's tree: clean, nothing untracked.
    assert_eq!(ask(&fetched, "", &["status", "--porcelain"]).0, Ok((0, String::new())));
    assert_eq!(ask(&fetched, "", &["status", "--porcelain", "--untracked-files=no"]).0, Ok((0, String::new())));
    // git's failure, stated: smolgen tolerates a non-zero `log` with no commit-date keys (D54).
    assert_eq!(ask(&fetched, "", &["log", "-1", "--pretty=format:%cI"]).0, Ok((128, String::new())));
    // A shallow, tagless checkout (D54): no tag reachable, so `--always` prints the commit at
    // git's automatic length, and without it git's own failure.
    assert_eq!(ask(&fetched, "", &["describe", "--always"]).0, Ok((0, format!("{}\n", &COMMIT_A[..7]))));
    assert_eq!(ask(&fetched, "crates/node/core", &["describe", "--always", "--tags", "--match", "v[0-9]*"]).0, Ok((0, format!("{}\n", &COMMIT_A[..7]))));
    assert_eq!(ask(&fetched, "", &["describe"]).0, Ok((128, String::new())));
    // The fact is keyed by the commit: another commit's record answers differently.
    let subject = "git:crates/node/core\nrev-parse HEAD";
    let other = Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: git::Oid::parse_hex(COMMIT_B.as_bytes()) };
    assert_ne!(answer_now(&fetched, subject), answer_now(&other, subject));
}

/// D54's early cutoff: the record lists `git:<folder>\n<question>` and its answer's digest. An
/// edit to `.git` that leaves the answer alone keeps the digest (the script is not rerun); one
/// that changes it does not.
#[test]
fn a_git_fact_reruns_its_script_only_when_its_answer_changes() {
    let (root, tree) = checkout("git-cutoff", &[(".git/HEAD", "ref: refs/heads/main\n"), (".git/refs/heads/main", &format!("{COMMIT_A}\n"))]);
    let subject = "git:\nrev-parse HEAD";
    let first = answer_now(&tree, subject).expect("a git subject");
    assert!(first.is_some());
    // HEAD's file changes (the branch is left for a detached head on the same commit), the
    // fact does not: no rerun.
    fs::write(root.join(".git/HEAD"), format!("{COMMIT_A}\n")).expect("detach");
    assert_eq!(answer_now(&tree, subject), Ok(first));
    // The answer flips: rerun. And removing HEAD yields git's own failure answer (exit 128),
    // a distinct digest from both commits (`no_repository_is_gits_own_answer`).
    fs::write(root.join(".git/HEAD"), format!("{COMMIT_B}\n")).expect("move");
    let moved = answer_now(&tree, subject).expect("moved git subject");
    assert_ne!(moved, first);
    fs::remove_file(root.join(".git/HEAD")).expect("break");
    let broken = answer_now(&tree, subject).expect("broken git subject");
    assert_ne!(broken, first);
    assert_ne!(broken, moved);
}

/// Under `OptLevel::None` + `RegallocAlgorithm::Backtracking`, fuel accounting stays exact and
/// deterministic, memory limits stay enforced, and `cranelift_nan_canonicalization(true)` turns
/// non-canonical NaN payloads into the canonical IEEE-754 quiet NaN (`0x7ff8_0000_0000_0000`).
#[test]
fn fast_tier_preserves_fuel_accounting_memory_limits_and_nan_determinism() {
    const I32_STORE: [u8; 3] = [0x36, 2, 0];
    const F64_STORE: [u8; 3] = [0x39, 3, 0];
    const F64_CONST: u8 = 0x44;
    const F64_ADD: u8 = 0xa0;
    const I32_SUB: u8 = 0x6b;
    let alloc = blaze_own::testing::heap().alloc();

    // 1. Deterministic fuel accounting on a 100-iteration memory-counter loop + tight-fuel refusal.
    let counter_addr = 2080i64;
    let mut loop_body = Vec::new();
    loop_body.extend(i32c(counter_addr));
    loop_body.extend(i32c(100));
    loop_body.extend(I32_STORE);
    loop_body.extend(LOOP);
    loop_body.extend(i32c(counter_addr));
    loop_body.extend(i32c(counter_addr));
    loop_body.extend(LOAD);
    loop_body.extend(i32c(1));
    loop_body.push(I32_SUB);
    loop_body.extend(I32_STORE);
    loop_body.extend(i32c(counter_addr));
    loop_body.extend(LOAD);
    loop_body.extend(BR_IF0);
    loop_body.push(END);

    let store = folder("fast-tier-fuel-nan");
    let runtime = runtime_at(&store).expect("the runtime");
    let loaded = load(&runtime, "fuel-check", &loop_body);
    let vars = env_of("0");
    let first = runtime
        .run(&loaded, script("fuel-check", tree(0, 0), vars.clone()), &as_env(&vars), alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    let second = runtime
        .run(&loaded, script("fuel-check", tree(0, 0), vars.clone()), &as_env(&vars), alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    assert!(first.fuel > 0, "loop must consume non-zero fuel");
    assert_eq!(first.fuel, second.fuel, "fuel consumption must be deterministic across runs");

    // Tightening the budget by 1 unit must stop the exact same script with `ScriptLimit::Fuel`.
    let mut tight = Script::clone(&script("fuel-check", tree(0, 0), vars.clone()));
    tight.limits.fuel = first.fuel.saturating_sub(1);
    let fuel_err = runtime
        .run(&loaded, Arc::new(tight), &as_env(&vars), alloc)
        .err()
        .expect("fuel budget below exact cost must fail");
    assert!(matches!(fuel_err.why, ScriptWhy::Limit(ScriptLimit::Fuel, _)), "{fuel_err}");

    // 2. Memory limit enforcement: growing 1 page succeeds within a 3-page cap, growing 4 fails.
    let mut grow_one = i32c(1);
    grow_one.extend(GROW);
    grow_one.push(DROP);
    let loaded_grow = load(&runtime, "mem-ok", &grow_one);
    let mut capped = Script::clone(&script("mem-ok", tree(0, 0), vars.clone()));
    capped.limits.memory = 3 << 16;
    let mem_ok = runtime
        .run(&loaded_grow, Arc::new(capped), &as_env(&vars), alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(mem_ok.peak_memory, 3 << 16);

    let mut capped_small = Script::clone(&script("mem-over", tree(0, 0), vars.clone()));
    capped_small.limits.memory = 2 << 16;
    let mut grow_trap = LOOP.to_vec();
    grow_trap.extend(i32c(4));
    grow_trap.extend(GROW);
    grow_trap.extend(i32c(-1));
    grow_trap.push(NE);
    grow_trap.extend(BR_IF0);
    grow_trap.push(END);
    grow_trap.push(UNREACHABLE);
    let loaded_over = load(&runtime, "mem-over", &grow_trap);
    let mem_err = runtime
        .run(&loaded_over, Arc::new(capped_small), &as_env(&vars), alloc)
        .err()
        .expect("memory growth past limit must fail");
    assert!(matches!(mem_err.why, ScriptWhy::Limit(ScriptLimit::Memory, _)), "{mem_err}");

    // 3. NaN canonicalization: two distinct non-canonical NaN payloads added to finite values
    //    must both serialize to canonical quiet NaN `0x7ff8_0000_0000_0000` in OUT_DIR/big.
    let nan_buf = 2048i64;
    let nan_iov = 2064i64;
    let mut nan_body = Vec::new();
    // Store f64.add(0x7ff8_0000_0000_0123, 1.0) at nan_buf.
    nan_body.extend(i32c(nan_buf));
    nan_body.push(F64_CONST);
    nan_body.extend_from_slice(&0x7ff8_0000_0000_0123u64.to_le_bytes());
    nan_body.push(F64_CONST);
    nan_body.extend_from_slice(&1.0f64.to_le_bytes());
    nan_body.push(F64_ADD);
    nan_body.extend(F64_STORE);
    // Store f64.add(0xfff8_0000_0000_0456, 0.0) at nan_buf + 8.
    nan_body.extend(i32c(nan_buf + 8));
    nan_body.push(F64_CONST);
    nan_body.extend_from_slice(&0xfff8_0000_0000_0456u64.to_le_bytes());
    nan_body.push(F64_CONST);
    nan_body.extend_from_slice(&0.0f64.to_le_bytes());
    nan_body.push(F64_ADD);
    nan_body.extend(F64_STORE);
    // Populate iovec { ptr: nan_buf, len: 16 } at nan_iov and write it to OUT_DIR/big.
    nan_body.extend(i32c(nan_iov));
    nan_body.extend(i32c(nan_buf));
    nan_body.extend(I32_STORE);
    nan_body.extend(i32c(nan_iov + 4));
    nan_body.extend(i32c(16));
    nan_body.extend(I32_STORE);
    nan_body.extend(open(BIG, 1 | 8, 1 << 6));
    let mut fd = i32c(OPENED);
    fd.extend(LOAD);
    nan_body.extend(write(fd, nan_iov));

    let nan_wasm = wasm(&nan_body);
    let loaded_nan_a = runtime.load("nan-det 0.0.0", &nan_wasm).unwrap_or_else(|e| panic!("{e}"));
    let run_a = runtime
        .run(&loaded_nan_a, script("nan-det", tree(0, 0), vars.clone()), &as_env(&vars), alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    let bytes_a = run_a.outputs.file("big").expect("OUT_DIR/big written");
    let mut canonical_pair = Vec::with_capacity(16);
    canonical_pair.extend_from_slice(&0x7ff8_0000_0000_0000u64.to_le_bytes());
    canonical_pair.extend_from_slice(&0x7ff8_0000_0000_0000u64.to_le_bytes());
    assert_eq!(bytes_a, canonical_pair.as_slice(), "both NaNs must canonicalize to 0x7ff8_0000_0000_0000");

    // Re-loading from the sealed `.cwasm` in a fresh runtime must produce identical NaN bits.
    let runtime_b = runtime_at(&store).expect("second runtime");
    let loaded_nan_b = runtime_b.load("nan-det 0.0.0", &nan_wasm).unwrap_or_else(|e| panic!("{e}"));
    assert!(!loaded_nan_b.compiled, "second runtime must hit sealed .cwasm");
    let run_b = runtime_b
        .run(&loaded_nan_b, script("nan-det", tree(0, 0), vars.clone()), &as_env(&vars), alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(run_b.outputs.file("big"), Some(canonical_pair.as_slice()));
}

/// `.cwasm` trust hardening (Code Review Rule "Trust", Rule 9, Rule 21):
/// - First load compiles and writes `code` + `code.seal` atomically;
/// - Same runtime hits its bounded in-process cache without deserializing again;
/// - Fresh runtime hits the verified sealed `.cwasm` via `deserialize_open_file`;
/// - Missing `.seal`, corrupt `.seal`, mismatched `.seal` key, and truncated `code` are all
///   rejected and cleanly recompiled;
/// - A group/world-writable compiled store directory fails closed with `ScriptWhy::OpenStore`.
#[test]
fn cwasm_seal_hit_in_process_dedup_corrupt_rejection_and_open_store_refusal() {
    let alloc = blaze_own::testing::heap().alloc();
    let store = folder("cwasm-seal");
    let mut body = open(A_TXT, 0, 2);
    body.extend(print_cfg());
    let module_bytes = wasm(&body);
    let vars = env_of("0");

    // 1. Cold compile writes both `code` and `code.seal`.
    let rt1 = runtime_at(&store).expect("rt1");
    let key = rt1.code_key(&module_bytes);
    let entry_dir = store.join("build-script/compiled").join(&key);
    let code_path = entry_dir.join("code");
    let seal_path = entry_dir.join("code.seal");

    let first = rt1.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(first.compiled, "cold load must compile");
    assert!(code_path.is_file(), "compiled code record must exist");
    assert!(seal_path.is_file(), "code.seal must exist after compile");
    let seal_text = fs::read_to_string(&seal_path).expect("read code.seal");
    let code_len = fs::metadata(&code_path).expect("code metadata").len();
    assert!(seal_text.contains(&format!("size {code_len}\n")), "seal missing size: {seal_text:?}");
    assert!(seal_text.contains(&format!("code-key {key}\n")), "seal missing key: {seal_text:?}");
    assert!(seal_text.contains(&format!("code-id {}\n", rt1.code_id())), "seal missing code-id: {seal_text:?}");

    // 2. Same runtime hits in-process dedup cache (even if disk is untouched).
    let dedup = rt1.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(!dedup.compiled, "same ScriptRuntime must hit in-process dedup cache");
    assert_eq!(dedup.sha256, first.sha256);

    // 3. Fresh runtime hits verified sealed `.cwasm` on disk and executes identically.
    let rt2 = runtime_at(&store).expect("rt2");
    let cached = rt2.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(!cached.compiled, "fresh runtime must hit sealed .cwasm on disk");
    let out_cached = rt2
        .run(&cached, script("sealed", tree(0, 0), vars.clone()), &as_env(&vars), alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(out_cached.outputs.cfgs.len(), 1);

    // 4. Missing `code.seal` (simulating crash between renames) -> rejected & recompiled cleanly.
    fs::remove_file(&seal_path).expect("remove code.seal");
    let rt3 = runtime_at(&store).expect("rt3");
    let unsealed = rt3.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(unsealed.compiled, "missing code.seal must reject unsealed code and recompile");
    assert!(seal_path.is_file(), "recompile must restore code.seal");

    // 5. Corrupt `code.seal` (invalid UTF-8 / garbage) -> rejected & recompiled cleanly.
    fs::write(&seal_path, b"corrupt\xff\xfe").expect("write corrupt seal");
    let rt4 = runtime_at(&store).expect("rt4");
    let corrupt_seal = rt4.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(corrupt_seal.compiled, "corrupt code.seal must trigger clean recompile");

    // 6. Mismatched `code-key` in `code.seal` -> rejected & recompiled cleanly.
    fs::write(&seal_path, format!("size {code_len}\ncode-key wrong\nwasm-sha256 wrong\ncode-id wrong\n"))
        .expect("write mismatched seal");
    let rt5 = runtime_at(&store).expect("rt5");
    let wrong_key = rt5.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(wrong_key.compiled, "mismatched code.seal key must trigger clean recompile");

    // 7. Truncated `code` (size mismatch against valid seal) -> rejected & recompiled cleanly.
    let bytes = fs::read(&code_path).expect("read code");
    fs::write(&code_path, &bytes[..bytes.len() - 1]).expect("truncate code");
    let rt6 = runtime_at(&store).expect("rt6");
    let truncated = rt6.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(truncated.compiled, "truncated code must trigger clean recompile");

    // 7b. World-writable `code` file (`0o666`) -> rejected & cleanly recompiled.
    fs::set_permissions(&code_path, Permissions::from_mode(0o666)).expect("chmod 0666");
    let rt6b = runtime_at(&store).expect("rt6b");
    let writable_file = rt6b.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(writable_file.compiled, "group/world-writable code file must trigger clean recompile");

    // Verify subsequent fresh runtime hits the freshly restored sealed record cleanly.
    let rt7 = runtime_at(&store).expect("rt7");
    let restored = rt7.load("sealed 0.0.0", &module_bytes).unwrap_or_else(|e| panic!("{e}"));
    assert!(!restored.compiled, "restored sealed record must be accepted");
    let out_restored = rt7
        .run(&restored, script("sealed", tree(0, 0), vars.clone()), &as_env(&vars), alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(out_restored.outputs.cfgs.len(), 1);

    // 8. Group/world-writable compiled directory must fail closed with `ScriptWhy::OpenStore`.
    let compiled_root = store.join("build-script/compiled");
    let orig_mode = fs::metadata(&compiled_root).expect("dir meta").permissions().mode();
    fs::set_permissions(&compiled_root, Permissions::from_mode(0o777)).expect("chmod 0777");
    let rt8 = runtime_at(&store).expect("rt8");
    let open_err = rt8.load("sealed 0.0.0", &module_bytes).err().expect("world-writable dir must be refused");
    fs::set_permissions(&compiled_root, Permissions::from_mode(orig_mode)).expect("restore perms");
    assert!(
        matches!(open_err.why, ScriptWhy::OpenStore { ref dir, mode } if *dir == compiled_root && mode & 0o022 != 0),
        "expected OpenStore refusal, got: {open_err}"
    );
}

/// Rule 16 & Rule 21: `ScriptSettings::standard()` uses `OptLevel::None` +
/// `RegallocAlgorithm::Backtracking` (never `SinglePass`), and every compiler tier change
/// (`regalloc` or `opt_level`) produces a distinct `code_id` so stale `.cwasm` records can never
/// be loaded across tier changes.
#[test]
fn script_settings_uses_opt_none_backtracking_and_keys_regalloc_into_code_id() {
    use crate::script::ScriptSettings;
    use wasmtime::{Engine, OptLevel, RegallocAlgorithm};

    let std_cfg = ScriptSettings::standard();
    assert_eq!(std_cfg.opt_level, OptLevel::None);
    assert_eq!(std_cfg.regalloc, RegallocAlgorithm::Backtracking);

    let std_engine = Engine::new(&std_cfg.config()).expect("standard engine");
    let std_id = crate::module::hex(&std_cfg.code_id_bytes_with(&std_engine));

    let sp_cfg = ScriptSettings { regalloc: RegallocAlgorithm::SinglePass, ..ScriptSettings::standard() };
    let sp_engine = Engine::new(&sp_cfg.config()).expect("single_pass engine");
    let sp_id = crate::module::hex(&sp_cfg.code_id_bytes_with(&sp_engine));
    assert_ne!(std_id, sp_id, "SinglePass vs Backtracking must produce distinct .cwasm code_ids");

    let speed_cfg = ScriptSettings { opt_level: OptLevel::Speed, ..ScriptSettings::standard() };
    let speed_engine = Engine::new(&speed_cfg.config()).expect("speed engine");
    let speed_id = crate::module::hex(&speed_cfg.code_id_bytes_with(&speed_engine));
    assert_ne!(std_id, speed_id, "OptLevel::None vs OptLevel::Speed must produce distinct .cwasm code_ids");

    let rt = runtime_at(&folder("code-id-check")).expect("runtime");
    assert_eq!(rt.code_id(), std_id, "ScriptRuntime::code_id must match ScriptSettings::standard()");
}
