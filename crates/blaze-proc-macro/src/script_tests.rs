//! Build-script sandbox, git view, and native [`ScriptRuntime`] tests (zero Wasmtime).

use std::{
    fs,
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use blaze_build_script::{
    git,
    key::{CMode, RunLimits},
};

use crate::TestValue;
use crate::{
    script::{ScriptRuntime, ScriptWhy},
    script_sandbox::{GitView, Read, Script, ScriptRoot, Tree, answer_now},
};

const LIMITS: RunLimits = RunLimits { fuel: 500_000, memory: 2 << 20, out_dir_bytes: 4096, out_dir_files: 8, line: 256, output: 1024 };

fn folder(name: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("blaze-script-{name}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).required("a temporary folder");
    path
}

fn tree(a: u8, b: u8) -> Tree {
    Tree::Mem { files: Arc::new(vec![("a.txt".to_owned(), vec![b'a', a]), ("b.txt".to_owned(), vec![b'b', b])]), submodules: Arc::from([]), git: None }
}

fn script(name: &str, tree: Tree, env: Vec<(String, String)>) -> Arc<Script> {
    Arc::new(Script {
        package: format!("{name} 0.0.0"),
        tree,
        root: ScriptRoot::member("").required("the root package"),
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

/// D96: a dependency's script runs in `/package` and a member's in `/workspace/<dir>`, and a
/// member dir that leaves the workspace is refused; the plan as data, nothing run.
#[test]
fn script_root_mounts_a_dependency_at_package_and_a_member_in_its_workspace() {
    let dependency = Script {
        root: ScriptRoot::package(),
        ..Script::clone(&script("dep", Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: None }, Vec::new()))
    };
    assert_eq!(dependency.cwd(), "/package");
    let member = Script { root: ScriptRoot::member("crates/app").required("a plain dir"), ..Script::clone(&dependency) };
    assert_eq!(member.cwd(), "/workspace/crates/app");
    assert_eq!(ScriptRoot::member("").required("the root package").seen().to_string(), "/workspace");
    assert!(ScriptRoot::member("../x").is_err());
    assert_eq!(member.root.git_folder(".").as_deref(), Some("crates/app"));
    assert_eq!(member.root.git_folder("./src//").as_deref(), Some("crates/app/src"));
    assert_eq!(member.root.git_folder("/workspace/./src").as_deref(), Some("src"));
    for invalid in ["", "../other", "/elsewhere/../workspace", "/workspace/../workspace"] {
        assert_eq!(member.root.git_folder(invalid), None);
    }
}

const COMMIT_A: &str = "1939939b0c2d4e6f8a1b3c5d7e9f0a2b4c6d8e0f";
const COMMIT_B: &str = "defa64b2aa11bb22cc33dd44ee55ff6600778899";

/// A checkout written by hand into a fresh folder (never by running `git`): `(path, text)` each.
fn checkout(name: &str, files: &[(&str, &str)]) -> (PathBuf, Tree) {
    let root = folder(name);
    for (path, text) in files {
        let path = root.join(path);
        fs::create_dir_all(path.parent().required("a parent")).required("a folder");
        fs::write(&path, text).required("a fixture file");
    }
    let real = crate::script_sandbox::RealRoot::resolve(&root).required("the fixture's folder resolves");
    (real.path().to_owned(), Tree::Dir(real))
}

/// `git <args>` asked in `folder` of `tree`: the answer's code and output, and the reads.
fn ask(tree: &Tree, folder: &str, args: &[&str]) -> (Result<(i32, String), git::Refused>, Vec<Read>) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut reads = Vec::new();
    let answered = with alloc = alloc { git::answer(git::question(args), folder, tree.vcs(), &mut GitView::new(tree, &mut reads, alloc)) };
    (answered.map(|answer| (answer.code, answer.stdout.as_str().to_owned())), reads)
}

#[cfg(unix)]
#[test]
fn git_view_never_passes_through_a_linked_folder() {
    use std::os::unix::fs::symlink;
    use blaze_build_script::git::GitFiles;
    let alloc = blaze_own::testing::heap().alloc();
    let outside = folder("git-view-outside");
    fs::write(outside.join("secret"), "outside").required("a fixture file");
    let (root, tree) = checkout("git-view-link", &[("inner/f", "inside")]);
    symlink(&outside, root.join("link")).required("a link");
    symlink(outside.join("secret"), root.join("inner/last")).required("a link");
    let mut reads = Vec::new();
    let mut view = GitView::new(&tree, &mut reads, alloc);
    assert_eq!(view.stat("inner/f").map(|stat| (stat.kind, stat.size)), Some((git::FileKind::File, 6)));
    assert_eq!(view.stat("link").map(|stat| stat.kind), Some(git::FileKind::Symlink));
    assert_eq!(view.stat("inner/last").map(|stat| stat.kind), Some(git::FileKind::Symlink));
    assert!(view.stat("link/secret").is_none());
    assert!(view.stat("inner/../link/secret").is_none());
    with alloc = alloc {
        let mut names = crate::guarded::Scratch::new();
        view.list("link", &mut names);
        assert!(names.is_empty());
        view.list("inner", &mut names);
        assert!(names.iter().map(|name| name.as_str()).eq(["f", "last"]));
        let mut bytes = crate::guarded::Scratch::new();
        assert!(!view.read_range("link/secret", 0, 7, &mut bytes));
        assert!(!view.read_range("inner/last", 0, 7, &mut bytes));
        assert!(view.read_range("inner/f", 0, 6, &mut bytes));
        assert_eq!(&bytes[..], b"inside");
    }
}

#[test]
fn streaming_git_answer_matches_the_record_encoding() {
    with alloc = blaze_own::testing::heap().alloc() {
        let answer = git::Answer {
            code: -1,
            stdout: blaze_build_script::guarded::GuardedString::from_str("file\0name"),
            stderr: "failure\n",
        };
        let mut bytes = crate::guarded::Scratch::new();
        answer.digest_bytes(&mut bytes);
        assert_eq!(crate::script_sandbox::answer_digest(&answer), crate::script_sandbox::file_answer(&bytes));
    }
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
    for absent in ["crates/node/.git", "crates/node/.git/HEAD", "crates/.git", ".git/commondir"] {
        assert_eq!(read_of(&reads, absent).map(|read| read.digest), Some(None), "{absent} in {reads:?}");
    }
    let loose = read_of(&reads, ".git/refs/heads/main").required("the loose ref is a read").clone();
    let head_file = read_of(&reads, ".git/HEAD").required("HEAD is a read").clone();
    fs::write(root.join(".git/refs/heads/main"), format!("{COMMIT_B}\n")).required("the new commit");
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
    let absolute = format!("gitdir: {}/main/.git/worktrees/wt\n", root.display());
    fs::write(root.join("wt/.git"), absolute).required("the absolute gitdir");
    assert_eq!(ask(&tree, "wt", &["rev-parse", "HEAD"]).0, Ok((0, format!("{COMMIT_B}\n"))));
    fs::write(root.join("wt/.git"), "gitdir: /elsewhere/.git/worktrees/wt\n").required("a gitdir outside");
    assert_eq!(ask(&tree, "wt", &["rev-parse", "HEAD"]).0, Err(git::Refused::Outside(git::GitFile::Gitdir)));
}

#[test]
fn no_repository_is_gits_own_answer() {
    let alloc = blaze_own::testing::heap().alloc();
    let full = |tree: &Tree, folder: &str, args: &[&str]| {
        let mut reads = Vec::new();
        let answered = with alloc = alloc { git::answer(git::question(args), folder, tree.vcs(), &mut GitView::new(tree, &mut reads, alloc)) };
        let answer = answered.unwrap_or_else(|why| panic!("git {args:?} in {folder:?}: {why}"));
        (answer.code, answer.stdout.as_str().to_owned(), answer.stderr, reads)
    };
    let (_, bare) = checkout("git-none", &[("core/build.rs", "fn main() {}\n")]);
    for args in [&["rev-parse", "--git-dir"][..], &["rev-parse", "--git-common-dir"], &["rev-parse", "HEAD"], &["show", "-s", "--format=%ct", "HEAD"]] {
        let (code, stdout, stderr, reads) = full(&bare, "core", args);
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

    for tree in [&bare, &repo] {
        assert_eq!(ask(tree, "core", &["--version"]).0, Ok((0, format!("{}\n", git::VERSION))));
    }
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
    assert_eq!(ask(&unborn, "", &["describe", "--always", "--dirty"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["describe", "--always", "--dirty=+"]).0, Err(git::Refused::Dirty));
    assert_eq!(ask(&unborn, "", &["describe", "--always", "--tags"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["log", "-1", "--pretty=format:%cI"]).0, Err(git::Refused::NoCommit));
    assert_eq!(ask(&unborn, "", &["log", "-1", "--pretty=format:%an"]).0, Err(git::Refused::Placeholder(*b"an")));
    assert_eq!(ask(&tree(0, 0), "", &["rev-parse", "HEAD"]).0, Ok((128, String::new())));
    assert_eq!(ask(&tree(0, 0), "", &["status", "--porcelain"]).0, Ok((128, String::new())));
    let words = |command: &str| git::shell_git(command, alloc).map(|words| words.iter().map(|w| w.as_str().to_owned()).collect::<Vec<_>>());
    assert_eq!(words("git rev-parse --abbrev-ref --symbolic-full-name HEAD").required("plain"), ["rev-parse", "--abbrev-ref", "--symbolic-full-name", "HEAD"]);
    assert_eq!(words("git log -1 --pretty=format:'%cI'").required("quoted"), ["log", "-1", "--pretty=format:%cI"]);
    assert_eq!(words("git describe --always --tags --match \"tempo/v[0-9]*\"").required("quoted"), ["describe", "--always", "--tags", "--match", "tempo/v[0-9]*"]);
    assert_eq!(git::question(&["status", "--porcelain", "--untracked-files=no"]), git::Question::Status { untracked: false, all: false });
    assert_eq!(git::question(&["status", "--porcelain", "-uno"]), git::Question::Status { untracked: false, all: false });
    assert_eq!(git::question(&["status", "--porcelain", "-uall"]), git::Question::Status { untracked: true, all: true });
    for refused in ["git status; rm -rf /", "git log \"$HOME\"", "git log 'open", "git describe --match v*", "sh -c git"] {
        assert!(words(refused).is_none(), "{refused}");
    }
}

#[test]
fn git_answers_a_fetched_source_from_its_commit() {
    let commit = git::Oid::parse_hex(COMMIT_A.as_bytes()).required("hex");
    let fetched = Tree::Mem { files: Arc::new(vec![("crates/node/core/build.rs".to_owned(), Vec::new())]), submodules: Arc::from([]), git: Some(commit) };
    let (head, reads) = ask(&fetched, "crates/node/core", &["rev-parse", "HEAD"]);
    assert_eq!(head, Ok((0, format!("{COMMIT_A}\n"))));
    assert!(reads.is_empty(), "no `.git` is looked for: {reads:?}");
    assert_eq!(ask(&fetched, "", &["rev-parse", "--is-inside-work-tree"]).0, Ok((0, "true\n".to_owned())));
    assert_eq!(ask(&fetched, "", &["status", "--porcelain"]).0, Ok((0, String::new())));
    assert_eq!(ask(&fetched, "", &["status", "--porcelain", "--untracked-files=no"]).0, Ok((0, String::new())));
    assert_eq!(ask(&fetched, "", &["log", "-1", "--pretty=format:%cI"]).0, Ok((128, String::new())));
    assert_eq!(ask(&fetched, "", &["describe", "--always"]).0, Ok((0, format!("{}\n", &COMMIT_A[..7]))));
    assert_eq!(ask(&fetched, "crates/node/core", &["describe", "--always", "--tags", "--match", "v[0-9]*"]).0, Ok((0, format!("{}\n", &COMMIT_A[..7]))));
    assert_eq!(ask(&fetched, "", &["describe"]).0, Ok((128, String::new())));
    let subject = "git:crates/node/core\nrev-parse HEAD";
    let other = Tree::Mem { files: Arc::new(Vec::new()), submodules: Arc::from([]), git: git::Oid::parse_hex(COMMIT_B.as_bytes()) };
    assert_ne!(answer_now(&fetched, subject), answer_now(&other, subject));
}

#[test]
fn a_git_fact_reruns_its_script_only_when_its_answer_changes() {
    let (root, tree) = checkout("git-cutoff", &[(".git/HEAD", "ref: refs/heads/main\n"), (".git/refs/heads/main", &format!("{COMMIT_A}\n"))]);
    let subject = "git:\nrev-parse HEAD";
    let first = answer_now(&tree, subject).required("a git subject");
    assert!(first.is_some());
    fs::write(root.join(".git/HEAD"), format!("{COMMIT_A}\n")).required("detach");
    assert_eq!(answer_now(&tree, subject), Ok(first));
    fs::write(root.join(".git/HEAD"), format!("{COMMIT_B}\n")).required("move");
    let moved = answer_now(&tree, subject).required("moved git subject");
    assert_ne!(moved, first);
    fs::remove_file(root.join(".git/HEAD")).required("break");
    let broken = answer_now(&tree, subject).required("broken git subject");
    assert_ne!(broken, first);
    assert_ne!(broken, moved);
}

#[test]
#[cfg(unix)]
fn direct_workspace_run_preserves_manifest_and_records_bounded_live_inputs() {
    let (root, tree) = checkout("direct-work", &[("inner/.input", "abc\n"), (".blaze/input", "hidden\n"),
        ("target/CACHEDIR.TAG", "Signature: 8a477f597d28d172789f06886806bc55\n"),
        ("target/input", "built\n")]);
    fs::create_dir(root.join("empty")).required("empty folder");
    use std::os::unix::fs::{PermissionsExt as _, symlink};
    fs::set_permissions(root.join("inner/.input"), fs::Permissions::from_mode(0o755)).required("executable input");
    symlink("inner/.input", root.join("link")).required("file alias");
    symlink("inner", root.join("alias")).required("directory alias");
    symlink(".", root.join("loop")).required("root alias");
    let Tree::Dir(real) = &tree else { panic!("expected a checkout") };
    let exact = crate::script::direct_reads(real, 12).required("exactly twelve reads");
    assert_eq!(exact.len(), 12);
    let input = |rows: &[(crate::script_sandbox::Read, Option<[u8; 32]>)]| {
        let (read, sha) = rows.iter().find(|(read, _)| read.subject == "direct:inner/.input").required("input");
        (read.digest, *sha)
    };
    assert!(matches!(crate::script::direct_reads(real, 11), Err(ScriptWhy::Load(msg)) if msg.contains("READS_CAP")));
    let store = folder("direct-store");
    let (_world, fs_root) = crate::record::native_fs_root_for_test(&store).required("native fs root");
    let rt = ScriptRuntime::new(&store, fs_root).required("runtime");
    let bin = br#"#!/bin/sh
set -eu
test -d empty
test -x inner/.input
read -r hidden < .blaze/input
read -r built < target/input
test "$hidden" = hidden
test "$built" = built
printf '%s' "$CARGO_MANIFEST_DIR" > "$OUT_DIR/root"
read -r value < link
printf '%s' "$value" > "$OUT_DIR/result"
"#;
    let loaded = rt.load("demo", bin).required("stage script");
    let request = script("demo", tree.clone(), vec![("OUT_DIR".to_owned(), "/target/demo/out".to_owned())]);
    let alloc = blaze_own::testing::heap().alloc();
    let env = blaze_build_script::Env { vars: blaze_build_script::guarded::GuardedVec::new_in(alloc) };
    let run = rt.run(&loaded, request.clone(), &env, alloc).required("direct run");
    assert_eq!(run.outputs.file("result"), Some(&b"abc"[..]));
    let subjects: Vec<&str> = run.reads.iter().map(|r| r.subject.as_str()).collect();
    assert_eq!(run.outputs.file("root"), Some(crate::sandbox::os_bytes(root.as_os_str())));
    assert_eq!(subjects, [
        "direct:", "direct:.blaze", "direct:.blaze/input", "direct:alias", "direct:empty",
        "direct:inner", "direct:inner/.input", "direct:link", "direct:loop", "direct:target",
        "direct:target/CACHEDIR.TAG", "direct:target/input",
    ]);
    for read in &run.reads {
        assert_eq!(answer_now(&tree, &read.subject), Ok(read.digest));
    }
    fs::set_permissions(root.join("inner/.input"), fs::Permissions::from_mode(0o644)).required("chmod only");
    let changed = crate::script::direct_reads(real, 12).required("rescan after chmod");
    assert_ne!(input(&exact).0, input(&changed).0);
    assert_ne!(input(&exact).1, input(&changed).1);
    assert_eq!(answer_now(&tree, "direct:inner/.input"), Ok(input(&changed).0));
    fs::set_permissions(root.join("inner/.input"), fs::Permissions::from_mode(0o755)).required("restore mode");
    fs::write(root.join(".blaze/input"), "edited").required("edit hidden input");
    fs::write(root.join("target/input"), "edited").required("edit tagged input");
    fs::write(root.join("inner/.input"), "def\n").required("same length edit");
    fs::write(root.join("empty/new"), "").required("new entry");
    for subject in ["direct:inner/.input", "direct:empty", "direct:.blaze/input", "direct:target/input"] {
        let read = run.reads.iter().find(|r| r.subject == subject).required("tracked input");
        assert_ne!(answer_now(&tree, subject), Ok(read.digest));
    }
    symlink(&store, root.join("escape")).required("outside link");
    assert!(matches!(rt.run(&loaded, request, &env, alloc), Err(e) if matches!(e.why, ScriptWhy::Refused(_))));
    fs::remove_dir_all(root).required("remove workspace");
    fs::remove_dir_all(store).required("remove store");
}

#[test]
fn native_script_runtime_rejects_stale_wasm_stages_and_dedups_and_refuses_open_store() {
    let store = folder("native-script-rt");
    let sim_io = bstd::io::Io::sim(1);
    let sim_root = sim_io.need_fs().required("sim fs").root();
    let rt = ScriptRuntime::new(&store, sim_root).required("native ScriptRuntime");
    assert!(!rt.code_id().is_empty());

    // 1. Stale Wasm bytecode (`\0asm`) is refused cleanly (Rule 3).
    let wasm_err = rt.load("stale 0.1.0", b"\0asm\x01\0\0\0").err().required("wasm magic must be refused");
    assert!(matches!(wasm_err.why, ScriptWhy::Load(ref msg) if msg.contains("WebAssembly")), "{wasm_err}");

    // 2. Native binary bytes stage once, then hit cache without rewriting.
    let bin = b"#!/bin/sh\necho cargo::rustc-cfg=ok\n";
    let first = rt.load("demo 0.1.0", bin).required("stage first");
    assert!(first.compiled, "first load stages binary");
    assert!(first.program.is_file());
    let second = rt.load("demo 0.1.0", bin).required("stage second");
    assert!(!second.compiled, "second load hits staged binary");
    assert_eq!(first.sha256, second.sha256);
    assert_eq!(first.program, second.program);
    assert_eq!(rt.code_key(bin), rt.code_key(bin));

    let mut changed = bin.to_vec();
    changed[0] = b'?';
    fs::write(&first.program, changed).required("same length mutation");
    assert!(rt.load("demo 0.1.0", bin).required("repair stale bytes").compiled);
    assert_eq!(fs::read(&first.program).required("staged bytes"), bin);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&first.program, fs::Permissions::from_mode(0)).required("unreadable cache entry");
        assert!(rt.load("demo 0.1.0", bin).required("repair unreadable entry").compiled);
        assert_eq!(fs::read(&first.program).required("repaired binary"), bin);
        let other = store.join("other");
        fs::rename(&first.program, &other).required("move binary");
        std::os::unix::fs::symlink(&other, &first.program).required("link identical binary");
        assert!(rt.load_path("demo 0.1.0", &first.program).is_err());
        assert!(rt.load("demo 0.1.0", bin).required("replace link").compiled);
        assert!(fs::symlink_metadata(&first.program).required("staged file").is_file());
    }

    // 3. `load_path` refuses stale `.wasm` files on disk and accepts native binaries.
    let loaded_from_path = rt.load_path("demo 0.1.0", &first.program).required("load_path");
    assert_eq!(loaded_from_path.sha256, first.sha256);
    let module = store.join("build-script/modules/demo");
    fs::create_dir_all(&module).required("module directory");
    let script = module.join("script.bin");
    fs::write(&script, bin).required("published script");
    let mut inputs = crate::include_reads::ReadSet::default();
    inputs.record(crate::include_reads::Scope::Workspace, "optional.txt", None).required("workspace miss");
    inputs.write_sidecar(&module, |_| Ok(store.clone())).required("publish inputs");
    let held = rt.load_path("demo 0.1.0", &script).required("unchanged inputs");
    fs::write(store.join("optional.txt"), b"new").required("create workspace input");
    let request = self::script("demo", tree(0, 0), Vec::new());
    assert!(matches!(rt.fresh(&held, request, blaze_ids::ContentId::default(), blaze_own::testing::heap().alloc()),
        Err(e) if matches!(&e.why, ScriptWhy::Load(msg) if msg.contains("optional.txt"))));
    assert!(matches!(rt.load_path("demo 0.1.0", &script),
        Err(e) if matches!(&e.why, ScriptWhy::Load(msg) if msg.contains("optional.txt"))));
    let wasm_file = store.join("stale.wasm");
    fs::write(&wasm_file, b"\0asm\x01\0\0\0").required("write stale wasm");
    assert!(matches!(rt.load_path("stale 0.1.0", &wasm_file), Err(e) if matches!(e.why, ScriptWhy::Load(_))));

    // 4. World-writable store directory is refused with `ScriptWhy::OpenStore`.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let open_root = store.join("build-script/native");
        fs::set_permissions(&open_root, fs::Permissions::from_mode(0o777)).required("chmod 777");
        let open_err = rt.load("demo 0.1.0", b"other-bin").err().required("open store must be refused");
        fs::set_permissions(&open_root, fs::Permissions::from_mode(0o755)).required("restore 755");
        assert!(matches!(open_err.why, ScriptWhy::OpenStore { .. }), "{open_err}");
    }

    let _ = fs::remove_dir_all(Path::new(&store));
}
