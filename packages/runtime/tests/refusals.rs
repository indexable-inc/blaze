//! Every compile-time refusal of runtime, compiled by `blaze`: runtime builds with `doctest = false`, so
//! no `compile_fail` example of its docs runs, and this is where each refusal is shown to refuse.
//!
//! `refusals/` holds one tiny crate per refusal, `<name>.rs`, whose first line is
//! `//! refused: <text>`, and its twin `<name>.twin.rs`, the same crate with the refused part
//! removed. Each pair is compiled with `blaze` (`BLAZE_BIN` or `blaze` on `PATH`) against the
//! workspace `runtime`: the refusal must fail with `<text>` in what `blaze` said, and its twin must
//! compile, so a refusal that passes for another reason (a typo, a missing feature) shows as its
//! twin failing.
//!
//! Each compile is built with `blaze build --compile-all` so post-monomorphization `const`
//! assertions are evaluated. Each has a deadline ([`COMPILE_MOST`]); one that passes it is killed
//! and failed, naming its file.

#[path = "support/mod.rs"]
mod support;

use std::{
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};

/// The longest one fixture may take to compile: each is a few lines over an already built runtime.
const COMPILE_MOST: Duration = Duration::from_secs(120);

/// The `blaze` binary to compile each refusal fixture with.
fn blaze_bin() -> String {
    #[expect(clippy::disallowed_methods, reason = "refusal test resolves an explicit blaze binary override from env")]
    if let Ok(path) = std::env::var("BLAZE_BIN") {
        if !path.is_empty() {
            return path;
        }
    }
    "blaze".to_owned()
}

/// The `blaze-runtime` manifest directory.
const MANIFEST_DIR: &str = env!("CARGO_MANIFEST_DIR");

/// The fixtures' directory.
const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/refusals");

/// One refusal and its twin.
struct Fixture {
    name: String,
    refused: PathBuf,
    twin: PathBuf,
    says: String,
}

fn fixtures() -> Vec<Fixture> {
    let mut found = Vec::new();
    let entries = fs::read_dir(FIXTURES).unwrap_or_else(|error| panic!("{FIXTURES}: {error}"));
    for entry in entries {
        let path = entry.unwrap_or_else(|error| panic!("{FIXTURES}: {error}")).path();
        let file = path.file_name().and_then(|it| it.to_str()).unwrap_or_else(|| panic!("{}: not UTF-8", path.display()));
        if file.ends_with(".twin.rs") {
            let refused = path.with_file_name(file.replace(".twin.rs", ".rs"));
            assert!(refused.exists(), "{}: a twin with no refusal beside it ({})", path.display(), refused.display());
            continue;
        }
        let Some(name) = file.strip_suffix(".rs") else {
            panic!("{}: only `<name>.rs` and `<name>.twin.rs` belong in refusals/", path.display());
        };
        let text = fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        let first = text.lines().next().unwrap_or("");
        let Some(says) = first.strip_prefix("//! refused: ") else {
            panic!("{}: its first line is not `//! refused: <text the error must contain>`", path.display());
        };
        let twin = path.with_file_name(format!("{name}.twin.rs"));
        assert!(twin.exists(), "{}: no twin {} with the refused part removed", path.display(), twin.display());
        found.push(Fixture { name: name.to_owned(), refused: path.clone(), twin, says: says.trim().to_owned() });
    }
    found.sort_by(|a, b| a.name.cmp(&b.name));
    found
}

/// Workspace root.
fn workspace_root() -> PathBuf {
    Path::new(MANIFEST_DIR)
        .parent()
        .and_then(Path::parent)
        .expect("packages/runtime sits two levels under workspace root")
        .to_path_buf()
}

struct DirGuard(PathBuf);

impl Drop for DirGuard {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

/// A compile started, and the file its diagnostics go to (a file, not a pipe, so a long answer
/// never blocks the compiler while it is waited for).
struct Started {
    child: Child,
    said: PathBuf,
    dir: PathBuf,
}

/// Compile `file` inside this run's scratch package under `target/`.
fn start(
    blaze: &str,
    root: &Path,
    packages: &Path,
    home: &Path,
    lock_text: &str,
    file: &Path,
    crate_name: &str,
) -> Started {
    let out = packages.join(crate_name);
    let src = out.join("src");
    fs::create_dir_all(&src).unwrap_or_else(|error| panic!("{}: {error}", src.display()));
    let body = fs::read_to_string(file).unwrap_or_else(|error| panic!("{}: {error}", file.display()));
    let mut manifest = format!(
        "[workspace]\n[package]\nname = \"{crate_name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n"
    );
    let mut lock = format!(
        "{lock_text}\n[[package]]\nname = \"{crate_name}\"\nversion = \"0.1.0\"\ndependencies = [\n"
    );
    let mut workspace = String::from("\n[workspace.dependencies]\n");
    let dependencies = body
        .lines()
        .map(|line| line.split_once("//").map_or(line, |(code, _)| code))
        .flat_map(|code| code.split(|c: char| !c.is_ascii_alphanumeric() && c != '_'))
        .filter_map(|word| word.strip_prefix("blaze_"))
        .collect::<std::collections::BTreeSet<_>>();
    for package in dependencies {
        let path = root.join("packages").join(package);
        writeln!(workspace, "blaze-{package} = {{ path = {:?} }}", path).unwrap();
        writeln!(manifest, "blaze-{package}.workspace = true").unwrap();
        writeln!(lock, " \"blaze-{package}\",").unwrap();
    }
    manifest.push_str(&workspace);
    lock.push_str("]\n");
    fs::write(out.join("Cargo.toml"), manifest).unwrap_or_else(|error| panic!("{}: {error}", out.display()));
    fs::write(out.join("Cargo.lock"), lock).unwrap_or_else(|error| panic!("{}: {error}", out.display()));
    let uses_main = body.contains("#[blaze_runtime::main") || body.contains("fn main(");
    let entry = if uses_main {
        body
    } else if body.contains("pub fn run()") {
        format!("{body}\nfn main() {{ run(); }}\n")
    } else {
        format!("{body}\nfn main() {{}}\n")
    };
    fs::write(src.join("main.rs"), entry).unwrap_or_else(|error| panic!("{}: {error}", src.display()));

    let said = out.join("stderr.txt");
    let stderr = fs::File::create(&said).unwrap_or_else(|error| panic!("{}: {error}", said.display()));
    let manifest_rel = out.strip_prefix(root).expect("scratch package under workspace").join("Cargo.toml");
    #[expect(clippy::disallowed_methods, reason = "a test of the compiler's answer runs blaze; the directory is named below")]
    let mut command = Command::new(blaze);
    command
        .current_dir(root)
        .env(blaze_paths::env_vars::BLAZE_HOME, home)
        .args(["build", "--compile-all", "--manifest-path"])
        .arg(&manifest_rel)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(stderr);
    let child = command.spawn().unwrap_or_else(|error| panic!("{blaze}: {error} (compiling {})", file.display()));
    Started { child, said, dir: out }
}

/// Whether the compile passed and what it said, or `None` if it passed its deadline (then it
/// is killed).
fn finish(blaze: &str, started: Started, until: Instant) -> Option<(bool, String)> {
    let Started { mut child, said, dir } = started;
    let out = loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let text = fs::read_to_string(&said).unwrap_or_else(|error| panic!("{}: {error}", said.display()));
                break Some((status.success(), text));
            }
            Ok(None) if Instant::now() >= until => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            Ok(None) => thread::sleep(Duration::from_millis(20)),
            Err(error) => panic!("waiting for {blaze}: {error}"),
        }
    };
    drop(fs::remove_dir_all(&dir));
    out
}

#[test]
fn each_refusal_refuses_and_its_twin_compiles() {
    let blaze = blaze_bin();
    let fixtures = fixtures();
    assert!(!fixtures.is_empty(), "{FIXTURES}: no refusals");
    let root = workspace_root();
    let lock_text = fs::read_to_string(root.join("Cargo.lock"))
        .unwrap_or_else(|error| panic!("{}: {error}", root.join("Cargo.lock").display()));
    let mut failures = String::new();
    // Share a warm store only within this run.
    let base = DirGuard(support::fresh_home("runtime-refusals", true));
    let packages = DirGuard(support::fresh_dir(&root.join("target"), "runtime-refusals"));
    let home = base.0.join("home").join(blaze_paths::home::ROOT);
    let compile = |file: &Path, name: &str| start(&blaze, &root, &packages.0, &home, &lock_text, file, name);
    let at_once = thread::available_parallelism().map_or(1, |it| it.get()).clamp(1, 4);
    for batch in fixtures.chunks(at_once) {
        let started: Vec<_> = batch
            .iter()
            .map(|it| {
                let until = Instant::now() + COMPILE_MOST;
                (
                    it,
                    until,
                    compile(&it.refused, &format!("refused_{}", it.name)),
                    compile(&it.twin, &format!("twin_{}", it.name)),
                )
            })
            .collect();
        for (fixture, until, refused, twin) in started {
            match finish(&blaze, refused, until) {
                None => writeln!(failures, "{}: no answer within {COMPILE_MOST:?}", fixture.refused.display()).unwrap(),
                Some((passed, said)) => {
                    if passed {
                        writeln!(failures, "{}: compiled; it must be refused with {:?}", fixture.refused.display(), fixture.says).unwrap();
                    } else if !said.contains(&fixture.says) {
                        writeln!(failures, "{}: refused, but without {:?}; blaze said:\n{said}", fixture.refused.display(), fixture.says).unwrap();
                    }
                }
            }
            match finish(&blaze, twin, until) {
                None => writeln!(failures, "{}: no answer within {COMPILE_MOST:?}", fixture.twin.display()).unwrap(),
                Some((false, said)) => {
                    writeln!(failures, "{}: the twin did not compile; blaze said:\n{said}", fixture.twin.display()).unwrap();
                }
                Some(_) => {}
            }
        }
    }
    assert!(failures.is_empty(), "against workspace runtime, with {blaze}:\n{failures}");
}
