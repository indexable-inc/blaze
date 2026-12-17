//! Curriculum sampling. A sample spans one invocation per workspace.

use std::{
    env, fs,
    io::{self, Write as _},
    path::{Path, PathBuf},
    process::Command,
};

use super::{
    BuildMode, CommonOpts, ProfileSummary, Runner, apply_one_line_edit, atomic,
    curriculum::{
        CrateRung, DependencyGraph, FnRung, SCALING_SIZES, WorkspaceTarget, scaling_workspace,
        with_unrelated_padding,
    },
    materialize_workspace, repo_root_from,
    stats::{ScalingPoint, count_f64, summarize_samples},
};
use blaze_lex::{Cpu, DocStyle, FrontmatterAllowed, TokenKind, tokenize};

#[derive(Default)]
pub(super) struct Measurements {
    pub(super) cold: Vec<ProfileSummary>,
    pub(super) warm_noop: Vec<ProfileSummary>,
    pub(super) padded_warm_noop: Vec<ProfileSummary>,
    pub(super) edit_1fn: Vec<ProfileSummary>,
    pub(super) padded_edit: Vec<ProfileSummary>,
}

pub(super) struct Driver<'a> {
    pub(super) checkout: Option<PinnedCheckout>,
    pub(super) runner: &'a Runner,
    pub(super) blaze_bin: &'a Path,
    pub(super) opts: &'a CommonOpts,
    pub(super) root: &'a Path,
    pub(super) samples: usize,
}

struct Target<'a> {
    id: &'a str,
    projects: Vec<Project>,
}

struct Project {
    label: &'static str,
    command_cwd: PathBuf,
    profile_root: PathBuf,
    packages: Vec<String>,
}

impl<'a> Target<'a> {
    fn generated(id: &'a str, dir: &Path) -> Self {
        Self {
            id,
            projects: vec![Project {
                label: "root",
                command_cwd: dir.to_owned(),
                profile_root: dir.to_owned(),
                packages: Vec::new(),
            }],
        }
    }
}

impl Project {
    fn detached(checkout: &Path, group: &WorkspaceTarget) -> Result<Self, String> {
        let command_cwd = checkout.join(group.workspace_rel);
        require_real_path(&command_cwd)?;
        Ok(Self {
            label: if group.workspace_rel.is_empty() { "root" } else { group.workspace_rel },
            command_cwd,
            // The apps member paths widen Blaze's profile anchor to the checkout.
            profile_root: checkout.to_owned(),
            packages: group.packages.iter().map(|&pkg| pkg.to_owned()).collect(),
        })
    }
}

fn register_harness(path: &Path, keys: &[&str], name: &str) -> Result<(), String> {
    require_real_path(path)?;
    let mut text =
        fs::read_to_string(path).map_err(|err| format!("read {}: {err}", path.display()))?;
    // Insert inside the parsed array, preserving comments and any trailing comma.
    let (offset, separator) = blaze_script::toml::with_read(&text, |doc| {
        let mut array = doc.root().get("workspace")?;
        for &key in keys {
            array = array.get(key)?;
        }
        if !array.is_array() {
            return None;
        }
        match array.len().checked_sub(1) {
            Some(last) => Some((array.at(last)?.span().end, ",")),
            None => Some((array.span().start + 1, "")),
        }
    })
    .map_err(|err| format!("{}: {}", path.display(), err.display(&text)))?
    .ok_or_else(|| format!("expected workspace.{} array in {}", keys.join("."), path.display()))?;
    text.insert_str(offset, &format!("{separator}\n    \"{name}\""));
    atomic::write(path, text.as_bytes())
        .map_err(|err| format!("register {name} in {}: {err}", path.display()))
}

/// Install the cold entry point once. Switch to the probe before priming the edit series,
/// so timed edits change only the primary library, never the harness.
fn library_harness(
    project: &mut Project,
    id: &str,
    primary: &str,
    mode: BuildMode,
) -> Result<Option<(PathBuf, String)>, String> {
    let name = format!("__perfladder_harness_{id}_{}", project.label);
    let (dir, relative) = match project.label {
        "root" => (project.command_cwd.join("crates").join(&name), ".."),
        "apps" => (project.command_cwd.join(&name), "../../crates"),
        label => return Err(format!("unsupported harness workspace {label}")),
    };
    // Blaze editions drop explicit blaze-std edges and use the sysroot's std.
    let local_std = project.packages.iter().any(|pkg| pkg == "blaze-std");
    let edition = if local_std { "2024" } else { "blaze-2026.11" };
    let identity = format!("name = \"{name}\"\nversion = \"0.1.0\"\n");
    let mut manifest = format!("[package]\n{identity}edition = \"{edition}\"\n\n[dependencies]\n");
    let lock_path = project.command_cwd.join("Cargo.lock");
    require_real_path(&lock_path)?;
    let mut lock = fs::read_to_string(&lock_path)
        .map_err(|err| format!("read {}: {err}", lock_path.display()))?;
    lock.push_str(&format!("\n[[package]]\n{identity}dependencies = [\n"));
    let mut main = String::from(
        "#[inline(never)]\nfn __perfladder_sink(v: u64) -> u64 { core::hint::black_box(v) }\n\nfn main() {\n    let mut acc = 0u64;\n",
    );
    let finish = "    if __perfladder_sink(acc) == 0xDEAD_BEEF_CAFE_BABE_u64 {\n        core::hint::black_box(());\n    }\n}\n";
    let mut probe = None;
    for pkg in &project.packages {
        let path = project.profile_root.join("crates").join(pkg);
        require_real_path(&path)?;
        lock.push_str(&format!(" \"{pkg}\",\n"));
        manifest.push_str(&format!("{pkg} = {{ path = \"{relative}/{pkg}\" }}\n"));
        // Keep the argument opaque as well so a pure call cannot fold to a literal.
        let (ident, function, argument, projection) = match pkg.as_str() {
            "edition" => ("edition", "is_source_path", r#""src/main.rs""#, ""),
            "blaze-int" => ("blaze_int", "idx", "7u32", " == 7"),
            "blaze-ty" => ("blaze_ty", "effect_ty::EffectSet::from_bits", "1u16", ".bits()"),
            "blaze-effects" => (
                "blaze_effects",
                "EffectEdition::is_pure_by_default",
                "blaze_effects::EffectEdition::Blaze2026_11",
                "",
            ),
            "blaze-fmt" => (
                "blaze_fmt",
                "span::edition::Edition::at_least_rust_2024",
                "blaze_fmt::span::edition::Edition::Edition2024",
                "",
            ),
            "blaze-std" => ("bstd", "ansi::has_ansi", r#""plain""#, ""),
            "blaze-own" => ("blaze_own", "soa::bit_words_for", "65usize", " == 2"),
            "blaze-lir" => (
                "blaze_lir",
                "fuel::FuelConfig::trap_on_param",
                "0u32",
                ".source == blaze_lir::fuel::FuelSource::Param(0)",
            ),
            "blaze-emit" => {
                ("blaze_emit", "Routine::symbol", "blaze_emit::Routine::Memcpy", " == \"memcpy\"")
            }
            other => return Err(format!("no executable harness call for {other}")),
        };
        main.push_str(&format!(
            "    acc = acc.rotate_left(7) ^ u64::from({ident}::{function}(core::hint::black_box({argument})){projection});\n"
        ));
        if pkg == primary {
            probe = Some(format!("acc = acc.rotate_left(7) ^ {ident}::__perfladder_edit_probe();"));
        }
    }
    let src = dir.join("src");
    fs::create_dir(&dir).map_err(|err| format!("mkdir {}: {err}", dir.display()))?;
    fs::create_dir(&src).map_err(|err| format!("mkdir {}: {err}", src.display()))?;
    atomic::write(&dir.join("Cargo.toml"), manifest.as_bytes())
        .map_err(|err| format!("write harness manifest in {}: {err}", dir.display()))?;
    atomic::write(&src.join("main.rs"), format!("{main}{finish}").as_bytes())
        .map_err(|err| format!("write harness in {}: {err}", dir.display()))?;
    let workspace = project.command_cwd.join("Cargo.toml");
    if project.label == "apps" {
        register_harness(&workspace, &["members"], &name)?;
    }
    if local_std {
        register_harness(&workspace, &["metadata", "blaze", "std-allow-rust"], &name)?;
    }
    lock.push_str("]\n");
    atomic::write(&lock_path, lock.as_bytes())
        .map_err(|err| format!("register {name} in {}: {err}", lock_path.display()))?;
    // Check every requested library directly. Build links them through the sole binary.
    if mode == BuildMode::Build {
        project.packages.clear();
    }
    project.packages.push(name);
    Ok(probe.map(|call| (src.join("main.rs"), format!("{main}    {call}\n{finish}"))))
}

impl Driver<'_> {
    fn run(&self, target: &Target<'_>, home: &Path, tag: &str) -> Result<ProfileSummary, String> {
        let run_group = |group: &Project| {
            self.runner.run_blaze(
                self.blaze_bin,
                &group.command_cwd,
                &group.profile_root,
                home,
                self.opts.mode,
                &group.packages,
                self.opts.workers,
                &format!("{}-{tag}-{}", target.id, group.label),
            )
        };
        let Some((first, rest)) = target.projects.split_first() else {
            return Err(format!("{} has no workspace targets", target.id));
        };
        let mut total = run_group(first)?;
        for group in rest {
            total.merge(&run_group(group)?);
        }
        Ok(total)
    }

    pub(super) fn scaling(&self) -> Result<Vec<ScalingPoint>, String> {
        SCALING_SIZES
            .into_iter()
            .map(|n| {
                let id = format!("fn-scale-{n}");
                let workspace = scaling_workspace(n);
                let mut times = Vec::new();
                for index in 0..self.samples {
                    let sample = Scratch::new(&self.root.join(format!("{id}-cold-{index}")))?;
                    materialize_workspace(&sample.project, &workspace)?;
                    let target = Target::generated(&id, &sample.project);
                    times.push(self.run(&target, &sample.home, &format!("cold-{index}"))?.wall_ms);
                    sample.finish()?;
                }
                Ok(ScalingPoint { n: count_f64(n), wall_ms: summarize_samples(&times).p50 })
            })
            .collect()
    }

    // The package index lives in the checkout, outside BLAZE_HOME. Replace both together.
    fn cold_and_noop<'a, T>(
        &self,
        id: &'a str,
        results: &mut Measurements,
        prepare: impl Fn(&Path) -> Result<(Target<'a>, T), String>,
    ) -> Result<(Scratch, Target<'a>, T), String> {
        for index in 0..self.samples {
            let sample = Scratch::new(&self.root.join(format!("{id}-cold-{index}")))?;
            let (target, edit) = prepare(&sample.project)?;
            results.cold.push(self.run(&target, &sample.home, &format!("cold-{index}"))?);
            if index + 1 == self.samples {
                results.warm_noop = self.warm_noops(&target, &sample.home)?;
                return Ok((sample, target, edit));
            }
            sample.finish()?;
        }
        Err(format!("{id} requires at least one cold sample"))
    }

    fn warm_noops(&self, target: &Target<'_>, home: &Path) -> Result<Vec<ProfileSummary>, String> {
        (0..self.samples).map(|warm| self.run(target, home, &format!("noop-{warm}"))).collect()
    }

    fn edits(
        &self,
        target: &Target<'_>,
        home: &Path,
        mut edit: impl FnMut(usize) -> Result<(), String>,
    ) -> Result<Vec<ProfileSummary>, String> {
        (0..self.samples)
            .map(|index| {
                // Generation 1 was already compiled by the warmup.
                edit(index + 2)?;
                self.run(target, home, &format!("edit-{index}"))
            })
            .collect()
    }

    pub(super) fn function(&self, rung: FnRung) -> Result<Measurements, String> {
        let ws = rung.generate();
        let mut results = Measurements::default();
        let (sample, target, ()) = self.cold_and_noop(rung.id(), &mut results, |project| {
            materialize_workspace(project, &ws)?;
            Ok((Target::generated(rung.id(), project), ()))
        })?;
        results.edit_1fn = self.edits(&target, &sample.home, |generation| {
            apply_one_line_edit(&sample.project, &ws.edit_spec, generation)
        })?;
        sample.finish()?;

        let padded = with_unrelated_padding(ws, 50);
        let id = format!("{}-padded", rung.id());
        let sample = Scratch::new(&self.root.join(&id))?;
        materialize_workspace(&sample.project, &padded)?;
        let target = Target::generated(&id, &sample.project);
        self.run(&target, &sample.home, "prime")?;
        // Keep padded waste telemetry separate from the base no-op timings.
        results.padded_warm_noop = self.warm_noops(&target, &sample.home)?;
        results.padded_edit = self.edits(&target, &sample.home, |generation| {
            apply_one_line_edit(&sample.project, &padded.edit_spec, generation)
        })?;
        sample.finish()?;
        Ok(results)
    }

    pub(super) fn crates(
        &self,
        rung: CrateRung,
        repo: &PinnedCheckout,
    ) -> Result<Measurements, String> {
        let spec = rung.spec();
        let mut results = Measurements::default();
        let (sample, target, edit_main) = self.cold_and_noop(spec.id, &mut results, |root| {
            repo.clone_into(root)?;
            let mut projects = Vec::new();
            let mut edit_main = None;
            for group in spec.targets {
                let mut project = Project::detached(root, group)?;
                if rung.library_only()
                    && let Some(edit) =
                        library_harness(&mut project, spec.id, spec.primary, self.opts.mode)?
                {
                    edit_main = Some(edit);
                }
                projects.push(project);
            }
            Ok((Target { id: spec.id, projects }, edit_main))
        })?;
        let src = sample
            .project
            .join(spec.primary_workspace_rel)
            .join("crates")
            .join(spec.primary)
            .join("src");
        let probe = Probe::load(&src)?;
        probe.install(1)?;
        if let Some((path, source)) = edit_main {
            atomic::write(&path, source.as_bytes())
                .map_err(|err| format!("wire harness probe in {}: {err}", path.display()))?;
        }
        self.run(&target, &sample.home, "probe-prime")?;
        results.edit_1fn =
            self.edits(&target, &sample.home, |generation| probe.install(generation))?;
        sample.finish()?;
        Ok(results)
    }
}

fn require_real_path(path: &Path) -> Result<(), String> {
    let actual = path.canonicalize().map_err(|err| format!("resolve {}: {err}", path.display()))?;
    if actual != path {
        return Err(format!("refusing symlink in isolated checkout: {}", path.display()));
    }
    Ok(())
}

fn git_command(repo: &Path) -> Command {
    let mut command = Command::new("git");
    // Hook environments override -C. Never use the invoking repository's index or objects.
    command.env_clear();
    if let Some(path) = env::var_os("PATH") {
        command.env("PATH", path);
    }
    command
        .arg("-C")
        .arg(repo)
        .args(["-c", "core.hooksPath=/dev/null"])
        .args(["-c", "core.fsmonitor=false"])
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_OPTIONAL_LOCKS", "0");
    command
}

fn git(repo: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    git_output(git_command(repo).args(args))
}

fn git_output(command: &mut Command) -> Result<Vec<u8>, String> {
    let output = command.output().map_err(|err| format!("{command:?}: {err}"))?;
    if !output.status.success() {
        return Err(format!(
            "{command:?}: {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(output.stdout)
}

pub(super) struct PinnedCheckout {
    mirror: Scratch,
    commit: String,
}

impl PinnedCheckout {
    pub(super) fn resolve_root(path: Option<&Path>) -> Result<PathBuf, String> {
        let root = match path {
            Some(path) => path.to_owned(),
            None => {
                let cwd = env::current_dir().map_err(|e| format!("resolve checkout: {e}"))?;
                repo_root_from(&cwd)
                    .ok_or_else(|| "no checkout found, pass --repo-root".to_owned())?
            }
        };
        let top = git(&root, &["rev-parse", "--show-toplevel"])?;
        let top = std::str::from_utf8(&top)
            .map_err(|err| format!("read Git toplevel in {}: {err}", root.display()))?;
        let top = top.strip_suffix('\n').unwrap_or(top);
        fs::canonicalize(top).map_err(|e| format!("resolve {top}: {e}"))
    }

    pub(super) fn open(root: &Path, scratch_root: &Path) -> Result<Self, String> {
        if !git(root, &["status", "--porcelain", "--untracked-files=normal"])?.is_empty() {
            return Err(format!(
                "crate-curriculum requires a clean HEAD in {} for its detached checkout",
                root.display()
            ));
        }
        let head = git(root, &["rev-parse", "HEAD"])?;
        let commit = std::str::from_utf8(&head)
            .map_err(|err| format!("read HEAD in {}: {err}", root.display()))?
            .trim()
            .to_owned();
        // Copy objects once, independently of the source's refs, GC and object store.
        let mirror = Scratch::new(&scratch_root.join("pinned-mirror"))?;
        git_output(
            git_command(root)
                .args(["clone", "--no-local", "--no-checkout"])
                .arg(root)
                .arg(&mirror.project),
        )?;
        git(&mirror.project, &["update-ref", "refs/perfladder/pinned", &commit])?;
        Ok(Self { mirror, commit })
    }

    pub(super) fn finish(self) -> Result<(), String> {
        self.mirror.finish()
    }

    pub(super) fn load_graph(&self, scratch: &Path) -> Result<DependencyGraph, String> {
        let tree = Scratch::new(&scratch.join("graph-checkout"))?;
        self.clone_into(&tree.project)?;
        let graph = DependencyGraph::load(&tree.project);
        tree.finish()?;
        graph
    }

    fn clone_into(&self, path: &Path) -> Result<(), String> {
        // The mirror outlives every sample. Share only its pinned object database,
        // keeping the index, working tree and all generated state private.
        git_output(
            git_command(&self.mirror.project)
                .args(["clone", "--shared", "--no-checkout"])
                .arg(&self.mirror.project)
                .arg(path),
        )?;
        git(path, &["checkout", "--detach", &self.commit])?;
        Ok(())
    }
}

// Acquire the parent exclusively before Git starts, so failure during clone or checkout
// leaves only our own files to clean up. No registration in the source repository.
struct Scratch {
    root: Option<PathBuf>,
    project: PathBuf,
    home: PathBuf,
}

impl Scratch {
    fn new(path: &Path) -> Result<Self, String> {
        if !path.is_absolute() {
            return Err(format!("scratch path must be absolute: {}", path.display()));
        }
        fs::create_dir(path).map_err(|err| format!("create {}: {err}", path.display()))?;
        Ok(Self {
            root: Some(path.to_owned()),
            project: path.join("checkout"),
            home: path.join("home"),
        })
    }

    fn remove(&mut self) -> Result<(), String> {
        if let Some(path) = &self.root {
            fs::remove_dir_all(path).map_err(|err| format!("remove {}: {err}", path.display()))?;
            self.root = None;
        }
        Ok(())
    }

    fn finish(mut self) -> Result<(), String> {
        self.remove()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if let Err(err) = self.remove() {
            drop(writeln!(io::stderr().lock(), "remove isolated checkout: {err}"));
        }
    }
}

struct Probe {
    path: PathBuf,
    source: String,
    suffix: String,
}

impl Probe {
    fn load(src: &Path) -> Result<Self, String> {
        // Bootstrap ships both a library and an executable. Exercise the executable.
        let main = src.join("main.rs");
        let binary =
            main.try_exists().map_err(|err| format!("inspect {}: {err}", main.display()))?;
        let path = if binary { main } else { src.join("lib.rs") };
        require_real_path(&path)?;
        let source =
            fs::read_to_string(&path).map_err(|err| format!("read {}: {err}", path.display()))?;
        let (mut source, suffix) =
            prepare_probe(&source, binary).map_err(|err| format!("{}: {err}", path.display()))?;
        source.push_str("\n#[inline(never)]\n#[doc(hidden)]\n");
        if !binary {
            source.push_str("pub ");
        }
        Ok(Self { path, source, suffix })
    }

    fn install(&self, generation: usize) -> Result<(), String> {
        let text = format!(
            "{}fn __perfladder_edit_probe() -> u64 {{ {generation} }}\n{}",
            self.source, self.suffix
        );
        atomic::write(&self.path, text.as_bytes())
            .map_err(|err| format!("install probe in {}: {err}", self.path.display()))
    }
}

/// Split before the entire first top-level attribute group containing a test cfg.
/// For binaries, wire all top-level entry points (including the CLI's Darwin C ABI entry).
/// Lexing skips comments, nested items and the bootstrapper's embedded Rust fixtures.
fn prepare_probe(source: &str, binary: bool) -> Result<(String, String), String> {
    let mut group_start = None;
    let mut cfg_depth = 0;
    let mut previous = "";
    let mut output = String::new();
    let mut prefix = None;
    let mut depth = 0_usize;
    let mut cursor = 0_usize;
    let mut copied = 0;
    let mut after_fn = false;
    let mut main = false;
    let mut wired = false;
    for token in tokenize(source, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = cursor;
        let len = usize::try_from(token.len).map_err(|err| format!("probe token length: {err}"))?;
        cursor = cursor.checked_add(len).ok_or("probe token offset overflow")?;
        if depth == 0
            && matches!(
                token.kind,
                TokenKind::LineComment { doc_style: Some(DocStyle::Outer) }
                    | TokenKind::BlockComment { doc_style: Some(DocStyle::Outer), .. }
            )
        {
            group_start.get_or_insert(start);
        }
        if matches!(
            token.kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        let word = source.get(start..cursor).ok_or("invalid probe token span")?;
        if prefix.is_none() {
            if depth == 0 {
                if word == "#" {
                    group_start.get_or_insert(start);
                } else if word != "[" || previous != "#" {
                    group_start = None;
                }
            } else if let Some(offset) = group_start {
                // Descend through all/any, but skip negations such as not(test).
                if depth == 1 && previous == "cfg" && word == "(" {
                    cfg_depth = 2;
                } else if depth == cfg_depth {
                    if word == "(" && matches!(previous, "all" | "any") {
                        cfg_depth += 1;
                    } else if word == ")" {
                        cfg_depth = if depth == 2 { 0 } else { depth - 1 };
                    } else if word == "test" && matches!(previous, "(" | ",") {
                        output.push_str(
                            source.get(copied..offset).ok_or("invalid test attribute span")?,
                        );
                        prefix = Some(std::mem::take(&mut output));
                        copied = offset;
                        if !binary {
                            break;
                        }
                    }
                }
            }
            previous = word;
        }
        if binary && depth == 0 {
            if after_fn {
                main = word == "main";
            }
            after_fn = word == "fn";
            if token.kind == TokenKind::Semi {
                main = false;
            }
            if token.kind == TokenKind::OpenBrace && main {
                output.push_str(source.get(copied..cursor).ok_or("invalid main span")?);
                output.push_str("\n    core::hint::black_box(__perfladder_edit_probe());\n");
                copied = cursor;
                wired = true;
                main = false;
            }
        }
        if matches!(
            token.kind,
            TokenKind::OpenBrace | TokenKind::OpenParen | TokenKind::OpenBracket
        ) {
            depth += 1;
        } else if matches!(
            token.kind,
            TokenKind::CloseBrace | TokenKind::CloseParen | TokenKind::CloseBracket
        ) {
            depth = depth.checked_sub(1).ok_or("unbalanced delimiters in probe source")?;
        }
    }
    if binary && !wired {
        return Err("cannot wire edit probe: missing top-level fn main body".to_owned());
    }
    output.push_str(source.get(copied..).ok_or("invalid main suffix")?);
    Ok(match prefix {
        Some(before_tests) => (before_tests, output),
        None => (output, String::new()),
    })
}

#[cfg(test)]
mod tests {
    use super::{
        BuildMode, CrateRung, PinnedCheckout, Probe, Scratch, git, git_command, prepare_probe,
    };
    use blaze_script::TempDir;
    use std::{fs, path::Path};

    #[test]
    fn c1_apps_runs_in_apps_and_profiles_in_checkout() -> Result<(), String> {
        let temp = TempDir::new("perfladder-apps-").map_err(|e| e.to_string())?;
        let checkout = temp.path().canonicalize().map_err(|e| e.to_string())?;
        let apps = checkout.join("apps");
        fs::create_dir(&apps).map_err(|e| e.to_string())?;
        let group = CrateRung::C1
            .spec()
            .targets
            .iter()
            .find(|group| group.workspace_rel == "apps")
            .ok_or("missing C1 apps")?;
        let project = super::Project::detached(&checkout, group)?;
        assert_eq!(project.command_cwd, apps);
        assert_eq!(project.profile_root, checkout);
        assert_eq!(project.packages, ["blaze-fmt"]);
        Ok(())
    }

    #[test]
    fn library_modes_use_detached_dependencies_and_one_reachable_probe() -> Result<(), String> {
        for mode in [BuildMode::Check, BuildMode::Build] {
            check_library_mode(mode)?;
        }
        Ok(())
    }

    fn check_library_mode(mode: BuildMode) -> Result<(), String> {
        use blaze_script::toml;

        let temp = TempDir::new("perfladder-harness-").map_err(|e| e.to_string())?;
        let root = temp.path().canonicalize().map_err(|e| e.to_string())?;
        let checkout = root.join("detached checkout");
        fs::create_dir_all(checkout.join("apps")).map_err(|e| e.to_string())?;
        let root_manifest = checkout.join("Cargo.toml");
        let root_text = "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"apps\"]\n\n[workspace.metadata.blaze]\nstd-allow-rust = [\"existing\",]\n";
        fs::write(&root_manifest, root_text).map_err(|e| e.to_string())?;
        let apps_manifest = checkout.join("apps/Cargo.toml");
        fs::write(&apps_manifest, "[workspace]\nmembers = [\n    \"../crates/blaze-fmt\",\n]\n")
            .map_err(|e| e.to_string())?;
        let mut root_lock = String::from("version = 4\n# root\n");
        let mut apps_lock = String::from("version = 4\n# apps\n");
        fs::write(checkout.join("Cargo.lock"), &root_lock).map_err(|e| e.to_string())?;
        fs::write(checkout.join("apps/Cargo.lock"), &apps_lock).map_err(|e| e.to_string())?;
        let mut expected_root = root_text.to_owned();
        for rung in [CrateRung::C0, CrateRung::C1, CrateRung::C2, CrateRung::C3] {
            assert!(rung.library_only());
            let spec = rung.spec();
            let mut probes = 0;
            for group in spec.targets {
                for pkg in group.packages {
                    fs::create_dir_all(checkout.join("crates").join(pkg))
                        .map_err(|e| e.to_string())?;
                }
                let mut project = super::Project::detached(&checkout, group)?;
                let edit = super::library_harness(&mut project, spec.id, spec.primary, mode)?;
                let name = format!("__perfladder_harness_{}_{}", spec.id, project.label);
                let mut expected_packages = match mode {
                    BuildMode::Check => group.packages.to_vec(),
                    BuildMode::Build => Vec::new(),
                };
                expected_packages.push(name.as_str());
                assert_eq!(project.packages, expected_packages);
                assert_eq!(project.command_cwd, checkout.join(group.workspace_rel));
                assert_eq!(project.profile_root, checkout);
                let lock =
                    if group.workspace_rel.is_empty() { &mut root_lock } else { &mut apps_lock };
                let dependencies = group.packages.join("\",\n \"");
                lock.push_str(&format!(
                    "\n[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\ndependencies = [\n \"{dependencies}\",\n]\n"
                ));
                for (path, expected) in
                    [("Cargo.lock", &root_lock), ("apps/Cargo.lock", &apps_lock)]
                {
                    let actual =
                        fs::read_to_string(checkout.join(path)).map_err(|e| e.to_string())?;
                    assert_eq!(&actual, expected);
                    toml::parse(&actual).map_err(|e| e.display(&actual).to_string())?;
                }
                let dir = if group.workspace_rel.is_empty() {
                    checkout.join("crates").join(&name)
                } else {
                    let text = fs::read_to_string(&apps_manifest).map_err(|e| e.to_string())?;
                    let doc = toml::parse(&text).map_err(|e| e.display(&text).to_string())?;
                    let members = doc
                        .get("workspace")
                        .and_then(|ws| ws.get("members"))
                        .and_then(toml::Value::as_list)
                        .ok_or("missing apps members")?;
                    assert_eq!(
                        members.iter().filter_map(toml::Value::as_str).collect::<Vec<_>>(),
                        ["../crates/blaze-fmt", name.as_str()]
                    );
                    checkout.join("apps").join(&name)
                };
                let text = fs::read_to_string(dir.join("Cargo.toml")).map_err(|e| e.to_string())?;
                let doc = toml::parse(&text).map_err(|e| e.display(&text).to_string())?;
                let package = doc.get("package").ok_or("missing harness package")?;
                assert_eq!(package.get("name").and_then(toml::Value::as_str), Some(name.as_str()));
                assert_eq!(package.get("version").and_then(toml::Value::as_str), Some("0.1.0"));
                assert_eq!(
                    package.get("edition").and_then(toml::Value::as_str),
                    Some(if rung == CrateRung::C2 { "2024" } else { "blaze-2026.11" })
                );
                let deps = doc.get("dependencies").ok_or("missing harness dependencies")?;
                let cold =
                    fs::read_to_string(dir.join("src/main.rs")).map_err(|e| e.to_string())?;
                let mut expected = String::from(
                    "#[inline(never)]\nfn __perfladder_sink(v: u64) -> u64 { core::hint::black_box(v) }\n\nfn main() {\n    let mut acc = 0u64;\n",
                );
                let finish = "    if __perfladder_sink(acc) == 0xDEAD_BEEF_CAFE_BABE_u64 {\n        core::hint::black_box(());\n    }\n}\n";
                if rung == CrateRung::C2 {
                    expected_root = root_text
                        .replace("[\"existing\",]", &format!("[\"existing\",\n    \"{name}\",]"));
                }
                for &pkg in group.packages {
                    let dep = deps.get(pkg).ok_or_else(|| format!("missing {pkg}"))?;
                    assert!(dep.get("package").is_none());
                    let path =
                        dep.get("path").and_then(toml::Value::as_str).ok_or("missing path")?;
                    assert!(Path::new(path).is_relative());
                    assert_eq!(
                        path,
                        if group.workspace_rel.is_empty() {
                            format!("../{pkg}")
                        } else {
                            format!("../../crates/{pkg}")
                        }
                    );
                    assert_eq!(
                        dir.join(path).canonicalize().map_err(|e| e.to_string())?,
                        checkout.join("crates").join(pkg)
                    );
                    let call = match pkg {
                        "edition" => {
                            r#"edition::is_source_path(core::hint::black_box("src/main.rs"))"#
                        }
                        "blaze-int" => "blaze_int::idx(core::hint::black_box(7u32)) == 7",
                        "blaze-ty" => {
                            "blaze_ty::effect_ty::EffectSet::from_bits(core::hint::black_box(1u16)).bits()"
                        }
                        "blaze-effects" => {
                            "blaze_effects::EffectEdition::is_pure_by_default(core::hint::black_box(blaze_effects::EffectEdition::Blaze2026_11))"
                        }
                        "blaze-fmt" => {
                            "blaze_fmt::span::edition::Edition::at_least_rust_2024(core::hint::black_box(blaze_fmt::span::edition::Edition::Edition2024))"
                        }
                        "blaze-std" => r#"bstd::ansi::has_ansi(core::hint::black_box("plain"))"#,
                        "blaze-own" => {
                            "blaze_own::soa::bit_words_for(core::hint::black_box(65usize)) == 2"
                        }
                        "blaze-lir" => {
                            "blaze_lir::fuel::FuelConfig::trap_on_param(core::hint::black_box(0u32)).source == blaze_lir::fuel::FuelSource::Param(0)"
                        }
                        "blaze-emit" => {
                            "blaze_emit::Routine::symbol(core::hint::black_box(blaze_emit::Routine::Memcpy)) == \"memcpy\""
                        }
                        other => return Err(format!("unexpected library {other}")),
                    };
                    expected
                        .push_str(&format!("    acc = acc.rotate_left(7) ^ u64::from({call});\n"));
                }
                assert_eq!(cold, format!("{expected}{finish}"));
                assert_eq!(edit.is_some(), group.packages.contains(&spec.primary));
                if let Some((main, source)) = edit {
                    assert_eq!(main, dir.join("src/main.rs"));
                    let primary = spec.primary.replace('-', "_");
                    assert_eq!(
                        source,
                        format!(
                            "{expected}    acc = acc.rotate_left(7) ^ {primary}::__perfladder_edit_probe();\n{finish}"
                        )
                    );
                    probes += 1;
                }
            }
            assert_eq!(probes, 1);
            assert_eq!(
                fs::read_to_string(&root_manifest).map_err(|e| e.to_string())?,
                expected_root
            );
        }
        assert!(!CrateRung::C4.library_only() && !CrateRung::C5.library_only());
        Ok(())
    }

    #[test]
    fn git_ignores_inherited_repository_selection() {
        let command = git_command(Path::new("."));
        assert!(command.get_args().any(|arg| arg == "core.fsmonitor=false"));
        for (key, value) in command.get_envs() {
            assert!(matches!(
                key.to_str(),
                Some("PATH" | "GIT_CONFIG_NOSYSTEM" | "GIT_CONFIG_GLOBAL" | "GIT_OPTIONAL_LOCKS")
            ));
            assert!(value.is_some());
        }
    }

    #[test]
    fn mirror_retains_pinned_commit_after_source_reset() -> Result<(), Box<dyn std::error::Error>> {
        let temp = TempDir::new("perfladder-reset-")?;
        let root = temp.path().canonicalize()?;
        let repo = root.join("source");
        fs::create_dir(&repo)?;
        git(&repo, &["init"])?;
        git(&repo, &["config", "user.name", "Test"])?;
        git(&repo, &["config", "user.email", "test@example.invalid"])?;
        for content in ["parent", "pinned"] {
            fs::write(repo.join("fixture"), content)?;
            git(&repo, &["add", "fixture"])?;
            git(&repo, &["commit", "-m", content])?;
        }
        let head = git(&repo, &["rev-parse", "HEAD"])?;
        let pinned = PinnedCheckout::open(&repo, &root)?;
        assert_eq!(git(&pinned.mirror.project, &["rev-parse", "refs/perfladder/pinned"])?, head);
        git(&repo, &["reset", "--hard", "HEAD^"])?;
        assert_ne!(git(&repo, &["rev-parse", "HEAD"])?, head);
        for name in ["after-reset", "without-source"] {
            let sample = Scratch::new(&root.join(name))?;
            pinned.clone_into(&sample.project)?;
            assert_eq!(git(&sample.project, &["rev-parse", "HEAD"])?, head);
            assert_eq!(fs::read_to_string(sample.project.join("fixture"))?, "pinned");
            sample.finish()?;
            if name == "after-reset" {
                fs::rename(&repo, root.join("moved"))?;
            }
        }
        pinned.finish()?;
        assert!(!root.join("pinned-mirror").try_exists()?);
        Ok(())
    }

    #[test]
    fn reachable_probes_only_edit_the_isolated_checkout() -> Result<(), String> {
        use std::{collections::BTreeMap, path::PathBuf, time::SystemTime};

        type Snapshot = BTreeMap<PathBuf, (SystemTime, Vec<u8>)>;
        fn snapshot(root: &Path) -> Result<Snapshot, String> {
            let mut pending = vec![root.to_owned()];
            let mut entries = BTreeMap::new();
            while let Some(path) = pending.pop() {
                let meta = path.symlink_metadata().map_err(|err| err.to_string())?;
                let bytes = if meta.is_dir() {
                    for entry in fs::read_dir(&path).map_err(|err| err.to_string())? {
                        pending.push(entry.map_err(|err| err.to_string())?.path());
                    }
                    Vec::new()
                } else {
                    fs::read(&path).map_err(|err| err.to_string())?
                };
                entries.insert(path, (meta.modified().map_err(|err| err.to_string())?, bytes));
            }
            Ok(entries)
        }
        let temp = TempDir::new("perfladder-probe-").map_err(|err| err.to_string())?;
        let root = temp.path().canonicalize().map_err(|err| err.to_string())?;
        let repo = root.join("source");
        let checkout = root.join("detached");
        let lib = "#![no_std]\r\n// no final newline";
        let binary = "const X: &str = \"fn main() {}\";\nfn main() -> i32 { 0 }\n";
        let files = [
            ("lib/lib.rs", lib),
            ("bin/main.rs", binary),
            ("bin/lib.rs", lib),
            ("crates/bootstrap/Cargo.toml", "[package]\nname = \"blaze-bootstrap\"\n"),
        ];
        for (name, text) in files {
            let path = repo.join(name);
            fs::create_dir_all(path.parent().ok_or("missing source directory")?)
                .map_err(|err| err.to_string())?;
            fs::write(path, text).map_err(|err| err.to_string())?;
        }
        git(&repo, &["init"])?;
        git(&repo, &["add", "."])?;
        let commit = || {
            git(
                &repo,
                &[
                    "-c",
                    "user.name=Test",
                    "-c",
                    "user.email=test@example.invalid",
                    "commit",
                    "--all",
                    "--no-gpg-sign",
                    "-m",
                    "fixture",
                ],
            )
        };
        commit()?;
        let original = snapshot(&repo)?;
        let untouched = || -> Result<(), String> {
            assert!(!repo.join(".git/worktrees").try_exists().map_err(|err| err.to_string())?);
            assert_eq!(snapshot(&repo)?, original);
            Ok(())
        };
        let source = PinnedCheckout::resolve_root(Some(&repo.join("lib")))?;
        assert_eq!(source, repo);
        let pinned = PinnedCheckout::open(&source, &root)?;
        let opts = super::CommonOpts { work_dir: Some(root.clone()), ..Default::default() };
        let ladder =
            crate::LadderOpts { report_dir: Some(repo.join("output")), ..Default::default() };
        assert!(
            crate::validate_crate_destinations(&source, &opts, &ladder)
                .is_err_and(|err| err.contains("--report-dir"))
        );
        assert!(Scratch::new(Path::new("relative")).is_err_and(|err| err.contains("absolute")));
        {
            let tree = Scratch::new(&checkout)?;
            pinned.clone_into(&tree.project)?;
            untouched()?;
            assert!(tree.project.join(".git").is_dir());
            assert_eq!(git(&tree.project, &["rev-parse", "--abbrev-ref", "HEAD"])?, b"HEAD\n");
            for dir in ["lib", "bin"] {
                let probe = Probe::load(&tree.project.join(dir))?;
                assert!(probe.path.starts_with(&checkout));
                probe.install(1)?;
                let primed = fs::read_to_string(&probe.path).map_err(|err| err.to_string())?;
                if dir == "lib" {
                    assert!(primed.contains(
                        "#[inline(never)]\n#[doc(hidden)]\npub fn __perfladder_edit_probe()"
                    ));
                } else {
                    assert!(primed.contains(
                        "fn main() -> i32 {\n    core::hint::black_box(__perfladder_edit_probe());"
                    ));
                    assert!(primed.contains("\"fn main() {}\""));
                }
                assert!(primed.ends_with("fn __perfladder_edit_probe() -> u64 { 1 }\n"));
                probe.install(2)?;
                let edited = fs::read_to_string(&probe.path).map_err(|err| err.to_string())?;
                assert_eq!(edited, primed.replace("{ 1 }", "{ 2 }"));
                for (name, original) in files {
                    assert_eq!(
                        fs::read(repo.join(name)).map_err(|err| err.to_string())?,
                        original.as_bytes()
                    );
                }
            }
            let index = tree.project.join(".blaze/records/pkg-index");
            fs::create_dir_all(&index).map_err(|err| err.to_string())?;
            fs::create_dir(&tree.home).map_err(|err| err.to_string())?;
            tree.finish()?;
        }
        assert!(!checkout.try_exists().map_err(|err| err.to_string())?);
        untouched()?;
        {
            let tree = Scratch::new(&checkout)?;
            pinned.clone_into(&tree.project)?;
            assert!(
                !tree
                    .project
                    .join(".blaze/records/pkg-index")
                    .try_exists()
                    .map_err(|err| err.to_string())?
            );
            assert!(!tree.home.try_exists().map_err(|err| err.to_string())?);
            assert!(Scratch::new(&checkout).is_err());
            assert!(tree.project.is_dir());
            untouched()?;
            // Dropping without finish must also clean up the clone.
        }
        assert!(!checkout.try_exists().map_err(|err| err.to_string())?);
        untouched()?;
        fs::write(repo.join("lib/lib.rs"), "dirty").map_err(|err| err.to_string())?;
        assert!(PinnedCheckout::open(&repo, &root).is_err_and(|e| e.contains("clean HEAD")));
        // Move HEAD between rungs. The second checkout must still have the original source.
        fs::write(repo.join("crates/bootstrap/Cargo.toml"), "invalid manifest")
            .map_err(|err| err.to_string())?;
        commit()?;
        let moved = snapshot(&repo)?;
        let graph = pinned.load_graph(&root)?;
        assert_eq!(graph.closure_crates(CrateRung::C4.spec())?, 1);
        assert!(!root.join("graph-checkout").try_exists().map_err(|err| err.to_string())?);
        let fail_after_install = || -> Result<(), String> {
            let tree = Scratch::new(&checkout)?;
            pinned.clone_into(&tree.project)?;
            let probe = Probe::load(&tree.project.join("lib"))?;
            assert!(probe.source.starts_with(lib));
            probe.install(1)?;
            Err("injected probe failure".to_owned())
        };
        assert_eq!(fail_after_install(), Err("injected probe failure".to_owned()));
        assert!(!checkout.try_exists().map_err(|err| err.to_string())?);
        assert_eq!(snapshot(&repo)?, moved);
        assert_eq!(
            fs::read_to_string(repo.join("lib/lib.rs")).map_err(|err| err.to_string())?,
            "dirty"
        );
        drop(pinned);
        assert!(!root.join("pinned-mirror").try_exists().map_err(|err| err.to_string())?);
        Ok(())
    }

    #[test]
    fn library_probe_precedes_top_level_test_module() -> Result<(), String> {
        let temp = TempDir::new("perfladder-test-module-").map_err(|e| e.to_string())?;
        let src = temp.path().canonicalize().map_err(|e| e.to_string())?;
        let prefix = "//! Inner docs\n// #[cfg(test)]\nconst S: &str = \"#[cfg(test)]\";\n\
            #[cfg(all(not(test), unix))]\nmod nested { #[cfg(test)] mod tests {} }\n";
        for suffix in [
            "#[cfg(test)] mod tests {}",
            "#[cfg( /* comment */ test )]\nmod tests {}",
            "#[cfg(all(test, not(mblaze)))]\nmod tests {}",
            "/// Tests\n#[warn(dead_code)]\n#[cfg(any(unix, test))]\nmod tests {}",
            "#[warn(dead_code)]\n/** Tests */\n#[cfg(all(not(mblaze), any(test, unix)))]\nmod run_tests {}",
        ] {
            let path = src.join("lib.rs");
            fs::write(&path, format!("{prefix}{suffix}")).map_err(|e| e.to_string())?;
            Probe::load(&src)?.install(7)?;
            assert_eq!(
                fs::read_to_string(&path).map_err(|e| e.to_string())?,
                format!(
                    "{prefix}\n#[inline(never)]\n#[doc(hidden)]\npub fn __perfladder_edit_probe() -> u64 {{ 7 }}\n{suffix}"
                )
            );
        }
        Ok(())
    }

    #[test]
    fn binary_probe_precedes_top_level_test_module() -> Result<(), String> {
        let temp = TempDir::new("perfladder-binary-test-module-").map_err(|e| e.to_string())?;
        let src = temp.path().canonicalize().map_err(|e| e.to_string())?;
        let path = src.join("main.rs");
        fs::write(&path, "fn main() {}\n#[cfg(test)] mod tests {}").map_err(|e| e.to_string())?;
        Probe::load(&src)?.install(7)?;
        assert_eq!(
            fs::read_to_string(&path).map_err(|e| e.to_string())?,
            "fn main() {\n    core::hint::black_box(__perfladder_edit_probe());\n}\n\n#[inline(never)]\n#[doc(hidden)]\nfn __perfladder_edit_probe() -> u64 { 7 }\n#[cfg(test)] mod tests {}"
        );
        Ok(())
    }

    #[test]
    fn wire_every_platform_entry_but_never_nested_or_quoted_mains() -> Result<(), String> {
        assert!(prepare_probe("mod tests { fn main() {} }\n// fn main() {}", true).is_err());
        let (text, _) =
            prepare_probe("fn main() {}\nextern \"C\" fn main(argc:i32) -> i32 { argc }", true)?;
        assert_eq!(
            text.matches("\n    core::hint::black_box(__perfladder_edit_probe());").count(),
            2
        );
        Ok(())
    }
}
