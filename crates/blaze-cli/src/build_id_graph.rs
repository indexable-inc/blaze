//! Workspace inputs for the CLI's stage identities. Shared by the build script
//! and the CLI's live graph tests. Bootstrap resolves this without dependencies.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt, fs, io,
    path::{Path, PathBuf},
};

pub enum StageGraphError {
    Io(io::Error),
    Manifest(PathBuf),
    InvalidPath(PathBuf),
    MissingCrate(String),
    MissingDriver(&'static str),
    Source(PathBuf, io::Error),
}

impl fmt::Debug for StageGraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => fmt::Debug::fmt(error, f),
            Self::Manifest(path) => f.debug_tuple("InvalidManifest").field(path).finish(),
            Self::InvalidPath(path) => f.debug_tuple("InvalidPath").field(path).finish(),
            Self::MissingCrate(name) => f.debug_tuple("MissingCrate").field(name).finish(),
            Self::MissingDriver(path) => f.debug_tuple("MissingDriver").field(path).finish(),
            Self::Source(path, error) => f.debug_tuple("ReadSource").field(path).field(error).finish(),
        }
    }
}

impl From<io::Error> for StageGraphError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

pub struct StageSpec {
    pub name: &'static str,
    pub env_var: &'static str,
    pub domain_tag: &'static str,
    pub root_crates: &'static [&'static str],
    pub cli_driver_files: &'static [&'static str],
}

const SCRIPT_FILES: &[&str] = &[
    "crates/blaze-cli/src/build_id_graph.rs",
    "crates/blaze-cli/src/engine_scripts.rs",
    "crates/blaze-cli/src/engine_script_reads.rs",
    "crates/blaze-cli/src/scripts.rs",
    "crates/blaze-cli/src/script_modules.rs",
    "crates/blaze-cli/src/macros.rs",
    "crates/blaze-cli/src/macro_files.rs",
    "crates/blaze-cli/src/proc_runner.rs",
    "crates/blaze-cli-core/src/proc_env.rs",
    "crates/blaze-cli-core/src/proc_callers.rs",
    "crates/blaze-cli/src/probe_checker.rs",
    "crates/blaze-cli/src/native_module_compile.rs",
    "crates/blaze-cli/src/sdk.rs",
    "crates/blaze-cli-source/src/sdk.rs",
    "crates/blaze-driver/src/edition.rs",
];

pub const SPECS: &[StageSpec] = &[
    StageSpec {
        name: "units",
        env_var: "BLAZE_STAGE_UNITS_DIGEST",
        domain_tag: "blaze-cli stage units",
        root_crates: &["blaze-manifest", "blaze-unit-graph", "blaze-fetch", "blaze-run", "blaze-drive", "blaze-paths", "blaze-toolchain", "blaze-world"],
        cli_driver_files: &[
            "crates/blaze-cli/src/units.rs",
            "crates/blaze-cli/src/engine_units.rs",
            "crates/blaze-cli/src/graph.rs",
            "crates/blaze-cli-inputs/src/graph_payload.rs",
            "crates/blaze-cli/src/fetch.rs",
            "crates/blaze-cli/src/engine_plan_cfg.rs",
            "crates/blaze-driver/src/edition.rs",
            "crates/blaze-driver/src/plan_cfg.rs",
            "crates/blaze-cli/src/engine_script_reads.rs",
            "crates/blaze-cli/src/test_args.rs",
            "crates/blaze-cli/src/test_drive.rs",
            "crates/blaze-cli/src/test_loop.rs",
            "crates/blaze-cli/src/test_cache.rs",
            "crates/blaze-cli/src/test_run.rs",
            "crates/blaze-cli/src/test_suite_cache.rs",
        ],
    },
    StageSpec {
        name: "lowering",
        env_var: "BLAZE_STAGE_LOWERING_DIGEST",
        domain_tag: "blaze-cli stage lowering",
        root_crates: &["blaze-zir", "parser", "blaze-lex", "blaze-surface", "edition"],
        cli_driver_files: &[],
    },
    StageSpec {
        name: "expander",
        env_var: "BLAZE_STAGE_EXPANDER_DIGEST",
        domain_tag: "blaze-cli stage expander",
        root_crates: &["blaze-expand", "blaze-scope", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/macros.rs",
            "crates/blaze-cli/src/names.rs",
            "crates/blaze-cli/src/names/scope.rs",
            "crates/blaze-cli/src/proc_runner.rs",
            "crates/blaze-cli-core/src/proc_env.rs",
            "crates/blaze-cli-core/src/proc_callers.rs",
            "crates/blaze-cli/src/macro_files.rs",
        ],
    },
    StageSpec {
        name: "file-items",
        env_var: "BLAZE_STAGE_FILE_ITEMS_DIGEST",
        domain_tag: "blaze-cli stage file-items",
        root_crates: &["blaze-zir", "blaze-lex", "blaze-surface", "blaze-scope", "blaze-drive", "blaze-lint"],
        cli_driver_files: &[
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli-inputs/src/data_include.rs",
            "crates/blaze-cli/src/lints.rs",
            "crates/blaze-cli-lint/src/lints.rs",
            "crates/blaze-cli/src/engine_tasks.rs",
            "crates/blaze-cli/src/engine_outlines.rs",
            "crates/blaze-cli/src/sweep.rs",
            "crates/blaze-cli/src/multi_target.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    StageSpec {
        name: "lint",
        env_var: "BLAZE_STAGE_LINT_DIGEST",
        domain_tag: "blaze-cli stage lint",
        root_crates: &["blaze-lint", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_lints.rs",
            "crates/blaze-cli/src/lints.rs",
            "crates/blaze-cli-lint/src/lints.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    // The narrow native_links::scope_table root is reflected in producers.rs.
    StageSpec {
        name: "names",
        env_var: "BLAZE_STAGE_NAMES_DIGEST",
        domain_tag: "blaze-cli stage names",
        root_crates: &["blaze-scope", "blaze-world", "blaze-expand", "blaze-drive", "blaze-native", "blaze-build-script"],
        cli_driver_files: &[
            "crates/blaze-cli/src/names.rs",
            "crates/blaze-cli/src/names/scope.rs",
            "crates/blaze-cli-records/src/sections.rs",
            "crates/blaze-cli-records/src/expansion_texts.rs",
            "crates/blaze-cli/src/names/failed_call.rs",
            "crates/blaze-cli/src/names/include_outside.rs",
            "crates/blaze-cli/src/names/module_missing.rs",
            "crates/blaze-cli/src/names/test_marks.rs",
            "crates/blaze-cli/src/engine_names.rs",
            "crates/blaze-cli/src/engine_scope_reads.rs",
            "crates/blaze-cli/src/run_names.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    StageSpec {
        name: "heads",
        env_var: "BLAZE_STAGE_HEADS_DIGEST",
        domain_tag: "blaze-cli stage heads",
        root_crates: &["blaze-ladder", "blaze-surface", "blaze-impls", "blaze-ty", "blaze-effects", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_heads.rs",
            "crates/blaze-cli/src/engine_heads_once.rs",
            "crates/blaze-cli/src/engine_head_consts.rs",
            "crates/blaze-cli/src/engine_head_notes.rs",
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli-inputs/src/signature.rs",
            "crates/blaze-cli/src/engine_seeds.rs",
            "crates/blaze-cli/src/engine_check/global.rs",
            "crates/blaze-lazy-demand/src/lib.rs",
        ],
    },
    StageSpec {
        name: "body-checker",
        env_var: "BLAZE_STAGE_BODY_CHECKER_DIGEST",
        domain_tag: "blaze-cli stage body-checker",
        root_crates: &["blaze-ladder", "blaze-typeck", "blaze-borrow", "blaze-flow", "blaze-solve", "blaze-consteval", "blaze-effects", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_bodies.rs",
            "crates/blaze-cli/src/engine_body_plan.rs",
            "crates/blaze-cli-records/src/unit.rs",
            "crates/blaze-cli/src/engine_body_facts.rs",
            "crates/blaze-cli/src/engine_body_record.rs",
            "crates/blaze-cli/src/engine_ready_check.rs",
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli/src/body_types.rs",
            "crates/blaze-cli/src/body_types/covered.rs",
            "crates/blaze-cli-records/src/covered.rs",
            "crates/blaze-cli/src/job_texts.rs",
            "crates/blaze-cli/src/engine_shelf_pages.rs",
            "crates/blaze-cli/src/engine_listing_record.rs",
            "crates/blaze-cli-records/src/engine_listing_record.rs",
            "crates/blaze-cli/src/engine_member_rows.rs",
            "crates/blaze-cli-records/src/engine_member_rows.rs",
            "crates/blaze-cli/src/engine_members_record.rs",
            "crates/blaze-cli-records/src/engine_members_record.rs",
            "crates/blaze-cli/src/engine_check/demand.rs",
        ],
    },
    StageSpec {
        name: "code-builder",
        env_var: "BLAZE_STAGE_CODE_BUILDER_DIGEST",
        domain_tag: "blaze-cli stage code-builder",
        root_crates: &["blaze-ladder", "blaze-build", "blaze-lir", "blaze-emit", "blaze-tier", "blaze-code", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/build/mod.rs",
            "crates/blaze-cli/src/build/jit.rs",
            "crates/blaze-cli/src/build/lto.rs",
            "crates/blaze-cli/src/build/walk.rs",
            "crates/blaze-cli/src/build/walk_cache.rs",
            "crates/blaze-cli/src/code_pool/mod.rs",
            "crates/blaze-cli/src/code_pool/worker.rs",
            "crates/blaze-cli/src/code_pool/sched.rs",
            "crates/blaze-cli/src/code_pool/body_cache.rs",
            "crates/blaze-cli-store-ops/src/code_store.rs",
            "crates/blaze-cli/src/pgo_store.rs",
            "crates/blaze-cli-pgo/src/store.rs",
            "crates/blaze-cli-pgo/src/bundle_hot.rs",
            "crates/blaze-cli/src/program.rs",
            "crates/blaze-cli/src/code_pool/tile_worker.rs",
            "crates/blaze-cli/src/code_pool/reachable_wave.rs",
            "crates/blaze-cli/src/code_pool/procs.rs",
        ],
    },
    StageSpec {
        name: "native",
        env_var: "BLAZE_STAGE_NATIVE_DIGEST",
        domain_tag: "blaze-cli stage native",
        root_crates: &["blaze-native", "blaze-export", "blaze-build-script", "blaze-apple-sdk", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_native.rs",
            "crates/blaze-cli/src/native_module_compile.rs",
            "crates/blaze-cli/src/native_runner_c.rs",
            "crates/blaze-cli-core/src/native_cc_cache.rs",
            "crates/blaze-cli/src/native_image.rs",
            "crates/blaze-cli/src/native_sysroot.rs",
            "crates/blaze-cli/src/sdk.rs",
            "crates/blaze-cli-source/src/sdk.rs",
            "crates/blaze-cli/src/build/link.rs",
            "crates/blaze-cli/src/build/assemble.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    StageSpec {
        name: "scripts",
        env_var: "BLAZE_STAGE_SCRIPTS_DIGEST",
        domain_tag: "blaze-cli stage scripts",
        root_crates: &["blaze-proc-macro", "blaze-build-script", "blaze-apple-sdk", "blaze-drive"],
        cli_driver_files: SCRIPT_FILES,
    },
    StageSpec {
        name: "pack-file-items",
        env_var: "BLAZE_STAGE_PACK_FILE_ITEMS_DIGEST",
        domain_tag: "blaze-cli stage pack-file-items",
        root_crates: &["blaze-zir", "blaze-lex", "blaze-surface", "blaze-scope", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli/src/engine_bodies.rs",
            "crates/blaze-cli/src/sweep.rs",
            "crates/blaze-driver/src/edition.rs",
            "crates/blaze-driver/src/plan_cfg.rs",
            "crates/blaze-driver/src/diag_witness.rs",
        ],
    },
    StageSpec {
        name: "lto-driver",
        env_var: "BLAZE_STAGE_LTO_DRIVER_DIGEST",
        domain_tag: "blaze-cli stage lto-driver",
        root_crates: &["blaze-ladder", "blaze-build", "blaze-lir", "blaze-emit", "blaze-tier", "blaze-code"],
        cli_driver_files: &[
            "crates/blaze-cli/src/build/mod.rs",
            "crates/blaze-cli/src/build/lto.rs",
            "crates/blaze-cli/src/build/walk.rs",
            "crates/blaze-cli/src/build/walk_cache.rs",
            "crates/blaze-cli/src/code_pool/mod.rs",
            "crates/blaze-cli/src/code_pool/worker.rs",
            "crates/blaze-cli/src/code_pool/sched.rs",
            "crates/blaze-cli/src/code_pool/body_cache.rs",
            "crates/blaze-cli-store-ops/src/code_store.rs",
            "crates/blaze-cli/src/pgo_store.rs",
            "crates/blaze-cli-pgo/src/store.rs",
        ],
    },
    StageSpec {
        name: "scripts-driver",
        env_var: "BLAZE_STAGE_SCRIPTS_DRIVER_DIGEST",
        domain_tag: "blaze-cli stage scripts-driver",
        root_crates: &["blaze-proc-macro", "blaze-build-script", "blaze-apple-sdk"],
        cli_driver_files: SCRIPT_FILES,
    },
];

/// Follow normal and build dependencies on all targets, including optional local packages.
pub struct WorkspaceGraph {
    pub deps: BTreeMap<String, BTreeSet<String>>,
    pub dirs: BTreeMap<String, PathBuf>,
}

/// Tokenize a logical assignment or header. Preserve quoted keys (especially
/// target predicates) as single tokens and join multiline tables and arrays.
/// Return the value offset for assignments, or zero for a header or end of input.
fn statement<'a>(input: &mut &'a str, tokens: &mut Vec<&'a str>) -> Option<usize> {
    tokens.clear();
    let mut value_start = 0;
    let mut depth = 0usize;
    while !input.is_empty() {
        let source = *input;
        let first = *source.as_bytes().first()?;
        let len = match first {
            b'#' => source.find('\n').unwrap_or(source.len()),
            b'\n' if depth == 0 && !tokens.is_empty() => break,
            b' ' | b'\r' | b'\t' | b'\n' => 1,
            b'\'' | b'"' => {
                let mut end = 1;
                loop {
                    let byte = *source.as_bytes().get(end)?;
                    if byte == first {
                        break;
                    }
                    if first == b'"' && byte == b'\\' {
                        end += 1;
                    }
                    end += 1;
                }
                end + 1
            }
            b'[' | b'{' => {
                depth += 1;
                1
            }
            b']' | b'}' => {
                depth = depth.checked_sub(1)?;
                1
            }
            b'.' | b'=' | b',' => 1,
            other if other.is_ascii_control() => return None,
            _ => source
                .find([' ', '\r', '\t', '\n', '#', '[', ']', '{', '}', '.', '=', ','])
                .unwrap_or(source.len()),
        };
        if first != b'#' && !first.is_ascii_whitespace() {
            tokens.push(source.get(..len)?);
            if first == b'=' && value_start == 0 {
                value_start = tokens.len();
            }
        }
        *input = source.get(len..)?;
    }
    (depth == 0).then_some(value_start)
}

fn bare(token: &str) -> &str {
    token.trim_matches(['"', '\''])
}

#[derive(Default)]
struct Manifest<'a> {
    name: Option<&'a str>,
    // Target-specific declarations may reuse an alias for different packages.
    packages: BTreeMap<(usize, &'a str), &'a str>,
    paths: BTreeMap<(usize, &'a str), &'a str>,
}

fn manifest<'a>(mut input: &'a str, inherited: &BTreeMap<&'a str, &'a str>) -> Option<Manifest<'a>> {
    let mut result = Manifest::default();
    let mut section = Vec::default();
    let mut line = Vec::default();
    let mut table = 0;
    while !input.is_empty() {
        let value_start = statement(&mut input, &mut line)?;
        if line.is_empty() {
            break;
        }
        if let ["[", keys @ .., "]"] = line.as_slice() {
            table += 1;
            section.clear();
            section.extend(keys.iter().map(|&key| bare(key)));
            continue;
        }
        if value_start == 0 {
            return None;
        }
        let key = bare(*line.first()?);
        let value = line.get(value_start..)?;
        let (alias, fields) = match section.as_slice() {
            ["package"] if key == "name" => {
                result.name = Some(bare(*value.first()?));
                continue;
            }
            ["dependencies" | "build-dependencies"]
            | ["target", ".", _, ".", "dependencies" | "build-dependencies"]
            | ["workspace", ".", "dependencies"] => (key, line.get(1..)?),
            ["dependencies" | "build-dependencies", ".", name]
            | ["target", ".", _, ".", "dependencies" | "build-dependencies", ".", name]
            | ["workspace", ".", "dependencies", ".", name] => (*name, line.as_slice()),
            _ => continue,
        };
        let mut explicit_package = None;
        let mut from_workspace = false;
        for field in fields.windows(3) {
            if field[1] == "=" {
                if bare(field[0]) == "package" {
                    explicit_package = Some(bare(field[2]));
                } else if bare(field[0]) == "path" {
                    result.paths.insert((table, alias), bare(field[2]));
                } else if bare(field[0]) == "workspace" && field[2] == "true" {
                    from_workspace = true;
                }
            }
        }
        let package = result.packages.entry((table, alias)).or_insert(alias);
        if let Some(real) = explicit_package {
            *package = real;
        } else if from_workspace {
            *package = *inherited.get(alias)?;
        }
    }
    Some(result)
}

impl WorkspaceGraph {
    pub fn load(root: &Path) -> Result<Self, StageGraphError> {
        let path = root.join("Cargo.toml");
        let text = fs::read_to_string(&path)?;
        let workspace = manifest(&text, &BTreeMap::new()).ok_or(StageGraphError::Manifest(path))?;
        // A path dependency contributes even if it is excluded from membership
        // or outside the members glob. Never enumerate unrelated members.
        let mut indexed = BTreeMap::new();
        for (key, &local) in &workspace.paths {
            let &name = workspace.packages.get(key).ok_or_else(|| StageGraphError::Manifest(root.join("Cargo.toml")))?;
            let dir = Path::new(local);
            if dir.components().any(|part| !matches!(part, std::path::Component::Normal(_) | std::path::Component::CurDir))
                || indexed.insert(name, dir).map_or(false, |other| other != dir)
            {
                return Err(StageGraphError::Manifest(root.join("Cargo.toml")));
            }
        }
        let inherited = workspace.packages.into_iter().map(|((_, key), value)| (key, value)).collect();
        let mut pending = BTreeSet::new();
        for name in SPECS.iter().flat_map(|spec| spec.root_crates.iter().copied()) {
            let dir = indexed.get(name).ok_or_else(|| StageGraphError::MissingCrate(name.into()))?;
            pending.insert((String::from(name), PathBuf::from(*dir)));
        }
        let mut dirs: BTreeMap<String, PathBuf> = BTreeMap::new();
        let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        while let Some((expected, dir)) = pending.pop_first() {
            if dirs.get(&expected) == Some(&dir) {
                continue;
            }
            let path = root.join(&dir).join("Cargo.toml");
            let text = fs::read_to_string(&path)?;
            let invalid = || StageGraphError::Manifest(root.join(&dir).join("Cargo.toml"));
            let member = manifest(&text, &inherited).ok_or_else(invalid)?;
            let name = member.name.ok_or_else(invalid)?;
            if name != expected.as_str() || dirs.contains_key(name) {
                return Err(invalid());
            }
            let mut edges = BTreeSet::new();
            for (key, dependency) in member.packages {
                let next = if let Some(local) = member.paths.get(&key) {
                    let mut path = dir.to_path_buf();
                    for part in Path::new(local).components() {
                        match part {
                            std::path::Component::Normal(segment) => path.push(segment),
                            std::path::Component::CurDir => {}
                            std::path::Component::ParentDir if path.pop() => {}
                            std::path::Component::ParentDir | std::path::Component::RootDir
                            | std::path::Component::Prefix(_) => return Err(invalid()),
                        }
                    }
                    path
                } else if let Some(path) = indexed.get(dependency) {
                    PathBuf::from(*path)
                } else {
                    continue;
                };
                edges.insert(String::from(dependency));
                pending.insert((String::from(dependency), next));
            }
            deps.insert(name.into(), edges);
            dirs.insert(name.into(), dir);
        }
        Ok(Self { dirs, deps })
    }
}

#[cfg(test)]
#[test]
fn manifest_edges_resolve_inheritance_and_target_aliases() {
    let inherited = BTreeMap::from([("short", "actual"), ("common", "common")]);
    let source = r#"
        [package]
        name = "sample"
        [dependencies]
        short.workspace = true
        common = { workspace = true, features = ["more"] }
        local = { path = "../local" }
        alias = {
            path = "../renamed", # package = "decoy"
            package = "renamed",
        }
        [dependencies.sub]
        package = 'real'
        [target.'cfg(target_os = "linux")'.dependencies]
        alias = { package = "target-only" }
        [target.'cfg(unix)'.dependencies.unix]
        path = "../unix"
        [target.'cfg(unix)'.dev-dependencies]
        ignored = "1"
        [build-dependencies]
        build = { path = "../build" }
        [target.'cfg(unix)'.build-dependencies.common]
        package = "tools"
        [target.'cfg(windows)'.build-dependencies]
        gen = { package = "generator", path = "../gen" }
    "#;
    let parsed = manifest(source, &inherited);
    assert_eq!(parsed.as_ref().and_then(|m| m.name), Some("sample"));
    assert_eq!(
        parsed.as_ref().map(|m| m.paths.iter().map(|(key, &path)| (m.packages[key], path)).collect::<BTreeSet<_>>()),
        Some(BTreeSet::from([
            ("build", "../build"), ("generator", "../gen"), ("local", "../local"),
            ("renamed", "../renamed"), ("unix", "../unix"),
        ])),
    );
    assert_eq!(
        parsed.map(|m| m.packages.into_values().collect::<BTreeSet<_>>()),
        Some(BTreeSet::from([
            "actual", "build", "common", "generator", "local", "renamed", "real", "target-only", "tools", "unix",
        ])),
    );
}

#[cfg(test)]
#[test]
fn stage_manifests_are_confined_to_the_watched_closures() -> Result<(), StageGraphError> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let graph = WorkspaceGraph::load(&root)?;
    let mut reachable = BTreeSet::new();
    for spec in SPECS {
        reachable.extend(graph.closure(spec)?);
        assert!(!spec.cli_driver_files.contains(&"crates/blaze-cli/src/main.rs"));
    }
    assert_eq!(graph.dirs.keys().map(String::as_str).collect::<BTreeSet<_>>(), reachable);
    assert!(!graph.dirs.contains_key("blaze-cli"));
    assert!(!graph.dirs.contains_key("blaze-api"));
    assert!(graph.dirs.contains_key("blaze-driver"));
    assert!(SCRIPT_FILES.contains(&"crates/blaze-cli/src/build_id_graph.rs"));
    Ok(())
}

impl WorkspaceGraph {
    pub fn closure<'a>(&'a self, spec: &StageSpec) -> Result<BTreeSet<&'a str>, StageGraphError> {
        let mut pending: BTreeSet<&str> = spec.root_crates.iter().copied().collect();
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop_first() {
            if seen.insert(name) {
                let edges = self.deps.get(name).ok_or_else(|| StageGraphError::MissingCrate(name.into()))?;
                pending.extend(edges.iter().map(String::as_str));
            }
        }
        Ok(seen)
    }
}

type Digest = [u8; 32];

#[derive(Default)]
pub struct Inputs<'a> {
    manifests: Digest,
    pub crates: BTreeMap<&'a str, Digest>,
    pub drivers: BTreeMap<&'static str, Digest>,
}

pub struct StageOutputs {
    pub digests: Vec<(&'static StageSpec, Digest)>,
    pub watches: BTreeSet<PathBuf>,
}

pub fn digest_for_spec_with_crate_digests(
    spec: &StageSpec,
    closure: &BTreeSet<&str>,
    inputs: &Inputs<'_>,
) -> Result<Digest, StageGraphError> {
    let mut hash = StageHasher::new();
    hash.part(spec.domain_tag.as_bytes()).part(spec.name.as_bytes()).part(&inputs.manifests);
    for &name in closure {
        let digest = inputs.crates.get(name).ok_or_else(|| StageGraphError::MissingCrate(name.into()))?;
        hash.part(b"crate").part(name.as_bytes()).part(digest);
    }
    for &file in spec.cli_driver_files {
        let digest = inputs.drivers.get(file).ok_or(StageGraphError::MissingDriver(file))?;
        hash.part(b"driver").part(file.as_bytes()).part(digest);
    }
    Ok(hash.finalize())
}

fn source(root: &Path, path: &Path) -> Result<Vec<u8>, StageGraphError> {
    fs::read(root.join(path)).map_err(|e| StageGraphError::Source(root.join(path), e))
}

fn crate_digest(
    root: &Path,
    name: &str,
    dir: &Path,
    watches: &mut BTreeSet<PathBuf>,
) -> Result<Digest, StageGraphError> {
    let mut hash = StageHasher::new();
    hash.part(b"blaze-cli crate sources").part(name.as_bytes());
    hash.part(&source(root, &dir.join("Cargo.toml"))?);
    let mut files = BTreeSet::new();
    let build = dir.join("build.rs");
    if root.join(&build).try_exists()? {
        files.insert(build);
    }
    // Watch the directory so additions, including a new build.rs, invalidate.
    watches.insert(dir.to_path_buf());
    let mut pending = Vec::default();
    pending.push(dir.join("src"));
    // Embedded inputs outside src must participate in the same stage as
    // their reader. The bridge is embedded by blaze-proc-macro's protocol.rs.
    match name {
        "blaze-fetch" => {
            files.insert(dir.join("corrections.json"));
        }
        "blaze-toolchain" => {
            files.insert(dir.join("PINNED"));
        }
        "blaze-pins" => {
            for file in [
                "pins/toolchain", "pins/rust.txt", "pins/llvm.json", "pins/clang.json",
                "pins/answers/clang.json", "pins/base-tools.json", "pins/answers/rustc.json",
            ] {
                files.insert(PathBuf::from(file));
                watches.insert(PathBuf::from(file));
            }
        }
        "blaze-proc-macro" => {
            let bridge = PathBuf::from("library/proc_macro/src/bridge");
            watches.insert(bridge.clone());
            pending.push(bridge);
        }
        _ => {}
    }
    while let Some(folder) = pending.pop() {
        for entry in fs::read_dir(root.join(&folder))? {
            let entry = entry?;
            let path = folder.join(entry.file_name());
            let kind = entry.file_type()?;
            if kind.is_dir() {
                pending.push(path);
            } else if !kind.is_file() {
                return Err(StageGraphError::InvalidPath(path));
            } else {
                // Includes data such as the optimizer's .blzrules tables.
                files.insert(path);
            }
        }
    }
    for file in files {
        let text = file.to_str().ok_or_else(|| StageGraphError::InvalidPath(root.join(&file)))?;
        hash.part(text.replace('\\', "/").as_bytes()).part(&source(root, &file)?);
    }
    Ok(hash.finalize())
}

pub fn compute_all_stage_digests(root: &Path) -> Result<StageOutputs, StageGraphError> {
    let graph = WorkspaceGraph::load(root)?;
    // Workspace inheritance and CLI dependency features affect compiled code
    // even when every member manifest and source stays byte-identical.
    let mut watches = BTreeSet::from([PathBuf::from("Cargo.toml"), PathBuf::from("crates/blaze-cli/Cargo.toml")]);
    let mut manifests = StageHasher::new();
    for path in &watches {
        manifests.part(&source(root, path)?);
    }
    let mut inputs = Inputs { manifests: manifests.finalize(), ..Inputs::default() };
    let mut digests = Vec::default();
    for spec in SPECS {
        let closure = graph.closure(spec)?;
        for &name in &closure {
            if !inputs.crates.contains_key(name) {
                let dir = graph.dirs.get(name).ok_or_else(|| StageGraphError::MissingCrate(name.into()))?;
                inputs.crates.insert(name, crate_digest(root, name, dir, &mut watches)?);
            }
        }
        for &file in spec.cli_driver_files {
            if !inputs.drivers.contains_key(file) {
                let path = Path::new(file);
                let mut hash = StageHasher::new();
                hash.part(b"blaze-cli driver source").part(&source(root, path)?);
                inputs.drivers.insert(file, hash.finalize());
                watches.insert(path.to_path_buf());
            }
        }
        digests.push((spec, digest_for_spec_with_crate_digests(spec, &closure, &inputs)?));
    }
    Ok(StageOutputs { digests, watches })
}

// Self-contained FIPS 180-4 SHA-256 with a 16-word rolling message schedule so
// `build.rs` stays dependency-free and avoids duplicating `blaze-sha256` routines.

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const RC: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct StageHasher {
    iv: [u32; 8],
    buf: [u8; 64],
    used: usize,
    total_bytes: u64,
}

fn len_u64(len: usize) -> u64 {
    let raw = len.to_le_bytes();
    let mut padded = [0u8; 8];
    padded[..raw.len()].copy_from_slice(&raw);
    u64::from_le_bytes(padded)
}

impl StageHasher {
    fn new() -> Self {
        Self { iv: H0, buf: [0u8; 64], used: 0, total_bytes: 0 }
    }

    fn part(&mut self, bytes: &[u8]) -> &mut Self {
        let len_prefix = len_u64(bytes.len()).to_be_bytes();
        self.push_bytes(&len_prefix);
        self.push_bytes(bytes);
        self
    }

    fn push_bytes(&mut self, mut slice: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(len_u64(slice.len()));
        while !slice.is_empty() {
            let room = 64 - self.used;
            let n = room.min(slice.len());
            self.buf[self.used..self.used + n].copy_from_slice(&slice[..n]);
            self.used += n;
            slice = &slice[n..];
            if self.used == 64 {
                let block = self.buf;
                self.absorb_block(&block);
                self.used = 0;
            }
        }
    }

    fn absorb_block(&mut self, block: &[u8; 64]) {
        let mut ring = [0u32; 16];
        let mut idx = 0;
        while idx < 16 {
            let base = idx * 4;
            ring[idx] = u32::from_be_bytes([block[base], block[base + 1], block[base + 2], block[base + 3]]);
            idx += 1;
        }
        let mut v = self.iv;
        let mut round = 0;
        while round < 64 {
            let slot = round & 15;
            let word = if round < 16 {
                ring[slot]
            } else {
                let a = ring[(round + 1) & 15];
                let b = ring[(round + 14) & 15];
                let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
                let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
                let next = ring[slot]
                    .wrapping_add(s0)
                    .wrapping_add(ring[(round + 9) & 15])
                    .wrapping_add(s1);
                ring[slot] = next;
                next
            };
            let sigma1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let temp1 = v[7]
                .wrapping_add(sigma1)
                .wrapping_add(ch)
                .wrapping_add(RC[round])
                .wrapping_add(word);
            let sigma0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let temp2 = sigma0.wrapping_add(maj);
            v[7] = v[6];
            v[6] = v[5];
            v[5] = v[4];
            v[4] = v[3].wrapping_add(temp1);
            v[3] = v[2];
            v[2] = v[1];
            v[1] = v[0];
            v[0] = temp1.wrapping_add(temp2);
            round += 1;
        }
        let mut lane = 0;
        while lane < 8 {
            self.iv[lane] = self.iv[lane].wrapping_add(v[lane]);
            lane += 1;
        }
    }

    fn finalize(mut self) -> Digest {
        let bit_len = self.total_bytes.wrapping_mul(8).to_be_bytes();
        let zero_pad = [0u8; 64];
        self.push_bytes(&[0x80]);
        let pad_len = if self.used <= 56 { 56 - self.used } else { 120 - self.used };
        self.push_bytes(&zero_pad[..pad_len]);
        self.push_bytes(&bit_len);
        let mut digest = [0u8; 32];
        let mut lane = 0;
        while lane < 8 {
            let bytes = self.iv[lane].to_be_bytes();
            let base = lane * 4;
            digest[base..base + 4].copy_from_slice(&bytes);
            lane += 1;
        }
        digest
    }
}

#[cfg(test)]
#[test]
fn sha256_two_block_padding() {
    // FIPS 180-4's 448-bit test message, split across updates.
    let mut hash = StageHasher::new();
    hash.push_bytes(b"abcdbcdecdefdefgefghfghighij");
    hash.push_bytes(b"hijkijkljklmklmnlmnomnopnopq");
    assert_eq!(hash.finalize(), [
        0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
        0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
        0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
        0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1,
    ]);
}
