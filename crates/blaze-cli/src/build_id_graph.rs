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

type StageMap<'a, K, V> = BTreeMap<K, V>;
type StageTokens<'a> = Vec<&'a str>;
type StagePath<'a> = String;

// The CLI build script can only load package-local modules. Gate checks
// both sections byte for byte against the other host before accepting edits.
// BEGIN SHARED STAGE_SPECS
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
// END SHARED STAGE_SPECS

// BEGIN SHARED STAGE_INPUTS
fn multiline_string(token: &str) -> bool {
    token.starts_with("\"\"\"") || token.starts_with("'''")
}

/// Tokenize a logical assignment or header. Preserve quoted keys (especially
/// target predicates) as single tokens and join multiline tables and arrays.
/// Return the value offset for assignments, or zero for a header or end of input.
fn statement<'a>(input: &mut &'a str, mut push: impl FnMut(&'a str)) -> Option<usize> {
    let mut count: usize = 0;
    let mut value_start: usize = 0;
    let mut depth = 0usize;
    while !input.is_empty() {
        let source = *input;
        let first = *source.as_bytes().first()?;
        let len = match first {
            b'#' => source.find('\n').unwrap_or(source.len()),
            b'\n' if depth == 0 && count != 0 => break,
            b' ' | b'\r' | b'\t' | b'\n' => 1,
            b'\'' | b'"' => {
                let multiline = multiline_string(source);
                let mut end: usize = if multiline { 3 } else { 1 };
                let len = loop {
                    let byte = *source.as_bytes().get(end)?;
                    if byte == first {
                        if !multiline { break end + 1; }
                        // One or two quotes are content, including immediately
                        // before the closing delimiter of a multiline string.
                        let start = end;
                        while source.as_bytes().get(end) == Some(&first) {
                            end += 1;
                        }
                        if end - start > 5 { return None; }
                        if end - start >= 3 { break end; }
                        continue;
                    }
                    if first == b'"' && byte == b'\\' {
                        end += 1;
                    }
                    end += 1;
                };
                // Header and assignment keys precede the first '='. Inside
                // inline tables a key component precedes '.' or '='. Never
                // mistake an undecoded escape for a different key.
                if multiline || (first == b'"' && source.get(..len)?.contains('\\')) {
                    let rest = source.get(len..)?.trim_start();
                    if value_start == 0 || rest.starts_with('.') || rest.starts_with('=') {
                        return None;
                    }
                }
                len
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
            other => {
                if other.is_ascii_control() {
                    return None;
                }
                let mut end: usize = 1;
                while let Some(byte) = source.as_bytes().get(end) {
                    if b" \r\t\n#[]{}.=,".contains(byte) { break; }
                    end += 1;
                }
                end
            }
        };
        if first != b'#' && !first.is_ascii_whitespace() {
            push(source.get(..len)?);
            count += 1;
            if first == b'=' && value_start == 0 {
                value_start = count;
            }
        }
        *input = source.get(len..)?;
    }
    (depth == 0).then_some(value_start)
}

fn bare(token: &str) -> &str {
    token.strip_prefix('"').and_then(|text| text.strip_suffix('"'))
        .or_else(|| token.strip_prefix('\'').and_then(|text| text.strip_suffix('\'')))
        .unwrap_or(token)
}

// Graph identities borrow literal text. Multiline strings require newline
// handling and escaped basic strings need decoding.
fn manifest_string(token: &str) -> Option<&str> {
    if multiline_string(token) || (token.starts_with('"') && token.contains('\\')) {
        return None;
    }
    Some(bare(token))
}

/// A registry package can have the same name as an indexed local crate.
/// Only an explicit path or workspace inheritance introduces a local edge.
#[derive(Clone, Copy)]
enum Location<'a> {
    External,
    Relative(&'a str),
    Workspace(&'a str),
}

// Inheritance can resolve to an external package with the same name.
// Remember how the source was specified independently of its resolution.
#[derive(Clone, Copy)]
enum DependencySource {
    Unspecified,
    Explicit,
    Inherited,
}

#[derive(Clone, Copy)]
struct Dependency<'a> {
    name: &'a str,
    location: Location<'a>,
    source: DependencySource,
}

impl<'a> Dependency<'a> {
    fn new(name: &'a str) -> Self {
        Self { name, location: Location::External, source: DependencySource::Unspecified }
    }

    // Dotted fields can arrive in separate statements in either order.
    fn update(
        &mut self,
        key: &str,
        value: &'a str,
        inherited: Option<&Self>,
    ) -> Option<()> {
        if key == "workspace" && value == "true" {
            if matches!(self.source, DependencySource::Explicit) {
                return None;
            }
            let dep = inherited?;
            self.source = DependencySource::Inherited;
            self.name = dep.name;
            self.location = match dep.location {
                Location::Relative(dir) => Location::Workspace(dir),
                Location::External => Location::External,
                Location::Workspace(_) => return None,
            };
        } else if key == "package" || key == "path" {
            if matches!(self.source, DependencySource::Inherited) {
                return None;
            }
            self.source = DependencySource::Explicit;
            let text = manifest_string(value)?;
            if key == "package" {
                self.name = text;
            } else {
                self.location = Location::Relative(text);
            }
        }
        Some(())
    }
}

// Distinguish normal and build dependencies and separate each target's
// aliases even when every assignment is dotted and shares the same header.
type DependencyKey<'a> = ((Option<&'a str>, &'a str), &'a str);

struct Manifest<'a> {
    name: Option<&'a str>,
    packages: StageMap<'a, DependencyKey<'a>, Dependency<'a>>,
}

/// Stage identities include optional and build inputs on every target.
/// The Stage-1 compiler closure in gate has a narrower policy.
fn parse_manifest<'a>(
    mut input: &'a str,
    inherited: &StageMap<'a, &'a str, Dependency<'a>>,
    mut packages: StageMap<'a, DependencyKey<'a>, Dependency<'a>>,
    mut line: StageTokens<'a>,
    mut keys: StageTokens<'a>,
) -> Option<Manifest<'a>> {
    let mut name = None;
    let mut header_len = 0;
    while !input.is_empty() {
        line.clear();
        let value_start = statement(&mut input, |token| line.push(token))?;
        if line.is_empty() {
            break;
        }
        // Header and dotted key form one logical path. A quoted target
        // predicate remains a single component even if it contains dots.
        let header = value_start == 0;
        let components = if header {
            let ["[", parts @ .., "]"] = line.as_slice() else { return None };
            keys.clear();
            parts
        } else {
            keys.truncate(header_len);
            line.get(..value_start.checked_sub(1)?)?
        };
        for &token in components {
            if token != "." {
                keys.push(bare(token));
            }
        }
        // Registry overrides can add local sources to otherwise external
        // edges. Refuse even empty tables until we can resolve overrides.
        if matches!(keys.as_slice(), ["patch" | "replace", ..]) {
            return None;
        }
        if header {
            header_len = keys.len();
            continue;
        }
        let values = line.get(value_start..)?;
        // Inline tables are supported at an alias, never at a container
        // above it. Skipping a container would silently drop all its edges.
        if values.first() == Some(&"{") && matches!(
            keys.as_slice(),
            ["workspace" | "target" | "dependencies" | "build-dependencies" | "build_dependencies"]
            | ["workspace", "dependencies" | "build-dependencies" | "build_dependencies"]
            | ["target", _]
            | ["target", _, "dependencies" | "build-dependencies" | "build_dependencies"]
        ) {
            return None;
        }
        let (target, kind, alias, fields) = match keys.as_slice() {
            ["package", "name"] => {
                name = Some(manifest_string(*values.first()?)?);
                continue;
            }
            ["workspace", "dependencies", alias, fields @ ..] => (None, "workspace.dependencies", *alias, fields),
            ["workspace", ..] => continue,
            ["target", cfg, kind, alias, fields @ ..] => (Some(*cfg), *kind, *alias, fields),
            [kind, alias, fields @ ..] => (None, *kind, *alias, fields),
            [..] => continue,
        };
        if !matches!(kind, "dependencies" | "build-dependencies" | "build_dependencies" | "workspace.dependencies") {
            continue;
        }
        let dep = packages.entry(((target, kind), alias)).or_insert(Dependency::new(alias));
        let parent = inherited.get(alias);
        if let [key] = fields {
            dep.update(key, *values.first()?, parent)?;
        } else if fields.is_empty() {
            for part in values.windows(3) {
                if let [key, "=", value] = part {
                    dep.update(bare(key), *value, parent)?;
                }
            }
        }
    }
    Some(Manifest { name, packages })
}

/// Extend a canonical workspace-relative directory. Reject absolute paths,
/// platform prefixes and parent components that would leave the workspace.
fn normalize_path<'a>(mut dir: StagePath<'a>, local: &str) -> Option<StagePath<'a>> {
    if local.starts_with('/') || local.starts_with('\\') || local.contains(':') {
        return None;
    }
    for part in local.split(|ch| ch == '/' || ch == '\\') {
        if part == "." || part.is_empty() {
            continue;
        }
        if part == ".." {
            if dir.is_empty() {
                return None;
            }
            let end = dir.as_str().rfind('/').unwrap_or(0);
            dir.truncate(end);
        } else {
            if !dir.is_empty() {
                dir.push('/');
            }
            dir.push_str(part);
        }
    }
    Some(dir)
}

fn embedded_member_file(name: &str) -> Option<&'static str> {
    match name {
        "blaze-fetch" => Some("corrections.json"),
        "blaze-toolchain" => Some("PINNED"),
        _other => None,
    }
}

fn embedded_directory(name: &str) -> Option<&'static str> {
    (name == "blaze-proc-macro").then_some("library/proc_macro/src/bridge")
}

/// Paths outside a crate's src tree that contribute to its compiled code.
fn embedded_files(name: &str) -> &'static [&'static str] {
    if name == "blaze-pins" {
        &[
            "tools/pins/toolchain", "tools/pins/rust.txt", "tools/pins/llvm.json", "tools/pins/clang.json",
            "tools/pins/answers/clang.json", "tools/pins/base-tools.json", "tools/pins/answers/rustc.json",
        ]
    } else if name == "blaze-build-script" {
        &["tools/pins/answers/rustc.json", "tools/pins/answers/own_targets.json"]
    } else if name == "blaze-tool-rt" {
        &["crates/blaze-cli/RELEASE"]
    } else {
        &[]
    }
}

#[derive(Clone, Copy)]
struct StageDigest([u8; 32]);

// FIPS 180-4 SHA-256 with length-framed inputs.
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
    for (dst, &byte) in padded.iter_mut().zip(raw.iter()) {
        *dst = byte;
    }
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

    fn stage(domain: &str, name: &str, manifests: &[u8; 32]) -> Self {
        let mut hash = Self::new();
        hash.part(domain.as_bytes()).part(name.as_bytes()).part(manifests);
        hash
    }

    fn crate_sources(name: &str, manifest: &[u8]) -> Self {
        let mut hash = Self::new();
        hash.part(b"blaze-cli crate sources").part(name.as_bytes()).part(manifest);
        hash
    }

    fn crate_part(&mut self, name: &str, digest: &[u8; 32]) {
        self.part(b"crate").part(name.as_bytes()).part(digest);
    }

    fn driver_part(&mut self, file: &str, digest: &[u8; 32]) {
        self.part(b"driver").part(file.as_bytes()).part(digest);
    }

    fn driver(source: &[u8]) -> StageDigest {
        let mut hash = Self::new();
        hash.part(b"blaze-cli driver source").part(source);
        hash.finalize()
    }

    fn push_bytes(&mut self, mut slice: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(len_u64(slice.len()));
        while !slice.is_empty() {
            // Each full block resets used to zero. Both splits are bounded by
            // the smaller of the remaining block space and remaining input.
            let (_, room) = self.buf.split_at_mut(self.used);
            let n = room.len().min(slice.len());
            let (input, rest) = slice.split_at(n);
            room.split_at_mut(n).0.copy_from_slice(input);
            self.used += n;
            slice = rest;
            if self.used == 64 {
                let block = self.buf;
                self.absorb_block(&block);
                self.used = 0;
            }
        }
    }

    fn absorb_block(&mut self, block: &[u8; 64]) {
        let mut words = [0u32; 64];
        for (word, chunk) in words.iter_mut().zip(block.chunks_exact(4)) {
            let mut bytes = [0u8; 4];
            bytes.copy_from_slice(chunk);
            *word = u32::from_be_bytes(bytes);
        }
        // Each window holds the preceding 16 schedule words and one output.
        let mut window: &mut [u32] = &mut words;
        while let [w0, w1, _, _, _, _, _, _, _, w9, _, _, _, _, w14, _, next, ..] = window {
            let s0 = w1.rotate_right(7) ^ w1.rotate_right(18) ^ (*w1 >> 3);
            let s1 = w14.rotate_right(17) ^ w14.rotate_right(19) ^ (*w14 >> 10);
            *next = w0.wrapping_add(s0).wrapping_add(*w9).wrapping_add(s1);
            window = window.split_at_mut(1).1;
        }
        let mut v = self.iv;
        for (&word, &constant) in words.iter().zip(RC.iter()) {
            let [a, b, c, d, e, f, g, h] = v;
            let sigma1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let temp1 = h
                .wrapping_add(sigma1)
                .wrapping_add(ch)
                .wrapping_add(constant)
                .wrapping_add(word);
            let sigma0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = sigma0.wrapping_add(maj);
            v = [temp1.wrapping_add(temp2), a, b, c, d.wrapping_add(temp1), e, f, g];
        }
        for (lane, &value) in self.iv.iter_mut().zip(v.iter()) {
            *lane = lane.wrapping_add(value);
        }
    }

    fn finalize(mut self) -> StageDigest {
        let bit_len = self.total_bytes.wrapping_mul(8).to_be_bytes();
        let zero_pad = [0u8; 64];
        self.push_bytes(&[0x80]);
        let pad_len = if self.used <= 56 { 56 - self.used } else { 120 - self.used };
        self.push_bytes(zero_pad.split_at(pad_len).0);
        self.push_bytes(&bit_len);
        let mut digest = [0u8; 32];
        for (chunk, &word) in digest.chunks_exact_mut(4).zip(self.iv.iter()) {
            chunk.copy_from_slice(&word.to_be_bytes());
        }
        StageDigest(digest)
    }
}

#[cfg(test)]
#[test]
fn sha256_two_block_padding() {
    // FIPS 180-4's 448-bit test message, split across updates.
    let mut hash = StageHasher::new();
    hash.push_bytes(b"abcdbcdecdefdefgefghfghighij");
    hash.push_bytes(b"hijkijkljklmklmnlmnomnopnopq");
    assert_eq!(hash.finalize().0, [
        0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
        0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
        0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
        0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1,
    ]);
}
// END SHARED STAGE_INPUTS

/// Follow normal and build dependencies on all targets, including optional local packages.
pub struct WorkspaceGraph {
    pub deps: BTreeMap<String, BTreeSet<String>>,
    pub dirs: BTreeMap<String, PathBuf>,
    // Keep the exact UTF-8 bytes from which the edges were resolved.
    workspace_manifest: Vec<u8>,
    member_manifests: BTreeMap<PathBuf, Vec<u8>>,
}

fn manifest<'a>(input: &'a str, inherited: &BTreeMap<&'a str, Dependency<'a>>) -> Option<Manifest<'a>> {
    parse_manifest(input, inherited, BTreeMap::new(), Vec::new(), Vec::new())
}

impl WorkspaceGraph {
    #[cfg(test)]
    pub fn load(root: &Path) -> Result<Self, StageGraphError> {
        Self::load_for_specs(root, SPECS)
    }

    pub fn load_for_specs(root: &Path, specs: &[StageSpec]) -> Result<Self, StageGraphError> {
        let path = root.join("Cargo.toml");
        let workspace_text = source_at(&path, fs::read_to_string(&path))?;
        let workspace = manifest(&workspace_text, &BTreeMap::new()).ok_or(StageGraphError::Manifest(path))?;
        // A path dependency contributes even if it is excluded from membership
        // or outside the members glob. Never enumerate unrelated members.
        let mut indexed = BTreeMap::new();
        let mut inherited = BTreeMap::new();
        for (((_, kind), key), dep) in workspace.packages {
            if kind != "workspace.dependencies" {
                continue;
            }
            inherited.insert(key, dep);
            let Location::Relative(local) = dep.location else { continue };
            let dir = normalize_path(String::new(), local)
                .ok_or_else(|| StageGraphError::Manifest(root.join("Cargo.toml")))?;
            if indexed.insert(dep.name, dir.clone()).is_some_and(|other| other != dir) {
                return Err(StageGraphError::Manifest(root.join("Cargo.toml")));
            }
        }
        let mut pending = BTreeSet::new();
        for name in specs.iter().flat_map(|spec| spec.root_crates.iter().copied()) {
            let dir = indexed.get(name).ok_or_else(|| StageGraphError::MissingCrate(name.into()))?;
            pending.insert((String::from(name), dir.clone()));
        }
        let mut dirs: BTreeMap<String, PathBuf> = BTreeMap::new();
        let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut member_manifests = BTreeMap::new();
        while let Some((expected, dir)) = pending.pop_first() {
            if dirs.get(&expected).map(PathBuf::as_path) == Some(Path::new(&dir)) {
                continue;
            }
            let path = root.join(&dir).join("Cargo.toml");
            if member_manifests.contains_key(Path::new(&dir)) {
                return Err(StageGraphError::Manifest(path));
            }
            let text = if dir.is_empty() {
                workspace_text.clone()
            } else {
                source_at(&path, fs::read_to_string(&path))?
            };
            let invalid = || StageGraphError::Manifest(root.join(&dir).join("Cargo.toml"));
            let member = manifest(&text, &inherited).ok_or_else(invalid)?;
            let name = member.name.ok_or_else(invalid)?;
            if name != expected.as_str() || dirs.contains_key(name) {
                return Err(invalid());
            }
            let mut edges = BTreeSet::new();
            for dep in member.packages.into_values() {
                let dependency = dep.name;
                let next = match dep.location {
                    Location::Workspace(local) => normalize_path(String::new(), local),
                    Location::Relative(local) => normalize_path(dir.clone(), local),
                    Location::External => continue,
                }.ok_or_else(invalid)?;
                edges.insert(String::from(dependency));
                pending.insert((String::from(dependency), next));
            }
            deps.insert(name.into(), edges);
            let dir = PathBuf::from(dir);
            dirs.insert(name.into(), dir.clone());
            member_manifests.insert(dir, text.into_bytes());
        }
        Ok(Self { dirs, deps, workspace_manifest: workspace_text.into_bytes(), member_manifests })
    }
}

#[cfg(test)]
#[test]
fn inline_dependency_containers_are_rejected() {
    for source in [
        r#"dependencies = { foo = { path = "../foo" } }"#,
        "build-dependencies = { foo = '1' }",
        "build_dependencies = { foo = '1' }",
        "workspace = { dependencies = { foo = '1' } }",
        "[workspace]\ndependencies = { foo = '1' }",
        "target = { triple = { dependencies = { foo = '1' } } }",
        "[target]\ntriple = { dependencies = { foo = '1' } }",
        "target.'cfg(unix)'.build-dependencies = { foo = '1' }",
    ] {
        assert!(manifest(source, &BTreeMap::new()).is_none(), "{source}");
    }
}

#[cfg(test)]
#[test]
fn escaped_manifest_keys_are_rejected() {
    for source in [
        r#"["dependenc\u0069es"]"#,
        r#"[dependencies.foo]
"p\u0061th" = "../foo""#,
        r#"dependencies.foo = { "p\u0061th" = "../foo" }"#,
    ] {
        assert!(manifest(source, &BTreeMap::new()).is_none(), "{source}");
    }
    assert!(manifest(r#"description = "a \"quoted\" value""#, &BTreeMap::new()).is_some());
}

#[cfg(test)]
#[test]
fn escaped_manifest_identity_values_are_rejected() {
    for source in [
        r#"package.name = "\u0066oo""#,
        r#"dependencies.foo.package = "\u0066oo""#,
        r#"dependencies.foo = { path = "../\u0066oo" }"#,
    ] {
        assert!(manifest(source, &BTreeMap::new()).is_none(), "{source}");
    }
    assert!(manifest(r"dependencies.foo.path = '..\foo'", &BTreeMap::new()).is_some());
}

#[cfg(test)]
#[test]
fn multiline_manifest_identity_values_are_rejected() {
    for source in [
        r#"dependencies.foo.path = """../\u0066oo""""#,
        "dependencies.foo.path = '''../foo'''",
        r#"dependencies.foo = { path = """../foo""" }"#,
        "dependencies.foo.package = '''foo'''",
        r#"package.name = """foo""""#,
    ] {
        assert!(manifest(source, &BTreeMap::new()).is_none(), "{source}");
    }
    for value in [
        r#""""a \""" b
[patch]
c""""""#,
        "'''one '' two''''",
    ] {
        let source = format!("description = {value}");
        let mut input = source.as_str();
        let mut tokens = Vec::new();
        assert_eq!(statement(&mut input, |token| tokens.push(token)), Some(2));
        assert_eq!(tokens, ["description", "=", value]);
    }
}

#[cfg(test)]
#[test]
fn split_workspace_overrides_are_rejected_in_either_order() {
    let inherited = BTreeMap::from([("foo", Dependency::new("foo"))]);
    for field in ["foo.path = '../x'", "foo.package = 'y'", "foo.package = 'foo'"] {
        for source in [
            format!("[dependencies]\nfoo.workspace = true\n{field}"),
            format!("[dependencies]\n{field}\nfoo.workspace = true"),
        ] {
            assert!(manifest(&source, &inherited).is_none(), "{source}");
        }
    }
}

#[cfg(test)]
#[test]
fn dotted_dependencies_use_the_whole_logical_key() {
    let inherited = BTreeMap::from([
        ("foo", Dependency {
            name: "other",
            location: Location::Relative("crates/other"),
            source: DependencySource::Explicit,
        }),
    ]);
    let source = r#"
        dependencies.foo.path = "../foo"
        target.'cfg(windows)'.dependencies.foo.path = "../win"
        target.'cfg(windows)'.dependencies.foo.package = "win"
        [target.'cfg(unix)']
        dependencies.foo.workspace = true
        build-dependencies.foo.path = "../builder"
        build-dependencies.foo.package = "builder"
        build_dependencies.legacy.path = "../legacy"
    "#;
    let parsed = manifest(source, &inherited);
    assert_eq!(
        parsed.map(|m| m.packages.into_values().filter_map(|dep| match dep.location {
            Location::Relative(path) => Some((dep.name, path, false)),
            Location::Workspace(path) => Some((dep.name, path, true)),
            Location::External => None,
        }).collect::<BTreeSet<_>>()),
        Some(BTreeSet::from([
            ("foo", "../foo", false), ("win", "../win", false),
            ("other", "crates/other", true), ("builder", "../builder", false),
            ("legacy", "../legacy", false),
        ])),
    );
}

#[cfg(test)]
#[test]
fn local_registry_overrides_are_rejected() {
    for source in [
        "[patch.crates-io]\nfoo = { path = 'crates/foo' }",
        "[replace]\n'foo:1.0.0' = { path = 'crates/foo' }",
        "patch.crates-io.foo.path = 'crates/foo'",
        "[replace]",
    ] {
        assert!(manifest(source, &BTreeMap::new()).is_none(), "{source}");
    }
}

#[cfg(test)]
#[test]
fn workspace_and_member_paths_have_one_source_identity() {
    let digest = |base: &str, local: &str| {
        normalize_path(String::from(base), local).map(|dir| {
            assert_eq!(dir, "crates/foo");
            let mut hash = StageHasher::crate_sources("foo", b"[package]\nname = 'foo'");
            hash.part(format!("{dir}/src/lib.rs").as_bytes()).part(b"pub fn foo() {}");
            hash.finalize().0
        })
    };
    let from_root = digest("", "crates//foo");
    assert!(from_root.is_some());
    assert_eq!(from_root, digest("crates/bar", "../foo"));
    assert_eq!(from_root, digest("", r".\crates\bar\..\foo"));
    assert!(normalize_path(String::from("crates/bar"), "../../../foo").is_none());
    assert!(normalize_path(String::new(), r"C:\foo").is_none());
}

#[cfg(test)]
#[test]
fn manifest_edges_resolve_inheritance_and_target_aliases() {
    let inherited = BTreeMap::from([
        ("short", Dependency {
            name: "actual",
            location: Location::Relative("crates/actual"),
            source: DependencySource::Explicit,
        }),
        ("common", Dependency::new("common")),
    ]);
    let source = r#"
        [package]
        name = "sample"
        [dependencies]
        short.workspace = true
        short.optional = true
        registry = { package = "actual", version = "1" }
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
        [target.'cfg(blaze_check)'.dependencies]
        check = { package = "checker", optional = true }
        [target.'cfg(unix)'.dev-dependencies]
        ignored = "1"
        [build_dependencies]
        legacy = { package = "builder" }
        [build-dependencies]
        build = { path = "../build" }
        [target.'cfg(unix)'.build-dependencies.common]
        package = "tools"
        [target.'cfg(windows)'.build-dependencies]
        gen = { package = "generator", path = "../gen" }
    "#;
    assert!(manifest(source, &BTreeMap::new()).is_none(), "missing inheritance must fail");
    let parsed = manifest(source, &inherited);
    assert_eq!(parsed.as_ref().and_then(|m| m.name), Some("sample"));
    assert!(parsed.as_ref().is_some_and(|m| m.packages.iter().any(|((_, key), dep)| {
        *key == "registry" && dep.name == "actual" && matches!(dep.location, Location::External)
    })));
    assert!(parsed.as_ref().is_some_and(|m| m.packages.iter().any(|((_, key), dep)| {
        *key == "short" && dep.name == "actual" && matches!(dep.location, Location::Workspace("crates/actual"))
    })));
    assert_eq!(
        parsed.as_ref().map(|m| m.packages.values().filter_map(|dep| match dep.location {
            Location::Relative(path) => Some((dep.name, path)),
            Location::Workspace(_) | Location::External => None,
        }).collect::<BTreeSet<_>>()),
        Some(BTreeSet::from([
            ("build", "../build"), ("generator", "../gen"), ("local", "../local"),
            ("renamed", "../renamed"), ("unix", "../unix"),
        ])),
    );
    assert_eq!(
        parsed.map(|m| m.packages.into_values().map(|dep| dep.name).collect::<BTreeSet<_>>()),
        Some(BTreeSet::from([
            "actual", "build", "builder", "checker", "common", "generator", "local", "renamed", "real",
            "target-only", "tools", "unix",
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
        let closure = graph.closure(spec)?;
        for &name in spec.root_crates {
            assert!(closure.contains(name), "{} missing {name}", spec.name);
            assert!(graph.dirs.contains_key(name), "unresolved root {name}");
        }
        for &driver in spec.cli_driver_files {
            assert!(root.join(driver).is_file(), "{} missing {driver}", spec.name);
        }
        reachable.extend(closure);
        assert!(!spec.cli_driver_files.contains(&"crates/blaze-cli/src/main.rs"));
    }
    assert_eq!(graph.dirs.keys().map(String::as_str).collect::<BTreeSet<_>>(), reachable);
    assert!(!graph.dirs.contains_key("blaze-cli"));
    assert!(!graph.dirs.contains_key("blaze-api"));
    assert!(graph.dirs.contains_key("blaze-driver"));
    assert!(embedded_files("blaze-tool-rt").contains(&"crates/blaze-cli/RELEASE"));
    for name in reachable {
        for file in embedded_files(name) {
            assert!(root.join(file).is_file(), "{name} embeds missing file {file}");
        }
    }
    for spec in SPECS {
        if matches!(spec.name, "scripts" | "scripts-driver") {
            assert!(spec.cli_driver_files.contains(&"crates/blaze-cli/src/build_id_graph.rs"));
        }
    }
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
    let mut hash = StageHasher::stage(spec.domain_tag, spec.name, &inputs.manifests);
    for &name in closure {
        let digest = inputs.crates.get(name).ok_or_else(|| StageGraphError::MissingCrate(name.into()))?;
        hash.crate_part(name, digest);
    }
    for &file in spec.cli_driver_files {
        let digest = inputs.drivers.get(file).ok_or(StageGraphError::MissingDriver(file))?;
        hash.driver_part(file, digest);
    }
    Ok(hash.finalize().0)
}

pub(crate) fn source_at<T>(path: &Path, result: io::Result<T>) -> Result<T, StageGraphError> {
    result.map_err(|error| StageGraphError::Source(path.to_path_buf(), error))
}

fn source(root: &Path, path: &Path) -> Result<Vec<u8>, StageGraphError> {
    let path = root.join(path);
    source_at(&path, fs::read(&path))
}

fn crate_digest(
    root: &Path,
    name: &str,
    dir: &Path,
    manifest_bytes: &[u8],
    watches: &mut BTreeSet<PathBuf>,
) -> Result<Digest, StageGraphError> {
    let mut hash = StageHasher::crate_sources(name, manifest_bytes);
    let mut files = BTreeSet::new();
    let build = dir.join("build.rs");
    let build_path = root.join(&build);
    if source_at(&build_path, build_path.try_exists())? {
        files.insert(build);
    }
    // Watch the directory so additions, including a new build.rs, invalidate.
    watches.insert(dir.to_path_buf());
    let mut pending = Vec::default();
    pending.push(dir.join("src"));
    // Embedded inputs outside src must participate in the same stage as
    // their reader. The bridge is embedded by blaze-proc-macro's protocol.rs.
    if let Some(file) = embedded_member_file(name) {
        files.insert(dir.join(file));
    }
    if let Some(folder) = embedded_directory(name) {
        watches.insert(PathBuf::from(folder));
        pending.push(PathBuf::from(folder));
    }
    for &file in embedded_files(name) {
        files.insert(PathBuf::from(file));
        watches.insert(PathBuf::from(file));
    }
    while let Some(folder) = pending.pop() {
        let directory = root.join(&folder);
        for entry in source_at(&directory, fs::read_dir(&directory))? {
            let entry = source_at(&directory, entry)?;
            let path = folder.join(entry.file_name());
            let kind = entry.file_type().map_err(|error| StageGraphError::Source(entry.path(), error))?;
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
    Ok(hash.finalize().0)
}

pub fn compute_all_stage_digests(root: &Path) -> Result<StageOutputs, StageGraphError> {
    compute_stage_digests(root, SPECS)
}

pub fn compute_stage_digests(
    root: &Path,
    specs: &'static [StageSpec],
) -> Result<StageOutputs, StageGraphError> {
    let graph = WorkspaceGraph::load_for_specs(root, specs)?;
    stage_digests(root, specs, &graph)
}

fn stage_digests(
    root: &Path,
    specs: &'static [StageSpec],
    graph: &WorkspaceGraph,
) -> Result<StageOutputs, StageGraphError> {
    // Workspace inheritance and CLI dependency features affect compiled code
    // even when every member manifest and source stays byte-identical.
    let cli = Path::new("crates/blaze-cli");
    let cli_path = cli.join("Cargo.toml");
    let mut manifests = StageHasher::new();
    manifests.part(&graph.workspace_manifest);
    if let Some(bytes) = graph.member_manifests.get(cli) {
        manifests.part(bytes);
    } else {
        manifests.part(&source(root, &cli_path)?);
    }
    let mut watches = BTreeSet::from([PathBuf::from("Cargo.toml"), cli_path]);
    let mut inputs = Inputs { manifests: manifests.finalize().0, ..Inputs::default() };
    let mut digests = Vec::default();
    for spec in specs {
        let closure = graph.closure(spec)?;
        for &name in &closure {
            if !inputs.crates.contains_key(name) {
                let dir = graph.dirs.get(name).ok_or_else(|| StageGraphError::MissingCrate(name.into()))?;
                let bytes = graph.member_manifests.get(dir)
                    .ok_or_else(|| StageGraphError::Manifest(root.join(dir).join("Cargo.toml")))?;
                inputs.crates.insert(name, crate_digest(root, name, dir, bytes, &mut watches)?);
            }
        }
        for &file in spec.cli_driver_files {
            if !inputs.drivers.contains_key(file) {
                let path = Path::new(file);
                let digest = StageHasher::driver(&source(root, path)?);
                inputs.drivers.insert(file, digest.0);
                watches.insert(path.to_path_buf());
            }
        }
        digests.push((spec, digest_for_spec_with_crate_digests(spec, &closure, &inputs)?));
    }
    Ok(StageOutputs { digests, watches })
}

#[cfg(test)]
#[test]
fn stage_digest_uses_the_manifests_that_resolved_the_edges() -> Result<(), StageGraphError> {
    const SPECS_FOR_TEST: &[StageSpec] = &[StageSpec {
        name: "snapshot",
        env_var: "BLAZE_STAGE_SNAPSHOT",
        domain_tag: "manifest snapshot",
        root_crates: &["app"],
        cli_driver_files: &[],
    }];
    let temp = blaze_core::temp::TempDir::new("blaze-manifest-snapshot-")?;
    let root = temp.path();
    // An unavailable stage input must identify the missing grant, never yield a partial digest.
    assert!(matches!(
        compute_stage_digests(root, SPECS_FOR_TEST),
        Err(StageGraphError::Source(path, error))
            if path == root.join("Cargo.toml") && error.kind() == io::ErrorKind::NotFound
    ));
    fs::create_dir_all(root.join("app/src"))?;
    fs::create_dir_all(root.join("crates/blaze-cli"))?;
    fs::write(root.join("Cargo.toml"), "[workspace.dependencies]\napp = { path = 'app' }\n")?;
    fs::write(root.join("app/Cargo.toml"), "[package]\nname = 'app'\n")?;
    fs::write(root.join("crates/blaze-cli/Cargo.toml"), "[package]\nname = 'blaze-cli'\n")?;
    let graph = WorkspaceGraph::load_for_specs(root, SPECS_FOR_TEST)?;
    let before = stage_digests(root, SPECS_FOR_TEST, &graph)?;
    fs::write(root.join("Cargo.toml"), "[workspace]\n")?;
    fs::write(root.join("app/Cargo.toml"), "[package]\nname = 'changed'\n")?;
    let after = stage_digests(root, SPECS_FOR_TEST, &graph)?;
    assert_eq!(before.watches, after.watches);
    let [(_, expected)] = before.digests.as_slice() else {
        return Err(io::Error::other("expected one snapshot stage").into());
    };
    assert_eq!(after.digests.first().map(|(_, digest)| digest), Some(expected));
    Ok(())
}
