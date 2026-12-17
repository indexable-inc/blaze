//! The engine may answer a dependency-free module with its source identity. The Script
//! worker then tries BS-FAST through source_outputs with the actual side's environment.
//! A refusal resumes through this same native module lookup and compilation path.
//!
//! - **Hit**: returns a record whose `out` is the module's `bin-sha256` and whose payload is empty.
//! - **Miss**: self-compiles the `build.rs` crate and its build-dep closure directly to a signed
//!   native host executable (`script.bin`) via `blaze-ladder -> blaze-emit -> blaze-export`
//!   (`native_module_compile::compile_build_script`, zero `rustc`), atomically publishes the
//!   content-addressed record to `<home>/.blaze/build-script/modules/<key>`, and returns
//!   `Did::Done` immediately so wave 1 `Script` tasks execute it in the same command.
//! - **Unsupported native requirement**: fails with a clear, typed error naming the crate,
//!   version, features, and cause (rules 1 & 3: no fallback to `rustc`).

use blaze_drive::{Kind, Name, Task, TaskFailure, Why};
use blaze_ids::ContentId;
use blaze_keyed::proof::{Snapshot, scope};
use blaze_keyed::tracked::{CoarseDigest, KeyProof, MacroGrain, Tracked};
use bstd::cx::Cx;

use crate::CliError;
use crate::work::{Did, Made, held_str};

use crate::scripts::RanAs;

// "4": build scripts include optional `files <sha256>` (path packages) AND optional `deps <sha256>`
// (transitive build-dependencies, rule 21) so editing `build.rs` or any build-dependency
// invalidates the module lookup and distinct packages never collide.
// "5": the subject is the graph's alone (placement, package, version, features): the `files` and
// `deps` digests are of checkout content the graph's key does not cover, so a subject holding
// them put that content into the crate list sealed under the graph's key (two values under one
// key, rule 21). The content keys the lookup's SOURCE instead ([`part_source`]).
const SUBJECT_DOMAIN: &str = "blaze-cli build-script module subject 5";
// "7": the source holds the lock closure's files digest beside the graph's source and the
// subject (the content the subject held before subject 5).
// "8": combines v7's lock-closure files digest with direct native host binaries (`script.bin`,
// `blaze build-script module native 1`), invalidating pre-native and pre-v7 cached `MacroModule`
// task records (Rule 21).
// "9": source-first admission and complete Cargo directives for audited patches.
// "10": audited build-dependency closures and isolated source attempts on warm modules.
const SOURCE_DOMAIN: &str = "blaze-cli build-script module source 10";
const OUT_DOMAIN: &str = "blaze-cli build-script module out 2";

/// The rule a lookup's failure names.
pub(crate) const RULE: &str = "script_modules.rs";

/// What a build script's module is named by: the run's placement (D112/D175: a native host
/// binary), the script unit's package, version and features (sorted and without repeats,
/// as the graph holds them), each field length-prefixed. Only what the graph's key covers: the
/// subject is in the crate list (blaze-world crate_list.rs, a module row), sealed with the
/// graph's record, so a fact of the checkout's files here would be two values under one key
/// (rule 21). The files the module is compiled from key its lookup's source ([`part_source`]).
pub(crate) fn subject(ran_as: RanAs, package: &str, version: &str, features: &[&str]) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new(SUBJECT_DOMAIN);
    hasher.update(&[ran_as.wire_byte()]);
    for field in [package, version].into_iter().chain(features.iter().copied()) {
        hasher.part(field.as_bytes());
    }
    hasher.finish()
}

/// The lookup task's name for the module of `subject`.
pub(crate) fn name(subject: ContentId) -> Name {
    Name::new(Kind::MacroModule, subject)
}

/// Canonical `MacroModule` output digest for a compiled build-script binary's `bin-sha256`
/// (shared between `script_modules::run` and `engine_scripts::prepare_lookup`, Rule 30).
pub(crate) fn module_out(digest: &str) -> ContentId {
    ContentId::of(OUT_DOMAIN, digest.trim().as_bytes())
}

/// Tracked read tags for build-script module source keys under [`MacroGrain`].
const GRAPH_SOURCE_FACT_TAG: u16 = 1;
const CLOSURE_FACT_TAG: u16 = 2;
const DEP_PROBES_FACT_TAG: u16 = 3;

/// Seals a build-script module lookup's key proof under [`MacroGrain`] in snapshot `'s`, folding
/// the explicit [`CoarseDigest`] graph source and checkout `closure` digest through [`Tracked`]
/// (rule 21).
pub(crate) fn seal_part_source<'s>(
    snap: Snapshot<'s>,
    graph_source: CoarseDigest,
    subject: ContentId,
    closure: ContentId,
) -> KeyProof<'s, MacroGrain> {
    let domain_subject = ContentId::of(SOURCE_DOMAIN, &subject.0);
    let mut tracked = Tracked::<'s, '_, MacroGrain, ()>::new(snap, &(), domain_subject);
    let _ = tracked.read(GRAPH_SOURCE_FACT_TAG, subject, |_| ((), graph_source.as_content_id()));
    let _ = tracked.read(CLOSURE_FACT_TAG, subject, |_| ((), closure));
    tracked.seal(domain_subject)
}

/// The lookup's part source: the graph's source (which holds the module store's listing and the
/// script's own files, units.rs `lay`), the subject, and `closure`, the files digest of the
/// checkout path packages the script's package reaches in `Cargo.lock` (units.rs
/// `script_closure_digests`): every input the module is compiled from (rule 21). Made by names.rs
/// `Names::script_module_source` alone, which holds the digests.
pub(crate) fn part_source(graph_source: ContentId, subject: ContentId, closure: ContentId) -> ContentId {
    let coarse_graph = CoarseDigest::new(graph_source);
    scope(|snap| {
        let proof = seal_part_source(snap, coarse_graph, subject, closure);
        let key = proof.key();
        proof.discard();
        key
    })
}

/// Seals a build-script module lookup's key proof under [`MacroGrain`] when its host-unit closure
/// executes dependency build scripts, folding both the explicit [`CoarseDigest`] graph/closure
/// source and the dependency-probe identity digest through [`Tracked`] (rules 21 and 60).
pub(crate) fn seal_part_source_with_dep_probes<'s>(
    snap: Snapshot<'s>,
    graph_source: CoarseDigest,
    subject: ContentId,
    probes_hex: &str,
) -> KeyProof<'s, MacroGrain> {
    let domain_subject = ContentId::of(SOURCE_DOMAIN, &subject.0);
    let probes_digest = ContentId::of(SOURCE_DOMAIN, probes_hex.as_bytes());
    let mut tracked = Tracked::<'s, '_, MacroGrain, ()>::new(snap, &(), domain_subject);
    let _ = tracked.read(GRAPH_SOURCE_FACT_TAG, subject, |_| ((), graph_source.as_content_id()));
    let _ = tracked.read(DEP_PROBES_FACT_TAG, subject, |_| ((), probes_digest));
    tracked.seal(domain_subject)
}

/// The lookup's part source when the build script's host-unit closure executes
/// dependency build scripts: mixes `probes_hex` into `part_source` so derived-fact pin or live
/// C-probe answerer changes invalidate the `MacroModule` task itself (rules 21 and 60).
pub(crate) fn part_source_with_dep_probes(
    graph_source: ContentId,
    subject: ContentId,
    probes_hex: &str,
) -> ContentId {
    let coarse_graph = CoarseDigest::new(graph_source);
    scope(|snap| {
        let proof = seal_part_source_with_dep_probes(snap, coarse_graph, subject, probes_hex);
        let key = proof.key();
        proof.discard();
        key
    })
}

/// A module lookup a crate's script reads: its subject, the world index of the crate reading
/// it, and the script unit's package, version, features, and digests (from the graph, held to the
/// end of the command with the names world). Made in names.rs `world`.
pub(crate) struct ScriptModule<'w> {
    pub subject: ContentId,
    pub crate_at: usize,
    pub script_unit: blaze_unit_graph::UnitId,
    pub ran_as: RanAs,
    pub package: &'w str,
    pub version: &'w str,
    pub features: &'w [&'w str],
    pub files: Option<&'w str>,
    pub deps: Option<&'w str>,
}

/// What one lookup is for: the run's placement and the script unit's exact graph id, package,
/// version, features, optional path-package `files` digest, and optional build-dependency `deps`
/// digest.
#[derive(Clone, Copy)]
pub(crate) struct Wanted<'w> {
    pub script_unit: blaze_unit_graph::UnitId,
    pub ran_as: RanAs,
    pub package: &'w str,
    pub version: &'w str,
    pub features: &'w [&'w str],
    pub files: Option<&'w str>,
    pub deps: Option<&'w str>,
    /// Planned dependency-probe identity frozen during planning (when this build script's
    /// host-unit closure executes dependency build scripts), verified again before publishing
    /// on a cache miss (Rule 21).
    pub expected_probes: Option<crate::native_module_compile::Hex64>,
}

impl ScriptModule<'_> {
    pub(crate) fn wanted<'j>(
        &self, deps: Option<&str>, expected_probes: Option<crate::native_module_compile::Hex64>,
        jobs: &'j bstd::mem::Frame,
    ) -> Wanted<'j> {
        let keep = |text| held_str(text, jobs);
        let features = jobs.alloc_slice_fill_with(self.features.len(), |i| keep(self.features[i]));
        Wanted {
            script_unit: self.script_unit, ran_as: self.ran_as,
            package: keep(self.package), version: keep(self.version),
            features, files: self.files.map(keep),
            deps: deps.map(keep), expected_probes,
        }
    }
}

impl Wanted<'_> {
    /// Dependency-bearing units must revalidate live files and probes in the compiler.
    pub(crate) fn allows_files_lookup(&self) -> bool {
        self.deps.is_none() && self.expected_probes.is_none()
    }
}

/// Select by exact inputs before checking the binary. Probe answers, when present,
/// are folded into the build-dependency digest by the planner and native compiler.
pub(crate) fn lookup_digest(
    store: &std::path::Path,
    wanted: &Wanted<'_>,
    producer: &str,
) -> Result<Option<std::string::String>, std::string::String> {
    use blaze_proc_macro::script_unit::ModuleLookupError;
    // Selection verifies the sidecar before probe_script can recheck the record.
    let (record, identity) = match blaze_proc_macro::script_unit::module_of_native_inputs(
        store,
        wanted.package,
        wanted.version,
        wanted.features,
        crate::graph::TRIPLE,
        blaze_proc_macro::script_unit::NativeInputs {
            files: wanted.files, build_deps: wanted.deps, producer,
        },
    ) {
        Ok(Some(selected)) => selected,
        Ok(None) => return Ok(None),
        Err(ModuleLookupError::Identity { path, error })
            if path.ends_with(blaze_proc_macro::include_reads::SIDECAR)
                && crate::native_module_compile::stale_include(&error) => return Ok(None),
        Err(error) => return Err(std::format!("{error}")),
    };
    crate::native_module_compile::probe_script(&record, &identity)
        .map_err(|error| std::format!("{error}"))
}

/// A confirmed miss skips the worker's preliminary files lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LookupPlan {
    CheckStore,
    ConfirmedMiss,
}

/// One build-script module lookup & on-miss native self-compile: looks up
/// `<home>/.blaze/build-script/modules/<key>` matching `wanted`, and on a cache miss
/// self-compiles the build script directly to a signed native host executable (`script.bin`)
/// via `blaze-ladder -> blaze-emit -> blaze-export` (zero `rustc`).
#[expect(clippy::too_many_arguments, reason = "build-script module lookup takes cx, home, wanted, lookup plan, scripts_producer, compile inputs, live slot handle, task, and frame")]
pub(crate) fn run<'b>(
    cx: &Cx,
    home_root: Option<crate::store::HomeRoot<'_>>,
    wanted: Wanted<'_>,
    plan: LookupPlan,
    scripts_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::Scripts>,
    compile: Option<crate::native_module_compile::CompileInputs<'_>>,
    slot: crate::engine_status::SlotHandle<'_>,
    task: &Task<'_>,
    held: &'b bstd::mem::Frame,
) -> Result<Did<'b>, CliError> {
    let name = task.name;
    let refused = |what: &'static str| TaskFailure { name, why: Why::Refused { what, rule: RULE } };
    let Some(home_root) = home_root else {
        return Ok(Did::Hole(refused("no home: the module store is under it"), "the build-script module store is under BLAZE_HOME or HOME, and neither is set"));
    };
    let store = home_root.store_dir();
    let Wanted { script_unit, ran_as, package, version, features, files, deps, expected_probes } = wanted;
    let host = crate::graph::TRIPLE;
    let unread = |error: &dyn core::fmt::Display| {
        let words = blaze_own::text::format(held, core::format_args!("the build script of {package} {version}: {error}"));
        Did::Hole(refused("the module store could not be read"), held_str(words.as_str(), held))
    };
    let producer_id = crate::producers::proc_macro_compiler_id(scripts_producer);
    let lookup = || lookup_digest(&store, &wanted, producer_id.as_str());
    let found = if plan == LookupPlan::CheckStore && wanted.allows_files_lookup() {
        let _lookup = cx.span("script module: look the module up");
        match lookup() {
            Ok(found) => found,
            Err(error) => return Ok(unread(&error)),
        }
    } else {
        None
    };
    let Some(digest) = found else {
        if let Some(inputs) = compile {
            let _compile_cx = cx.span("script module: self-compile build.rs to native binary");
            match crate::native_module_compile::compile_build_script(cx, &store, inputs, script_unit, package, version, features, files, deps, expected_probes, slot) {
                Ok(bin_sha256) => {
                    // Check what the runner would select after publication.
                    match lookup() {
                        Ok(Some(digest)) if digest.trim() == bin_sha256.trim() => {}
                        Ok(_) => return Ok(unread(&"the selected module changed during compilation")),
                        Err(error) => return Ok(unread(&error)),
                    }
                    let mut made = Made::new_in(name, held);
                    made.out = module_out(&bin_sha256);
                    return Ok(Did::Done(made));
                }
                Err(why) => {
                    let words = blaze_own::text::format(
                        held,
                        core::format_args!(
                            "the build script of {package} {version}: native self-compilation failed: {why}"
                        ),
                    );
                    if why.is_hole() {
                        return Ok(Did::Hole(
                            refused("the host sysroot/module store could not be read"),
                            held_str(words.as_str(), held),
                        ));
                    }
                    let what = if why.is_tier2() {
                        "build-script requires unsupported native/host build features"
                    } else {
                        "build-script native self-compilation failed"
                    };
                    return Ok(Did::FailedSaying(
                        refused(what),
                        held_str(words.as_str(), held),
                    ));
                }
            }
        }
        let asked = asked_lines(ran_as, package, version, features, host, files, deps, Some(producer_id.as_str()));
        let nearest = match blaze_proc_macro::script_unit::records_named(&store, package, version) {
            Ok(nearest) => nearest,
            Err(error) => return Ok(unread(&error)),
        };
        let mut beside = std::string::String::new();
        match nearest.iter().min_by_key(|(_, identity)| differing(&asked, ran_as, identity.as_str()).count()) {
            None => beside.push_str(" the store holds no record of this package and version;"),
            Some((folder, identity)) => {
                let key = folder.file_name().map(|it| it.to_string_lossy()).unwrap_or_default();
                beside.push_str(&std::format!(" the nearest of the store's {} record(s) of {package} {version}, {key}, differs in:", nearest.len()));
                for line in differing(&asked, ran_as, identity) {
                    beside.push_str(&std::format!(" `{line}`"));
                }
                beside.push(';');
            }
        }
        let (what, how) = (
            "a build-script binary could not be self-compiled (no on-disk checkout)",
            "native build-script self-compilation requires an on-disk checkout (no rustc fallback, rules 1 & 3)",
        );
        let words = blaze_own::text::format(
            held,
            core::format_args!(
                "the build script of {package} {version}: no build-script module of {package} {version} with features [{}] in {}: asked for the identity lines {};{beside} {how}",
                features.join(","),
                store.join("build-script/modules").display(),
                asked.iter().map(|line| std::format!("`{line}`")).collect::<std::vec::Vec<_>>().join(" "),
            ),
        );
        // Filed: the store's listing is in this part's source, so the failure stands until a
        // module comes or goes.
        return Ok(Did::FailedSaying(refused(what), held_str(words.as_str(), held)));
    };
    let mut made = Made::new_in(name, held);
    made.out = module_out(&digest);
    Ok(Did::Done(made))
}

/// The identity lines a lookup asks a record for, including the compiler's dependency tag:
/// name, version, the sorted features, optional `files`, `build-deps`, and `producer` digests, and for a
/// native run `NATIVE_MODULE_HEADER` + `target <host>`.
#[expect(clippy::too_many_arguments, reason = "formats the exact identity lines checked by module_where")]
pub(crate) fn asked_lines(
    ran_as: RanAs,
    package: &str,
    version: &str,
    features: &[&str],
    host: &str,
    files: Option<&str>,
    deps: Option<&str>,
    producer: Option<&str>,
) -> std::vec::Vec<std::string::String> {
    let mut sorted = features.to_vec();
    sorted.sort_unstable();
    let mut lines = std::vec![std::format!("name {package}"), std::format!("version {version}"), std::format!("features {}", sorted.join(","))];
    if let Some(hex) = files {
        lines.push(std::format!("files {hex}"));
    }
    if let Some(hex) = deps {
        lines.push(std::format!("build-deps {hex}"));
    }
    if let Some(hex) = producer {
        lines.push(std::format!("{}{hex}", blaze_proc_macro::script_unit::PRODUCED_ID_PREFIX));
    }
    match ran_as {
        RanAs::Native => {
            lines.push(blaze_proc_macro::script_unit::NATIVE_MODULE_HEADER.to_owned());
            lines.push(std::format!("target {host}"));
        }
    }
    lines
}

/// What of `identity` keeps it from answering `asked`: each asked line it lacks, as the record
/// has that line instead (`features ..`, `target ..`) or `(no <line>)`.
pub(crate) fn differing<'i>(asked: &'i [std::string::String], ran_as: RanAs, identity: &'i str) -> impl Iterator<Item = std::string::String> + 'i {
    let RanAs::Native = ran_as;
    asked.iter().filter(|want| !identity.lines().any(|line| line == want.as_str())).map(move |want| {
        let field = want.split(' ').next().unwrap_or_default();
        match identity.lines().find(|line| line.split(' ').next() == Some(field)) {
            Some(has) => std::format!("{has} (asked: {want})"),
            None => std::format!("no `{want}` line"),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{LookupPlan, RanAs, asked_lines, differing, subject};

    /// tempo 2026-11-17: libproc's store record is a native host binary (`target` line); a native
    /// ask is answered by it, a stale v2 native header is named explicitly, and nix's record
    /// lacking the `time` feature shows the record's own features line.
    #[test]
    fn a_lookup_names_the_line_that_differs() {
        let native_header = blaze_proc_macro::script_unit::NATIVE_MODULE_HEADER;
        let libproc = std::format!("{native_header}\nname libproc\nversion 0.14.11\nfeatures \ntoolchain nightly-2026-10-27\ntarget aarch64-apple-darwin\nbuilder bootstrap\n");
        let host = "aarch64-apple-darwin";
        let native = asked_lines(RanAs::Native, "libproc", "0.14.11", &[], host, None, None, None);
        assert_eq!(differing(&native, RanAs::Native, &libproc).count(), 0);
        let stale_native_v2 = "blaze build-script module 2\nname libproc\nversion 0.14.11\nfeatures \ntoolchain nightly-2026-10-27\ntarget aarch64-apple-darwin\nbuilder bootstrap\n";
        let said_native_v2: std::vec::Vec<_> = differing(&native, RanAs::Native, stale_native_v2).collect();
        assert_eq!(said_native_v2, [std::format!("blaze build-script module 2 (asked: {native_header})")]);
        let nix = std::format!("{native_header}\nname nix\nversion 0.31.3\nfeatures default,ioctl,memoffset,socket\ntarget {host}\nbuilder bootstrap\n");
        let asked = asked_lines(RanAs::Native, "nix", "0.31.3", &["time", "default", "ioctl", "memoffset", "socket"], host, None, None, None);
        let said: std::vec::Vec<_> = differing(&asked, RanAs::Native, &nix).collect();
        assert_eq!(said, ["features default,ioctl,memoffset,socket (asked: features default,ioctl,memoffset,socket,time)"]);
        let other_target = std::format!("{native_header}\nname nix\nversion 0.31.3\nfeatures default,ioctl,memoffset,socket\ntarget x86_64-unknown-linux-gnu\nbuilder bootstrap\n");
        let asked = asked_lines(RanAs::Native, "nix", "0.31.3", &["default", "ioctl", "memoffset", "socket"], host, None, None, None);
        let said: std::vec::Vec<_> = differing(&asked, RanAs::Native, &other_target).collect();
        assert_eq!(said, ["target x86_64-unknown-linux-gnu (asked: target aarch64-apple-darwin)"]);
        assert_eq!(differing(&asked, RanAs::Native, &nix).count(), 0, "CONTROL: the record with this host's header and target answers the ask");

        // Producer mismatch is also named explicitly (Issue #3075, Rule 19).
        let old_prod = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let new_prod = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        let old_record = std::format!("{native_header}\nname nix\nversion 0.31.3\nfeatures default\ntarget {host}\nproducer {old_prod}\nbuilder blaze-native\n");
        let asked_new = asked_lines(RanAs::Native, "nix", "0.31.3", &["default"], host, None, None, Some(new_prod));
        let said_prod: std::vec::Vec<_> = differing(&asked_new, RanAs::Native, &old_record).collect();
        assert_eq!(said_prod, [std::format!("producer {old_prod} (asked: producer {new_prod})")]);
    }

    /// Rule 21, the subject in the crate list: a module's subject is the graph's facts alone,
    /// and the files its build dependencies hold key the lookup's source. One script, its
    /// closure's files edited: one subject (so one crate list under one graph key), two sources
    /// (so the lookup runs again). And two closures under one graph source never share a source.
    #[test]
    fn a_closure_edit_moves_the_lookup_s_source_and_not_its_subject() {
        use super::{part_source, part_source_with_dep_probes, seal_part_source};
        use blaze_ids::ContentId;
        use blaze_keyed::proof::scope;
        use blaze_keyed::tracked::CoarseDigest;
        let one = subject(RanAs::Native, "app", "0.1.0", &["default"]);
        assert_eq!(one, subject(RanAs::Native, "app", "0.1.0", &["default"]), "the subject is a function of the graph's facts");
        let graph = ContentId::of("test graph source", b"g");
        let (before, after) = (ContentId::of("test closure", b"dep v1"), ContentId::of("test closure", b"dep v2"));
        assert_ne!(part_source(graph, one, before), part_source(graph, one, after), "an edit under the closure moves the lookup's source");
        assert_ne!(part_source(graph, one, before), part_source(ContentId::of("test graph source", b"h"), one, before), "the graph's source is in it");
        assert_ne!(subject(RanAs::Native, "app", "0.1.0", &[]), one, "features are in the subject");
        assert_ne!(
            part_source_with_dep_probes(graph, one, "aaaa"),
            part_source_with_dep_probes(graph, one, "bbbb"),
            "distinct probe digests move the lookup's source"
        );
        scope(|snap| {
            let proof = seal_part_source(snap, CoarseDigest::new(graph), one, before);
            assert_eq!(proof.read_count(), 2);
            assert_eq!(proof.key(), part_source(graph, one, before));
            proof.discard();
        });
    }

    /// Causal regression for Issue #3075 (Rule 21, Rule 23, Rule 102):
    /// Calling `script_modules::run` with two distinct `ProducerId<Scripts>` (`prod_a` vs `prod_b`):
    /// - `prod_a` hits its own published `builder blaze-native` build-script record (`Did::Done`).
    /// - `prod_b` misses `prod_a`'s record (never reuses it) and names the differing `producer` line.
    /// - Neither hits a legacy untagged `builder blaze-native` record lacking a `producer` line.
    #[test]
    fn script_modules_run_isolates_native_build_script_records_by_scripts_producer() {
        use super::{OUT_DOMAIN, Wanted, name, run, subject};
        use crate::work::Did;
        use blaze_drive::Key;
        use blaze_ids::ContentId;
        use blaze_ids::producer::{Producers, Scripts};
        use blaze_proc_macro::script_unit::{
            NATIVE_BOOTSTRAP_HEADER, NATIVE_SELF_LINE, PRODUCED_ID_PREFIX,
        };
        use bstd::io::{Io, Limits, SimWorld};

        let home = std::env::temp_dir().join(std::format!(
            "blaze-script-modules-producer-test-{}",
            std::process::id()
        ));
        if home.try_exists().expect("inspect test home") {
            std::fs::remove_dir_all(&home).expect("clear previous test home");
        }
        let modules = home.join(blaze_paths::home::ROOT).join("build-script/modules");
        let host = crate::graph::TRIPLE;

        let prod_a = Producers::for_tests(b"script-modules-prod-a").get::<Scripts>();
        let prod_b = Producers::for_tests(b"script-modules-prod-b").get::<Scripts>();
        let hex_a = crate::producers::proc_macro_compiler_id(prod_a);
        let hex_b = crate::producers::proc_macro_compiler_id(prod_b);
        assert_ne!(hex_a, hex_b);

        // Seed a legacy untagged `builder blaze-native` record AND a `prod_a` record.
        let stale = modules.join("stale-untagged");
        std::fs::create_dir_all(&stale).expect("stale dir");
        std::fs::write(
            stale.join("identity"),
            std::format!(
                "{NATIVE_BOOTSTRAP_HEADER}\nname demo\nversion 0.1.0\nfeatures default\ntarget {host}\n{NATIVE_SELF_LINE}\n"
            ),
        )
        .expect("stale identity");
        std::fs::write(stale.join("bin-sha256"), "0000stale\n").expect("stale sha");

        let dir_a = modules.join("prod-a-record");
        std::fs::create_dir_all(&dir_a).expect("dir_a");
        std::fs::write(
            dir_a.join("identity"),
            std::format!(
                "{NATIVE_BOOTSTRAP_HEADER}\nname demo\nversion 0.1.0\nfeatures default\ntarget {host}\n{PRODUCED_ID_PREFIX}{hex_a}\n{NATIVE_SELF_LINE}\n"
            ),
        )
        .expect("dir_a identity");
        let binary = b"producer a";
        let sha = blaze_proc_macro::module::sha256_hex(binary);
        std::fs::write(dir_a.join("script.bin"), binary).expect("dir_a binary");
        std::fs::write(dir_a.join("bin-sha256"), &sha).expect("dir_a sha");

        let io = Io::simulated(SimWorld::new(3075, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let alloc = erased.handle();
        let subj = subject(RanAs::Native, "demo", "0.1.0", &["default"]);
        let task = crate::engine_units::drive_task(
            name(subj),
            Key(subj),
            subj,
            blaze_own::Vec::new_in(alloc),
            blaze_own::Vec::new_in(alloc),
            alloc,
        );
        let home_s = home.to_str().expect("utf8 home");
        let make_wanted = || Wanted {
            script_unit: blaze_unit_graph::UnitId(0),
            ran_as: RanAs::Native,
            package: "demo",
            version: "0.1.0",
            features: &["default"],
            files: None,
            deps: None,
            expected_probes: None,
        };

        // `prod_a` hits its exact record and returns its `bin-sha256` output digest.
        let res_a = run(
            &cx,
            Some(crate::store::HomeRoot::UserHome(home_s)),
            make_wanted(),
            LookupPlan::CheckStore,
            prod_a,
            None,
            crate::engine_status::SlotHandle::NONE,
            &task,
            frame,
        )
        .expect("run prod_a");
        match res_a {
            Did::Done(made) => assert_eq!(made.out, ContentId::of(OUT_DOMAIN, sha.as_bytes())),
            Did::Need(_) | Did::Failed(_) | Did::FailedSaying(..) | Did::Hole(..) => panic!("expected Did::Done for prod_a"),
        }

        // The same broad hit must be ignored after a coordinator miss or when the exact
        // identity needs more inputs. With no compiler this must produce a typed refusal.
        let digest = crate::native_module_compile::Hex64::from_bytes([1; 32]);
        for (plan, deps, expected_probes) in [
            (LookupPlan::ConfirmedMiss, None, None),
            (LookupPlan::CheckStore, Some(digest.as_str()), None),
            (LookupPlan::CheckStore, None, Some(digest)),
            (LookupPlan::CheckStore, Some(digest.as_str()), Some(digest)),
        ] {
            let result = run(
                &cx,
                Some(crate::store::HomeRoot::UserHome(home_s)),
                Wanted { deps, expected_probes, ..make_wanted() },
                plan,
                prod_a,
                None,
                crate::engine_status::SlotHandle::NONE,
                &task,
                frame,
            )
            .expect("exact lookup without a checkout");
            assert!(
                matches!(result, Did::FailedSaying(_, words) if words.contains("on-disk checkout")),
                "unexpected broad hit or error for {plan:?}, deps {deps:?}, probes {expected_probes:?}",
            );
        }

        // `prod_b` MUST NOT reuse `prod_a` or the stale untagged record; with `compile: None` it
        // misses and reports the differing `producer` line.
        let res_b = run(
            &cx,
            Some(crate::store::HomeRoot::UserHome(home_s)),
            make_wanted(),
            LookupPlan::CheckStore,
            prod_b,
            None,
            crate::engine_status::SlotHandle::NONE,
            &task,
            frame,
        )
        .expect("run prod_b");
        match res_b {
            Did::FailedSaying(_, words) => {
                assert!(
                    words.contains(&std::format!("producer {hex_b}")),
                    "expected refusal to name asked producer `{hex_b}`, got: {words}"
                );
            }
            Did::Done(_) | Did::Need(_) | Did::Failed(_) | Did::Hole(..) => panic!("expected Did::FailedSaying miss for upgraded prod_b"),
        }

        // A stale record is a miss. Multiple revisions may coexist in the same store.
        let wanted = Wanted { deps: Some(digest.as_str()), ..make_wanted() };
        let store = home.join(blaze_paths::home::ROOT);
        let lookup = |wanted: &Wanted<'_>| super::lookup_digest(&store, wanted, hex_a.as_str());
        assert_eq!(lookup(&wanted).expect("missing dependency identity"), None);
        let identity = std::fs::read_to_string(dir_a.join("identity")).expect("identity");
        let tagged = std::format!("{identity}build-deps {}\n", digest.as_str());
        std::fs::write(dir_a.join("identity"), &tagged).expect("tag dependencies");
        assert_eq!(lookup(&wanted).expect("exact identity").as_deref(), Some(sha.as_str()));
        assert_eq!(lookup(&Wanted { files: Some("other"), ..wanted }).expect("untagged checkout"), None);
        std::fs::write(dir_a.join("script.bin"), b"corrupt").expect("corrupt binary");
        assert!(lookup(&wanted).is_err(), "mismatched binary");
        std::fs::write(dir_a.join("script.bin"), binary).expect("restore binary");
        assert_eq!(lookup(&make_wanted()).expect("removed dependencies"), None);
        assert_eq!(lookup(&Wanted { deps: Some("different"), ..make_wanted() }).expect("stale dependencies"), None);
        let other = modules.join("other-revision");
        std::fs::create_dir_all(&other).expect("other revision");
        std::fs::write(other.join("identity"), &identity).expect("other identity");
        assert_eq!(lookup(&wanted).expect("exact revision").as_deref(), Some(sha.as_str()));
        // Native input selection verifies the sidecar before the binary probe.
        let mut reads = blaze_proc_macro::include_reads::ReadSet::default();
        reads.record(blaze_proc_macro::include_reads::Scope::Package, "candidate", None).expect("absent candidate");
        reads.write_sidecar(&dir_a, |_| Ok(home.to_path_buf())).expect("publish inputs");
        assert_eq!(lookup(&wanted).expect("still absent").as_deref(), Some(sha.as_str()));
        std::fs::write(home.join("candidate"), b"new input").expect("create candidate");
        assert_eq!(lookup(&wanted).expect("stale sidecar"), None);
        let sidecar = dir_a.join(blaze_proc_macro::include_reads::SIDECAR);
        std::fs::write(&sidecar, b"tampered").expect("damage seal");
        assert!(lookup(&wanted).is_err(), "corrupt sidecar is not a miss");
        std::fs::remove_file(sidecar).expect("restore legacy record");
        std::fs::write(dir_a.join("identity"), std::format!("{tagged}build-deps other\n")).expect("duplicate tag");
        assert!(lookup(&wanted).is_err(), "conflicting dependency identities");

        std::fs::remove_dir_all(&home).expect("clear test home");
    }

    /// Causal regression for Wave 24A `$BLAZE_HOME` isolation (Rule 23, Rule 30):
    /// When `HomeRoot::resolve(Some(blaze_home), Some(user_home))` resolves to
    /// `HomeRoot::BlazeHome`, `script_modules::run` reads ONLY `<BLAZE_HOME>/build-script/modules/`
    /// and NEVER reads or touches `<HOME>/.blaze/build-script/modules/`.
    #[test]
    fn script_modules_run_honors_blaze_home_and_ignores_user_home_dot_blaze() {
        use super::{OUT_DOMAIN, Wanted, name, run, subject};
        use crate::store::HomeRoot;
        use crate::work::Did;
        use blaze_drive::Key;
        use blaze_ids::ContentId;
        use blaze_ids::producer::{Producers, Scripts};
        use blaze_proc_macro::script_unit::{
            NATIVE_BOOTSTRAP_HEADER, NATIVE_SELF_LINE, PRODUCED_ID_PREFIX,
        };
        use bstd::io::{Io, Limits, SimWorld};

        let base = blaze_core::temp::TempDir::for_test("blaze-script-modules-blaze-home-");
        let user_home = base.path().join("user-home");
        let blaze_home = base.path().join("isolated-blaze-home");
        let decoy_dir = user_home
            .join(blaze_paths::home::ROOT)
            .join("build-script/modules/decoy-record");
        let host = crate::graph::TRIPLE;

        let prod = Producers::for_tests(b"script-modules-blaze-home-prod").get::<Scripts>();
        let prod_hex = crate::producers::proc_macro_compiler_id(prod);

        let io = Io::simulated(SimWorld::new(2401, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let frame = cx.frame();

        // Seed a valid record ONLY under `$HOME/.blaze` first (decoy).
        std::fs::create_dir_all(&decoy_dir).expect("decoy dir");
        let identity = blaze_own::text::format(
            frame,
            core::format_args!(
                "{NATIVE_BOOTSTRAP_HEADER}\nname demo\nversion 0.1.0\nfeatures default\ntarget {host}\n{PRODUCED_ID_PREFIX}{prod_hex}\n{NATIVE_SELF_LINE}\n"
            ),
        );
        std::fs::write(decoy_dir.join("identity"), identity.as_str()).expect("decoy identity");
        std::fs::write(decoy_dir.join("bin-sha256"), "decoy_from_user_home\n").expect("decoy sha");
        let erased = blaze_own::Erased::new(frame);
        let alloc = erased.handle();
        let subj = subject(RanAs::Native, "demo", "0.1.0", &["default"]);
        let task = crate::engine_units::drive_task(
            name(subj),
            Key(subj),
            subj,
            blaze_own::Vec::new_in(alloc),
            blaze_own::Vec::new_in(alloc),
            alloc,
        );
        let make_wanted = || Wanted {
            script_unit: blaze_unit_graph::UnitId(0),
            ran_as: RanAs::Native,
            package: "demo",
            version: "0.1.0",
            features: &["default"],
            files: None,
            deps: None,
            expected_probes: None,
        };

        let user_home_s = user_home.to_str().expect("utf8 user_home");
        let blaze_home_s = blaze_home.to_str().expect("utf8 blaze_home");
        let resolved = HomeRoot::resolve(Some(blaze_home_s), Some(user_home_s));
        assert!(resolved == Some(HomeRoot::BlazeHome(blaze_home_s)));
        assert_eq!(resolved.expect("resolved").store_dir(), blaze_home);

        // 1. With `$BLAZE_HOME` empty and `$HOME/.blaze` populated, lookup MUST MISS (zero reads
        //    from `$HOME/.blaze`) and report `$BLAZE_HOME/build-script/modules` in the refusal.
        let miss = run(
            &cx,
            resolved,
            make_wanted(),
            LookupPlan::CheckStore,
            prod,
            None,
            crate::engine_status::SlotHandle::NONE,
            &task,
            frame,
        )
        .expect("run miss");
        match miss {
            Did::FailedSaying(_, words) => {
                assert!(
                    words.contains(blaze_home_s),
                    "expected miss diagnostic to reference BLAZE_HOME `{blaze_home_s}`, got: {words}"
                );
                assert!(
                    !words.contains("user-home"),
                    "lookup under BLAZE_HOME must never fall back to HOME/.blaze, got: {words}"
                );
            }
            Did::Done(_) | Did::Need(_) | Did::Failed(_) | Did::Hole(..) => panic!("expected miss when record exists only under HOME/.blaze"),
        }

        // 2. Seed a distinct record directly under `$BLAZE_HOME/build-script/modules/` -> MUST HIT
        //    `$BLAZE_HOME`'s exact digest (not `$HOME/.blaze`'s decoy).
        let bhome_dir = blaze_home.join("build-script/modules/bhome-record");
        std::fs::create_dir_all(&bhome_dir).expect("bhome dir");
        std::fs::write(bhome_dir.join("identity"), identity.as_str()).expect("bhome identity");
        let binary = b"real_from_blaze_home";
        let sha = blaze_proc_macro::module::sha256_hex(binary);
        std::fs::write(bhome_dir.join("script.bin"), binary).expect("bhome binary");
        std::fs::write(bhome_dir.join("bin-sha256"), &sha).expect("bhome sha");

        let hit = run(
            &cx,
            resolved,
            make_wanted(),
            LookupPlan::CheckStore,
            prod,
            None,
            crate::engine_status::SlotHandle::NONE,
            &task,
            frame,
        )
        .expect("run hit");
        match hit {
            Did::Done(made) => assert_eq!(
                made.out,
                ContentId::of(OUT_DOMAIN, sha.as_bytes()),
                "must resolve build-script module from BLAZE_HOME, never HOME/.blaze"
            ),
            Did::Need(_) | Did::Failed(_) | Did::FailedSaying(..) | Did::Hole(..) => panic!("expected Did::Done from BLAZE_HOME"),
        }
    }
}
