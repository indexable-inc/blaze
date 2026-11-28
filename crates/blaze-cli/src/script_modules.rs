//! A build script's compiled `wasm64` (`memory64`) module, resolved and self-compiled on miss by
//! a `MacroModule` task (decision D115 (c); ONE mechanism with proc-macro modules in `macros.rs`,
//! rule 30).
//!
//! - **Hit**: returns a record whose `out` is the module's `wasm-sha256` (or `bin-sha256` for
//!   Tier-2 native host scripts) and whose payload is empty.
//! - **Miss (`RanAs::Wasm`)**: self-compiles the pure-Rust `build.rs` crate and its build-dep
//!   closure via `blaze-lir -> wasm64-blaze-wasip1` (`wasm64_compile::compile_build_script`, zero
//!   `rustc`), atomically publishes the content-addressed record to
//!   `<home>/.blaze/v2/build-script/modules/<key>`, and returns `Did::Done` immediately so wave 1
//!   `Script` tasks execute it in the same command.
//! - **Tier-2 (`RanAs::Native`) or unsupported native FFI**: fails with a clear, typed error
//!   naming the crate, version, features, and unsupported native requirement (rules 1 & 3: no
//!   fallback to `rustc`).

use blaze_drive::{Kind, Name, Task, TaskFailure, Why};
use blaze_ids::ContentId;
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
// "2": wasm build-script module lookups require `script_unit::MODULE_HEADER` (v4), invalidating
// cached `MacroModule` task records that pointed at pre-v4 modules.
// "3": wasm build-script module lookups require `script_unit::WASM_MODULE_HEADER` (v5) after
// `blaze-build` `bind_let_place` peeled-reference deref fix, invalidating cached `MacroModule`
// task records that pointed at stale v4 wasm build-script modules.
// "4": wasm build-script module lookups require `script_unit::WASM_MODULE_HEADER` (v6:
// wasm64-blaze-wasip1 target-specific dependency resolution + lock-closure deps digest),
// invalidating cached `MacroModule` task records that pointed at pre-v6 modules.
// "5": wasm build-script module lookups require `script_unit::WASM_MODULE_HEADER` (v7) after
// `blaze-build` `ScopeEnd`/`TempScopeEnd` adjusted-repr fix, invalidating cached `MacroModule`
// task records that pointed at pre-v7 wasm64 build-script modules.
// "6": wasm build-script module lookups require `script_unit::WASM_MODULE_HEADER` (v8) after
// adding target-level `getrandom_backend="custom"` for `wasm64-blaze-wasip1` (Rule 21),
// invalidating cached `MacroModule` task records that pointed at pre-v8 wasm64 modules.
// "7": the source holds the lock closure's files digest beside the graph's source and the
// subject (the content the subject held before subject 5).
const SOURCE_DOMAIN: &str = "blaze-cli build-script module source 7";
const OUT_DOMAIN: &str = "blaze-cli build-script module out 2";

/// The rule a lookup's failure names.
pub(crate) const RULE: &str = "script_modules.rs";

/// What a build script's module is named by: the run's placement (D112: a wasm module or a
/// host binary), the script unit's package, version and features (sorted and without repeats,
/// as the graph holds them), each field length-prefixed. Only what the graph's key covers: the
/// subject is in the crate list (blaze-world crate_list.rs, a module row), sealed with the
/// graph's record, so a fact of the checkout's files here would be two values under one key
/// (rule 21). The files the module is compiled from key its lookup's source ([`part_source`]).
pub(crate) fn subject(ran_as: RanAs, package: &str, version: &str, features: &[&str]) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new(SUBJECT_DOMAIN);
    hasher.update(&[ran_as as u8]);
    for field in [package, version].into_iter().chain(features.iter().copied()) {
        hasher.update(&(field.len() as u64).to_le_bytes());
        hasher.update(field.as_bytes());
    }
    hasher.finish()
}

/// The lookup task's name for the module of `subject`.
pub(crate) fn name(subject: ContentId) -> Name {
    Name::new(Kind::MacroModule, subject)
}

/// The lookup's part source: the graph's source (which holds the module store's listing and the
/// script's own files, units.rs `lay`), the subject, and `closure`, the files digest of the
/// checkout path packages the script's package reaches in `Cargo.lock` (units.rs
/// `script_closure_digests`): every input the module is compiled from (rule 21). Made by names.rs
/// `Names::script_module_source` alone, which holds the digests.
pub(crate) fn part_source(graph_source: ContentId, subject: ContentId, closure: ContentId) -> ContentId {
    let mut source = [0u8; 96];
    source[..32].copy_from_slice(&graph_source.0);
    source[32..64].copy_from_slice(&subject.0);
    source[64..].copy_from_slice(&closure.0);
    ContentId::of(SOURCE_DOMAIN, &source)
}

/// The lookup's part source when the build script's `wasm64-blaze-wasip1` closure executes
/// dependency build scripts: mixes `probes_hex` into `part_source` so derived-fact pin or live
/// C-probe answerer changes invalidate the `MacroModule` task itself (rules 21 and 60).
pub(crate) fn part_source_with_dep_probes(
    graph_source: ContentId,
    subject: ContentId,
    probes_hex: &str,
) -> ContentId {
    let mut buf = [0u8; 128];
    if let Some(dst) = buf.get_mut(..32) {
        dst.copy_from_slice(&graph_source.0);
    }
    if let Some(dst) = buf.get_mut(32..64) {
        dst.copy_from_slice(&subject.0);
    }
    let bytes = probes_hex.as_bytes();
    let take = bytes.len().min(64);
    if let (Some(dst), Some(src)) = (buf.get_mut(64..64 + take), bytes.get(..take)) {
        dst.copy_from_slice(src);
    }
    ContentId::of(SOURCE_DOMAIN, &buf)
}

/// A module lookup a crate's script reads: its subject, the world index of the crate reading
/// it, and the script unit's package, version, features, and digests (from the graph, held to the
/// end of the command with the names world). Made in names.rs `world`.
pub(crate) struct ScriptModule {
    pub subject: ContentId,
    pub crate_at: usize,
    pub script_unit: blaze_unit_graph::UnitId,
    pub ran_as: RanAs,
    pub package: &'static str,
    pub version: &'static str,
    pub features: &'static [&'static str],
    pub files: Option<&'static str>,
    pub deps: Option<&'static str>,
}

/// What one lookup is for: the run's placement and the script unit's exact graph id, package,
/// version, features, optional path-package `files` digest, and optional build-dependency `deps`
/// digest.
pub(crate) struct Wanted<'w> {
    pub script_unit: blaze_unit_graph::UnitId,
    pub ran_as: RanAs,
    pub package: &'w str,
    pub version: &'w str,
    pub features: &'w [&'w str],
    pub files: Option<&'w str>,
    pub deps: Option<&'w str>,
    /// Planned dependency-probe identity frozen during planning (when this build script's
    /// `wasm64-blaze-wasip1` closure executes dependency build scripts), verified again before
    /// publishing on a cache miss (Rule 21).
    pub expected_probes: Option<crate::wasm64_compile::Hex64>,
}

/// One build-script module lookup & on-miss `wasm64` self-compile: looks up
/// `<home>/.blaze/v2/build-script/modules/<key>` matching `wanted`, and on a `RanAs::Wasm` miss
/// self-compiles the build script directly via `blaze-lir -> wasm64-blaze-wasip1` (zero `rustc`).
pub(crate) fn run<'b>(
    cx: &Cx,
    home: Option<&str>,
    wanted: Wanted<'_>,
    compile: Option<crate::wasm64_compile::CompileInputs<'_>>,
    task: &Task<'_>,
    held: &'b bstd::mem::Frame,
) -> Result<Did<'b>, CliError> {
    let _cx = cx.span("script module: look the module up");
    let name = task.name;
    let refused = |what: &'static str| TaskFailure { name, why: Why::Refused { what, rule: RULE } };
    let Some(home) = home else {
        return Ok(Did::Hole(refused("no home: the module store is under it"), "the build-script module store is under the home, and HOME is not set"));
    };
    let store = std::path::Path::new(home).join(".blaze/v2");
    let Wanted { script_unit, ran_as, package, version, features, files, deps, expected_probes } = wanted;
    let host = crate::graph::TRIPLE;
    let (found, digest_file) = match ran_as {
        RanAs::Wasm => (blaze_proc_macro::script_unit::module_of_files_and_deps(&store, package, version, features, files, deps), "wasm-sha256"),
        RanAs::Native => (blaze_proc_macro::script_unit::module_of_native_files(&store, package, version, features, host, files), "bin-sha256"),
    };
    let unread = |error: &blaze_proc_macro::script_unit::ModuleLookupError| {
        let words = bstd::mem::format_in!(held, "the build script of {package} {version}: {error}");
        Did::Hole(refused("the module store could not be read"), held_str(words.as_str(), held))
    };
    let found = match found {
        Ok(found) => found,
        Err(error) => return Ok(unread(&error)),
    };
    let Some(record) = found else {
        if ran_as == RanAs::Wasm
            && let Some(inputs) = compile
        {
            let _compile_cx = cx.span("script module: self-compile build.rs to wasm64");
            match crate::wasm64_compile::compile_build_script(cx, &store, inputs, script_unit, package, version, features, deps, expected_probes) {
                Ok(wasm_sha256) => {
                    let mut made = Made::new_in(name, held);
                    made.out = ContentId::of(OUT_DOMAIN, wasm_sha256.trim().as_bytes());
                    return Ok(Did::Done(made));
                }
                Err(why) => {
                    let words = bstd::mem::format_in!(
                        held,
                        "the build script of {package} {version}: wasm64 self-compilation failed: {why}"
                    );
                    if why.is_hole() {
                        return Ok(Did::Hole(
                            refused("the wasm64 sysroot/module store could not be read"),
                            held_str(words.as_str(), held),
                        ));
                    }
                    let what = if why.is_tier2() {
                        "build-script requires Tier-2 native/host features unsupported in wasm64"
                    } else {
                        "build-script wasm64 self-compilation failed"
                    };
                    return Ok(Did::FailedSaying(
                        refused(what),
                        held_str(words.as_str(), held),
                    ));
                }
            }
        }
        let asked = asked_lines(ran_as, package, version, features, host, files, deps);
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
        let (what, how) = match ran_as {
            RanAs::Wasm => (
                "a build-script module could not be self-compiled (no on-disk checkout)",
                "wasm64 self-compilation requires an on-disk checkout (no rustc fallback, rules 1 & 3)",
            ),
            RanAs::Native => (
                "Tier-2 native build script requires host C/native toolchain (unsupported in wasm64)",
                "this build script is classified Tier-2 native (requires C compilation / host native tools for target host and cannot be self-compiled to wasm64; no rustc fallback, rules 1 & 3)",
            ),
        };
        let words = bstd::mem::format_in!(
            held,
            "the build script of {package} {version}: no build-script module of {package} {version} with features [{}] in {}: asked for the identity lines {};{beside} {how}",
            features.join(","),
            store.join("build-script/modules").display(),
            asked.iter().map(|line| std::format!("`{line}`")).collect::<std::vec::Vec<_>>().join(" "),
        );
        // Filed: the store's listing is in this part's source, so the failure stands until a
        // module comes or goes.
        return Ok(Did::FailedSaying(refused(what), held_str(words.as_str(), held)));
    };
    let digest_at = record.join(digest_file);
    let digest = match std::fs::read_to_string(&digest_at) {
        Ok(digest) => digest,
        Err(error) => {
            let words = bstd::mem::format_in!(held, "the build script of {package} {version}: its module's digest {}: {error}", digest_at.display());
            return Ok(Did::Hole(refused("the module store could not be read"), held_str(words.as_str(), held)));
        }
    };
    let mut made = Made::new_in(name, held);
    made.out = ContentId::of(OUT_DOMAIN, digest.trim().as_bytes());
    Ok(Did::Done(made))
}

/// The identity lines a lookup asks a record for (what `script_unit::module_where` matches):
/// name, version, the sorted features, optional `files` and `deps` digests, and for a native run
/// `NATIVE_MODULE_HEADER` + `target <host>`; for a wasm run, `WASM_MODULE_HEADER` + the process
/// shim this binary answers (`script_unit::shim_line`), so a module built with another header or
/// shim is named by that line.
pub(crate) fn asked_lines(
    ran_as: RanAs,
    package: &str,
    version: &str,
    features: &[&str],
    host: &str,
    files: Option<&str>,
    deps: Option<&str>,
) -> std::vec::Vec<std::string::String> {
    let mut sorted = features.to_vec();
    sorted.sort_unstable();
    let mut lines = std::vec![std::format!("name {package}"), std::format!("version {version}"), std::format!("features {}", sorted.join(","))];
    if let Some(hex) = files {
        lines.push(std::format!("files {hex}"));
    }
    if let Some(hex) = deps {
        lines.push(std::format!("deps {hex}"));
    }
    match ran_as {
        RanAs::Native => {
            lines.push(blaze_proc_macro::script_unit::NATIVE_MODULE_HEADER.to_owned());
            lines.push(std::format!("target {host}"));
        }
        RanAs::Wasm => {
            lines.push(blaze_proc_macro::script_unit::WASM_MODULE_HEADER.to_owned());
            lines.push(blaze_proc_macro::script_unit::shim_line());
        }
    }
    lines
}

/// What of `identity` keeps it from answering `asked`: each asked line it lacks, as the record
/// has that line instead (`features ..`, `target ..`) or `(no <line>)`; and, for a wasm ask, the
/// record's own `target` line (a native host binary is not a module).
pub(crate) fn differing<'i>(asked: &'i [std::string::String], ran_as: RanAs, identity: &'i str) -> impl Iterator<Item = std::string::String> + 'i {
    let lacking = asked.iter().filter(|want| !identity.lines().any(|line| line == want.as_str())).map(move |want| {
        let field = want.split(' ').next().unwrap_or_default();
        match identity.lines().find(|line| line.split(' ').next() == Some(field)) {
            Some(has) => std::format!("{has} (asked: {want})"),
            None => std::format!("no `{want}` line"),
        }
    });
    let native_record = identity.lines().find(|line| ran_as == RanAs::Wasm && line.starts_with("target ")).map(|has| std::format!("{has} (a native host binary; asked: a wasm module)"));
    lacking.chain(native_record)
}

#[cfg(test)]
mod tests {
    use super::{RanAs, asked_lines, differing, subject};

    /// tempo 2026-11-17: libproc's store record is a native host binary (`target` line). A wasm
    /// ask is refused on that line, a native ask is answered by it; nix's record lacks the
    /// `time` feature the ask names, and the refusal shows the record's own features line.
    #[test]
    fn a_lookup_names_the_line_that_differs() {
        let wasm_header = blaze_proc_macro::script_unit::WASM_MODULE_HEADER;
        let native_header = blaze_proc_macro::script_unit::NATIVE_MODULE_HEADER;
        let libproc = std::format!("{native_header}\nname libproc\nversion 0.14.11\nfeatures \ntoolchain nightly-2026-10-27\ntarget aarch64-apple-darwin\nbuilder bootstrap\n");
        let host = "aarch64-apple-darwin";
        let native = asked_lines(RanAs::Native, "libproc", "0.14.11", &[], host, None, None);
        assert_eq!(differing(&native, RanAs::Native, &libproc).count(), 0);
        let stale_native_v2 = "blaze build-script module 2\nname libproc\nversion 0.14.11\nfeatures \ntoolchain nightly-2026-10-27\ntarget aarch64-apple-darwin\nbuilder bootstrap\n";
        let said_native_v2: std::vec::Vec<_> = differing(&native, RanAs::Native, stale_native_v2).collect();
        assert_eq!(said_native_v2, [std::format!("blaze build-script module 2 (asked: {native_header})")]);
        let shim = blaze_proc_macro::script_unit::shim_line();
        let wasm = asked_lines(RanAs::Wasm, "libproc", "0.14.11", &[], host, None, None);
        let said: std::vec::Vec<_> = differing(&wasm, RanAs::Wasm, &libproc).collect();
        assert_eq!(
            said,
            [
                std::format!("{native_header} (asked: {wasm_header})"),
                std::format!("no `{shim}` line"),
                "target aarch64-apple-darwin (a native host binary; asked: a wasm module)".to_owned(),
            ]
        );
        let nix = std::format!("{wasm_header}\nname nix\nversion 0.31.3\nfeatures default,ioctl,memoffset,socket\n{shim}\nbuilder bootstrap\n");
        let asked = asked_lines(RanAs::Wasm, "nix", "0.31.3", &["time", "default", "ioctl", "memoffset", "socket"], host, None, None);
        let said: std::vec::Vec<_> = differing(&asked, RanAs::Wasm, &nix).collect();
        assert_eq!(said, ["features default,ioctl,memoffset,socket (asked: features default,ioctl,memoffset,socket,time)"]);
        // A module built with another process shim (before `found`, guest/script_process.rs)
        // is named by that line: what its rebuild changes.
        let stale = std::format!("{wasm_header}\nname nix\nversion 0.31.3\nfeatures default,ioctl,memoffset,socket\nshim c1a4bffa83fc8f619c4daf0a3c0121cc1079b345b415a6d553a910a8e8a6ede6\nbuilder bootstrap\n");
        let asked = asked_lines(RanAs::Wasm, "nix", "0.31.3", &["default", "ioctl", "memoffset", "socket"], host, None, None);
        let said: std::vec::Vec<_> = differing(&asked, RanAs::Wasm, &stale).collect();
        assert_eq!(said, [std::format!("shim c1a4bffa83fc8f619c4daf0a3c0121cc1079b345b415a6d553a910a8e8a6ede6 (asked: {shim})")]);
        // A stale v3 wasm module header is named explicitly as differing from the current wasm header.
        let stale_v3 = std::format!("blaze build-script module 3\nname nix\nversion 0.31.3\nfeatures default,ioctl,memoffset,socket\n{shim}\nbuilder bootstrap\n");
        let said: std::vec::Vec<_> = differing(&asked, RanAs::Wasm, &stale_v3).collect();
        assert_eq!(said, [std::format!("blaze build-script module 3 (asked: {wasm_header})")]);
        assert_eq!(differing(&asked, RanAs::Wasm, &nix).count(), 0, "CONTROL: the record with this host's header and shim answers the ask");
        // A native and a wasm ask of one script are two lookups.
        assert_ne!(subject(RanAs::Native, "libproc", "0.14.11", &[]), subject(RanAs::Wasm, "libproc", "0.14.11", &[]));
    }

    /// Rule 21, the subject in the crate list: a module's subject is the graph's facts alone,
    /// and the files its build dependencies hold key the lookup's source. One script, its
    /// closure's files edited: one subject (so one crate list under one graph key), two sources
    /// (so the lookup runs again). And two closures under one graph source never share a source.
    #[test]
    fn a_closure_edit_moves_the_lookup_s_source_and_not_its_subject() {
        use super::part_source;
        use blaze_ids::ContentId;
        let one = subject(RanAs::Wasm, "app", "0.1.0", &["default"]);
        assert_eq!(one, subject(RanAs::Wasm, "app", "0.1.0", &["default"]), "the subject is a function of the graph's facts");
        let graph = ContentId::of("test graph source", b"g");
        let (before, after) = (ContentId::of("test closure", b"dep v1"), ContentId::of("test closure", b"dep v2"));
        assert_ne!(part_source(graph, one, before), part_source(graph, one, after), "an edit under the closure moves the lookup's source");
        assert_ne!(part_source(graph, one, before), part_source(ContentId::of("test graph source", b"h"), one, before), "the graph's source is in it");
        assert_ne!(subject(RanAs::Wasm, "app", "0.1.0", &[]), one, "features are in the subject");
    }
}
