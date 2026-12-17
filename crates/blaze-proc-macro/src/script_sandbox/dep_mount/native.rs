//! A NATIVE build script's `links` dependencies (D112, brief N8, main's ruling of 2026-11-16):
//! where a producer's output tree is seen is a fact of the CONSUMING run, never of a record.
//!
//! A producer's record names each path-valued metadata output (`cargo::metadata=include=..`,
//! `root=..`) under one of two trees: its `OUT_DIR` tree (its outputs record's files) or the
//! tree it was served (its package). What a value means is its tree and its place in it;
//! [`super::resolve`] is THE one function that turns it into the text a run is given, by the
//! run's [`Sight`] of those trees:
//!
//! - a wasm run ([`Sight::Wasm`], [`super::view`]) sees them at virtual mounts of its sandbox;
//! - a native run ([`Sight::Native`], [`lay`] here) sees them at REAL folders under a private
//!   root of its own (`<work>/<rel>`): `<root>/<links>/out` and `<root>/<links>/package`, the
//!   same relative places inside. [`lay`] writes exactly the producers' recorded files there
//!   before the script starts, and the run grants those folders READ-ONLY (they go in
//!   [`crate::native_script::NativeScript::reads`]; the only folder written stays `OUT_DIR`).
//!
//! A value under neither tree is refused, naming the variable and the producer
//! ([`DepViewError::Outside`]); nothing is passed through as written (rule 3).
//!
//! What the native script prints back that names a laid folder is written as the wasm sight
//! names it ([`Laid::shown`]), so its record holds no path of this run (rule 25), the same bytes
//! a wasm run of the key would keep.
//!
//! Deterministic: the values are a function of the producers' records and `root`; the folders
//! are sorted, each once; their files are the records' bytes, in their sorted order.
//!
//! Floor: the producers' files are written once per run that is not answered by its record
//! (one pass over bytes the run reads anyway); a record hit lays nothing. Cloning from the
//! store where the volume allows is the next step down (the producers' bytes are held in
//! memory here, `DepProducer::out`, not as store files).

use core::{fmt, time::Duration};
use std::path::Path;

use blaze_build_script::{
    dep_paths::{DepMount, Sight},
    env::DepMetadata,
};
use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_own::Alloc;
use bstd::{fs::Durable, mem::TASK_FRAME};

use super::{DepProducer, DepViewError, resolve};
use crate::{
    guarded::Scratch,
    native_script::{listed_under, remove},
    script_sandbox::Tree,
};

/// What a native run is given of its `links` dependencies.
#[derive(Debug)]
pub struct Laid<'a> {
    /// Each pair's value as the native run sees it, in the order of the `deps` given.
    pub values: GuardedVec<'a, GuardedString<'a>>,
    /// The folders laid, sorted, each once: granted read-only, and nothing else of the
    /// producers is.
    pub folders: GuardedVec<'a, GuardedString<'a>>,
    /// Each laid folder with the text the wasm sight gives it, for the run's output: what the
    /// script prints under a laid folder is kept as the record's form.
    pub shown: GuardedVec<'a, (GuardedString<'a>, GuardedString<'a>)>,
}

/// Why a native run's `links` dependencies could not be laid; each names the thing.
#[derive(Debug)]
pub enum LayError {
    /// A value cannot be resolved (outside both trees, no producer, climbing out).
    View(DepViewError),
    /// A producer whose served tree is a workspace folder: a native run is laid fetched
    /// packages' trees only (not built: refused by name, rule 3).
    MemberTree { links: String },
    /// A `links` value that is not one plain path part, so it cannot name a folder.
    LinksName { links: String },
    /// A folder or file could not be made.
    Files { folder: String, why: String },
}

impl From<DepViewError> for LayError {
    fn from(error: DepViewError) -> LayError {
        LayError::View(error)
    }
}

impl fmt::Display for LayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LayError::View(error) => write!(f, "{error}"),
            LayError::MemberTree { links } => write!(
                f,
                "the `links = \"{links}\"` package is a workspace member whose metadata names its workspace: a native build script is given fetched packages' trees only (D112, brief N8; not built)"
            ),
            LayError::LinksName { links } => {
                write!(f, "`links = \"{links}\"` is not one plain path part, so its files cannot be laid for a native build script (D112, brief N8)")
            }
            LayError::Files { folder, why } => write!(f, "{folder}: laying a `links` dependency's files for a native build script: {why}"),
        }
    }
}

impl core::error::Error for LayError {}

/// Lays the trees `deps` name under `<work>/<rel>` and gives each pair's value as the native
/// run sees it. `work` is the command's canonical work folder; `work_dir` is the caller's
/// already-open directory capability over `work`; `rel` a relative folder of this run's own
/// (`deps/<run key>`), emptied first. `producers` are the reading script's `links` producers,
/// each with its `links`.
pub fn lay<'a>(
    work_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    work: &str,
    rel: &str,
    producers: &[(&str, &DepProducer)],
    deps: &[DepMetadata<'_>],
    alloc: Alloc<'a>,
) -> Result<Laid<'a>, LayError> {
    lay_with_area(work_dir, work, rel, None, producers, deps, alloc)
}

/// Like [`lay`], also streaming stored `OUT_DIR` files from `file_area` into
/// private files. Publish each only after its digest matches the record.
pub fn lay_with_area<'a>(
    work_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    work: &str,
    rel: &str,
    file_area: Option<&Path>,
    producers: &[(&str, &DepProducer)],
    deps: &[DepMetadata<'_>],
    alloc: Alloc<'a>,
) -> Result<Laid<'a>, LayError> {
    let work = work.trim_end_matches('/');
    crate::include_reads::validate(rel).map_err(|error| LayError::Files { folder: rel.to_owned(), why: error.to_string() })?;
    let root = format!("{work}/{rel}");
    let resolved = with alloc = alloc { resolve(Sight::Native { root: &root }, producers, deps) }?;

    // Each folder once, sorted: (where the native run sees it, where the wasm sight does, its
    // inline files, its stored files). Two pairs under one tree share it.
    let mut places = with alloc = alloc { Scratch::with_capacity(resolved.serve.len().min(4096)) };
    for &(mount, producer) in resolved.serve.iter() {
        let links = match mount {
            DepMount::Out { links, .. } | DepMount::Tree { links } => links,
        };
        if links.contains('/') || crate::include_reads::validate(links).is_err() {
            return Err(LayError::LinksName { links: links.to_owned() });
        }
        let (files, stored): (&[(String, Vec<u8>)], &[(String, [u8; 32])]) = match mount {
            DepMount::Out { .. } => {
                if let Some(file) = producer.stored.first().or_else(|| producer.stored_files.first().map(|(name, _)| name)).filter(|_| file_area.is_none()) {
                    return Err(LayError::View(DepViewError::StoredOut { links: links.to_owned(), file: file.clone() }));
                }
                (producer.out.as_slice(), producer.stored_files.as_slice())
            }
            DepMount::Tree { .. } => match &producer.tree {
                Tree::Mem { files, submodules, .. } => {
                    if let Some((sub, commit)) = submodules.first() {
                        let hex = blaze_hex::Hex(commit);
                        return Err(LayError::Files {
                            folder: sub.as_str().to_owned(),
                            why: format!("dependency `links = \"{links}\"` contains unpopulated git submodule `{sub}` at commit {hex}"),
                        });
                    }
                    (files.as_slice(), &[])
                }
                // The wasm sight serves a member's workspace as the reader's own tree; a
                // native run is not given a workspace folder (not built).
                Tree::Dir(_) => return Err(LayError::MemberTree { links: links.to_owned() }),
            },
        };
        for name in files.iter().map(|(name, _)| name).chain(stored.iter().map(|(name, _)| name)) {
            crate::include_reads::validate(name).map_err(|error| LayError::Files { folder: root.clone(), why: error.to_string() })?;
        }
        let mut native = GuardedString::new_in(alloc);
        Sight::Native { root: &root }.seen_at(mount, &mut native);
        let mut shown = GuardedString::new_in(alloc);
        Sight::Wasm.seen_at(mount, &mut shown);
        with alloc = alloc { places.push((native, shown, files, stored)) };
    }
    places.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    places.reverse();
    if places.is_empty() {
        return Ok(Laid { values: resolved.values, folders: GuardedVec::new_in(alloc), shown: GuardedVec::new_in(alloc) });
    }

    empty(work_dir, rel, &root, alloc)?;
    let io = work_dir.world();
    let world = work_dir;
    let mut folders: GuardedVec<'a, GuardedString<'a>> = GuardedVec::with_capacity_in(places.len().min(4096), alloc);
    let mut shown: GuardedVec<'a, (GuardedString<'a>, GuardedString<'a>)> = GuardedVec::with_capacity_in(places.len().min(4096), alloc);
    while let Some((native, wasm, files, stored)) = places.pop() {
        if shown.last().map_or(false, |(previous, _)| previous.as_str() == native.as_str()) {
            continue;
        }
        let folder = native.as_str();
        let failed = |why: String| LayError::Files { folder: folder.to_owned(), why };
        // Under `work` by construction (`root` is `<work>/<rel>`).
        let under = folder.strip_prefix(work).map(|r| r.trim_start_matches('/')).ok_or_else(|| failed("not under the work folder".to_owned()))?;
        let cx = io.cx(Duration::from_secs(60), TASK_FRAME).map_err(|error| failed(format!("its world stopped: {error:?}")))?;
        let empty_tree = files.is_empty() && stored.is_empty();
        // An empty tree is laid as an empty folder (a marker written, then removed).
        let marker: [(String, Vec<u8>); 1] = [(".blaze-made".to_owned(), Vec::new())];
        let all = if empty_tree { marker.as_slice() } else { files };
        for (name, bytes) in all {
            let at = format!("{under}/{name}");
            let path = bstd::path::Path::new(&at).map_err(|error| failed(format!("{name}: not a relative path: {error:?}")))?;
            let file = world.create(&cx, &path).map_err(|e| failed(format!("{name}: {e}")))?;
            // A failed write closes the file before its error is told: the handle is linear,
            // and `?` on the write left it open, dropped.
            if let Err(e) = file.write_at(&cx, 0, bytes, Durable::No) {
                return Err(match file.close(&cx, Durable::No) {
                    Ok(_) => failed(format!("{name}: {e}")),
                    Err(closed) => failed(format!("{name}: {e}; and its close: {closed}")),
                });
            }
            file.close(&cx, Durable::No).map_err(|e| failed(format!("{name}: {e}")))?;
        }
        if let Some(area) = file_area.filter(|_| !stored.is_empty()) {
            use crate::include_reads::{digest_file, ensure_child, open_relative, open_root, stage_file};
            let source = open_root(area).map_err(|e| failed(format!("stored file area: {e}")))?;
            let work_root = open_root(Path::new(work)).map_err(|e| failed(format!("work root: {e}")))?;
            for (name, digest) in stored {
                let mut digits = [0u8; 64];
                let io_error = |e: std::io::Error| failed(format!("{name}: {e}"));
                let hex = blaze_hex::encode_into(digest, &mut digits).map_err(|e| failed(format!("{name}: {e}")))?;
                let input = open_relative(&source, hex).map_err(io_error)?
                    .ok_or_else(|| failed(format!("{name}: missing stored OUT_DIR file")))?;
                let mut parts = name.rsplit('/');
                let leaf = parts.next().ok_or_else(|| failed("missing stored file name".to_owned()))?;
                let mut parent = None;
                for part in under.split('/').chain(parts.rev()) {
                    parent = Some(ensure_child(parent.as_ref().unwrap_or(&work_root), part).map_err(io_error)?);
                }
                stage_file(parent.as_ref().unwrap_or(&work_root), io_error, |stage| {
                    if digest_file(input, stage).map_err(io_error)? != *digest {
                        return Err(failed(format!("{name}: stored OUT_DIR SHA-256 mismatch")));
                    }
                    Ok((Some(leaf.to_owned()), ()))
                })?;
            }
        }
        if empty_tree {
            let under_path = bstd::path::Path::new(under).map_err(|e| failed(e.to_string()))?;
            let sub_dir = world.subdir(&under_path);
            remove(&sub_dir, folder, ".blaze-made").map_err(|e| failed(e.to_string()))?;
        }
        folders.push(GuardedString::from_str_in(native.as_str(), alloc));
        shown.push((native, wasm));
    }
    Ok(Laid { values: resolved.values, folders, shown })
}

#[cfg(test)]
mod tests {
    use crate::TestValue;
    use std::sync::Arc;

    use blaze_build_script::outputs::{FileLimits, OutputsRef};
    use blaze_build_script::{Outputs, instr::OutputLimits};
    use blaze_manifest::lock::LockId;
    use blaze_unit_graph::{Resolver, Unit, UnitGraph, UnitId, UnitKind};
    use crate::native_unit::tests::{unit as host_unit, unit_graph, unit_text};

    use super::lay;
    use crate::script_sandbox::{ScriptRoot, Tree};
    use crate::script_unit::{GivenRun, UnitScriptError, served_links};

    const LZ4_OUT: &str = "/target/debug/build/lz4-sys-0123456789abcdef/out";
    const HEADER: &[u8] = b"#define LZ4_VERSION_MAJOR 1\n";

    fn unit(package: u32, name: &str, kind: UnitKind<'static>, deps: &[u32], build_script: Option<u32>, links: Option<&str>) -> Unit<'static> {
        Unit {
            package: LockId(package),
            for_host: false,
            root: unit_text("src/lib.rs"),
            links: links.map(unit_text),
            ..host_unit(name, kind, deps, build_script)
        }
    }

    /// librocksdb-sys (script 0, its library 1) depends on lz4-sys (`links = "lz4"`, script 2,
    /// its library 3), as in tempo's graph.
    fn graph() -> UnitGraph<'static> {
        unit_graph(Resolver::V2, [
            unit(0, "librocksdb-sys", UnitKind::BuildScript, &[], None, None),
            unit(0, "librocksdb-sys", UnitKind::Lib, &[3], Some(0), Some("rocksdb")),
            unit(1, "lz4-sys", UnitKind::BuildScript, &[], None, None),
            unit(1, "lz4-sys", UnitKind::Lib, &[], Some(2), Some("lz4")),
        ])
    }

    /// Export-9's librocksdb-sys stop ("DEP_lz4_root: the `links = \"lz4\"` package's run was
    /// not given"): a NATIVE reader of a `links` dependency is given that dependency's run as its
    /// outputs RECORD through `script_unit::served_links`, the one function blaze-cli's `Script`
    /// task and tempo_scripts' export both call (`outputs_given`). The reader gets
    /// `DEP_LZ4_INCLUDE` and `DEP_LZ4_ROOT` from the record's metadata, and the laid folders hold
    /// lz4's `OUT_DIR` header and its package's `inc/b.h`, read back from disk.
    /// CONTROL (the cause removed: no run given, as the exporter's native path passed none): the
    /// reader is refused naming lz4-sys and `links = "lz4"`, never run without its pairs.
    /// Prints `dep_mount native: librocksdb-sys given lz4's record, lz4.h and b.h laid`.
    #[test]
    fn a_native_reader_is_given_its_links_dependency_s_record_and_reads_its_files() {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = graph();
        let printed = format!("cargo:include={LZ4_OUT}/include\ncargo:root=/package/inc\n");
        let mut outputs = Outputs::read(printed.as_bytes(), LZ4_OUT, OutputLimits::DEFAULT, alloc.clone()).unwrap_or_else(|e| panic!("{e:?}"));
        outputs.add_file("include/lz4.h", HEADER, FileLimits::DEFAULT, alloc.clone()).unwrap_or_else(|e| panic!("{e:?}"));
        let mut record = super::GuardedVec::new_in(alloc);
        outputs.encode_into(&mut record);
        let opened = OutputsRef::open(&record).unwrap_or_else(|e| panic!("{e:?}"));
        let tree = Tree::Mem { files: Arc::new(vec![("inc/b.h".to_owned(), b"int b;\n".to_vec())]), submodules: Arc::from([]), git: None };
        let given = [GivenRun { script: UnitId(2), links: "lz4", outputs: opened, tree, root: ScriptRoot::package(), direct: true }];

        let served = served_links(&graph, UnitId(0), &given).unwrap_or_else(|e| panic!("{e}"));
        let pairs: Vec<(&str, &str, &str)> = served.deps.iter().map(|dep| (dep.links, dep.key, dep.value)).collect();
        let include = format!("{LZ4_OUT}/include");
        assert_eq!(pairs, [("lz4", "include", include.as_str()), ("lz4", "root", "/package/inc")], "DEP_LZ4_* from the record");
        let producers: Vec<(&str, &super::DepProducer)> = served.producers.iter().map(|(links, producer)| (*links, producer)).collect();
        assert_eq!(producers.iter().map(|(links, _)| *links).collect::<Vec<_>>(), ["lz4"]);

        let root = std::env::temp_dir().join(format!("blaze-xp-lay-{}", std::process::id()));
        _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).required("the work folder");
        let work = root.canonicalize().required("its real path");
        let (_work_io, work_dir) = crate::record::native_world(&work).required("work native world");
        let work = work.to_str().required("a UTF-8 temp path").to_owned();
        for invalid in ["", "../deps", "/deps", "deps/../key", "a\nb", "C:dir"] {
            assert!(matches!(lay(&work_dir, &work, invalid, &producers, &served.deps, alloc.clone()), Err(super::LayError::Files { .. })));
        }
        #[cfg(unix)]
        {
            let mut producer = served.producers.first().required("lz4").1.clone();
            let digest = blaze_sha256::digest(HEADER);
            let area = std::path::Path::new(&work).join("area");
            std::fs::create_dir(&area).required("file area");
            let source = area.join(blaze_hex::Hex(&digest).to_string());
            producer.stored = Arc::new(vec!["lib/nested/file".to_owned()]);
            producer.stored_files = Arc::new(vec![("lib/nested/file".to_owned(), digest)]);
            let mount = |rel: &str| super::lay_with_area(&work_dir, &work, rel, Some(&area), &[("lz4", &producer)], &served.deps, alloc);
            std::fs::write(&source, HEADER).required("stored bytes");
            mount("deps/good").required("verified stored file");
            let laid_file = |key: &str| format!("{work}/deps/{key}/lz4/out/lib/nested/file");
            std::fs::write(&source, b"changed").required("change store");
            assert_eq!(std::fs::read(laid_file("good")).required("private copy").as_slice(), HEADER);
            assert!(mount("deps/bad").is_err());
            assert!(!std::path::Path::new(&laid_file("bad")).exists());
            std::fs::remove_file(&source).required("remove stored file");
            std::fs::write(area.join("other"), HEADER).required("same bytes");
            std::os::unix::fs::symlink("other", &source).required("link");
            assert!(mount("deps/link").is_err());
        }
        let laid = lay(&work_dir, &work, "deps/k", &producers, &served.deps, alloc.clone());
        let read = |path: String| std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let (header, b) = match &laid {
            Ok(laid) => (read(format!("{}/lz4.h", laid.values[0].as_str())), read(format!("{}/b.h", laid.values[1].as_str()))),
            Err(_) => (Vec::new(), Vec::new()),
        };
        _ = std::fs::remove_dir_all(&root);
        let laid = laid.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(laid.values[0].as_str(), format!("{work}/deps/k/lz4/out/include"));
        assert_eq!(header, HEADER, "lz4's OUT_DIR header, laid from its record");
        assert_eq!(b, b"int b;\n", "lz4's package file, laid from its served tree");

        match served_links(&graph, UnitId(0), &[]) {
            Err(UnitScriptError::Dependency { dependency, links, .. }) => assert_eq!((dependency.as_str(), links.as_str()), ("lz4-sys 1.0.0", "lz4")),
            Err(other) => panic!("refused otherwise: {other}"),
            Ok(_) => panic!("a reader was served without its `links` dependency's run"),
        }
        println!("dep_mount native: librocksdb-sys given lz4's record, lz4.h and b.h laid");
    }
}

/// `root` holding nothing: what an earlier run of the same key left there is removed.
fn empty(work_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>, rel: &str, root: &str, alloc: Alloc<'_>) -> Result<(), LayError> {
    let failed = |why: String| LayError::Files { folder: root.to_owned(), why };
    let rel_path = bstd::path::Path::new(rel).map_err(|e| failed(e.to_string()))?;
    let sub_dir = work_dir.subdir(&rel_path);
    for left in listed_under(&sub_dir, root, alloc).map_err(|e| failed(e.to_string()))? {
        remove(&sub_dir, root, &left.name).map_err(|e| failed(e.to_string()))?;
    }
    Ok(())
}
