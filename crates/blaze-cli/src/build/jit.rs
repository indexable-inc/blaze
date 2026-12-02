//! Default JIT-on-call `blaze build` (`--jit`): resolves minimal `RunIds`, cached `NativeImage`,
//! and persisted `BPG1` PGO key, commits `JIT_BUILD_SHAPE` boot roots exactly once through the
//! linear [`JitRootBudget`] token, pins the cert's `.answer`/`.reach*` roots, renews `RUN_SHAPE`
//! in O(1), and emits a directly-executable self-describing `blaze-launcher` binary.

use blaze_own::{AVec, Erased, String, Vec};
use bstd::Cx;
use bstd::fs::Fs;
use bstd::out::Out;
use bstd::path::Path;

use crate::body_types::TreesSeen;
use crate::engine_check::Standing;
use crate::engine_records::EngineRecords;
use crate::engine_start::{StartError, start_facts};
use crate::phases::Phases;
use crate::{CliError, run_names, run_package};

use super::error::{ExportCliError, Ignore, box_err, owned_fmt, owned_str};
use super::link::{ensure_output_parent_dir, write_executable};
use super::walk_cache::JIT_BUILD_SHAPE;
use super::{build_program_shape, report_build_activity};

/// Linear single-commit root budget for default JIT-on-call `blaze build` (Rules 73, 74, 96).
///
/// Intentionally neither `Copy` nor `Clone`: consuming `self` in [`JitRootBudget::commit_boot_only`]
/// makes double-writing `jit_today` impossible at compile time and returns [`JitRootsCommitted`]
/// as proof before launcher emission.
pub(super) struct JitRootBudget<'a> {
    today: crate::start_list::Today,
    extra_keys: AVec<'a, blaze_cas::Key>,
}

/// Proof token returned once [`JitRootBudget::commit_boot_only`] has rooted JIT boot tables.
pub(super) struct JitRootsCommitted(());

impl<'a> JitRootBudget<'a> {
    pub(super) fn new(today: crate::start_list::Today, extra_keys: AVec<'a, blaze_cas::Key>) -> Self {
        Self { today, extra_keys }
    }

    pub(super) fn commit_boot_only<D: blaze_core::Driver>(
        self,
        lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        heap: &'static blaze_own::Heap,
    ) -> Result<JitRootsCommitted, CliError> {
        crate::store::roots::keep_program(lent, &self.today, None, self.extra_keys.as_slice())
            .map_err(|why| box_err(ExportCliError::KeepRoots { class: "jit program", why }, heap))?;
        Ok(JitRootsCommitted(()))
    }
}

/// Summary metrics collected during one default JIT-on-call `blaze build`.
pub(super) struct JitBuildSummary<'f> {
    output: &'f str,
    bytes: u64,
    unchanged: bool,
    has_pgo: bool,
    body_ids_ns: u64,
    emit_ns: u64,
}

/// Default `blaze build` (JIT-on-call + persisted PGO): checks the workspace, resolves minimal
/// `RunIds` + cached `NativeImage` + PGO key, preserves existing start-list/code roots, and emits
/// a tiny directly-executable self-describing `blaze-launcher` binary pinned to `standing.root`
/// (zero whole-program reachability walk, zero whole-program LTO, zero 500 MB static link).
#[expect(clippy::too_many_arguments, reason = "JIT build entry: each argument one capability or selected option")]
pub(super) fn build_jit_program<'f>(
    cx: &Cx,
    mut standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    fs: &Fs,
    host: &bstd::host::Host,
    output_flag: Option<&str>,
    phases: &mut Phases,
    watch: &dyn blaze_screen::Watch,
) -> Result<JitBuildSummary<'f>, CliError> {
    let (frame, heap) = (standing.frame, standing.heap);
    let erased = Erased::new(frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let output_path: &'f str = match output_flag {
        Some(path) => frame.alloc_str(path),
        None => picked.bin,
    };

    let front_began = phases.now();
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Crates));
    let mut read = EngineRecords::new(heap.alloc());
    let seen = TreesSeen::default();
    let root = standing.checkout;
    let mut facts = start_facts(&standing, fs, phases, crate::lints::Lints::NONE);
    let answered = run_names::FromEngine { graph: standing.graph, names: standing.names };
    let at = run_names::program_row(cx, root, &answered, &mut *standing.store, &mut facts, picked.root, heap, frame)
        .map_err(CliError::RunNames)?;
    let owner = run_names::Owner::At(at);
    let found = run_names::found_answered(cx, &answered, owner, &mut *standing.store, &mut facts.bodies, &mut read, heap, frame)
        .map_err(CliError::RunNames)?;
    let program_found = found.program().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let list = found.list().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let closure = program_found.closure_in(alloc);
    let native = crate::engine_start::native_image_for_cached(cx, &mut standing, list, &closure, true, watch, frame).map_err(|error| {
        let shown = bstd::mem::format_in!(frame, "{error}").as_str().into();
        bstd::error::ignored(error, Ignore::KeptAsWords);
        CliError::Start(StartError::Native { shown })
    })?;
    phases.mark_cx(cx, "build_jit_crates", frame);

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::BodyIds));
    let asked = crate::run_ids::Asked::default();
    let ids_snap = standing.store.snapshot()?;
    let cert = crate::engine_start::body_ids_cert(standing.root, standing.scope);
    let whole_cert = blaze_drive::Key(standing.root);
    let is_scoped = !matches!(standing.scope, crate::engine_check::CheckScope::Whole);
    let refused_ids = |error: crate::run_ids::RunIdsError<'_>| {
        let shown = bstd::mem::format_in!(frame, "{error}").as_str().into();
        bstd::error::ignored(error, Ignore::KeptAsWords);
        CliError::Start(StartError::BodyIds { shown })
    };
    // Phase 1A: probe an already-materialized `BZRM` manifest in ~0.4ms (whole-workspace first
    // when scoped, then exact scope); on miss, do NOT eagerly walk or materialize `RunIds` at
    // `blaze build --jit` time — `pin_jit_cert_roots` keeps the answer pages alive so the first
    // invocation builds `RunIds` lazily only if needed.
    let began_ids = phases.now();
    let mut matched_ids: Option<(crate::run_ids::RunIds<'_>, blaze_drive::Key)> = None;
    if is_scoped {
        let whole_existing = match ids_snap.as_deref() {
            Some(snap) => crate::run_ids::RunIds::from_record_with_snapshot(
                cx,
                &mut *standing.store,
                snap,
                whole_cert,
                standing.toolchain,
                &standing.tools,
                bump,
            )
            .map_err(refused_ids)?,
            None => crate::run_ids::RunIds::from_record(
                cx,
                &mut *standing.store,
                whole_cert,
                standing.toolchain,
                &standing.tools,
                bump,
            )
            .map_err(refused_ids)?,
        };
        if let Some(ids) = whole_existing {
            matched_ids = Some((ids, whole_cert));
        }
    }
    if matched_ids.is_none() {
        let existing = match ids_snap.as_deref() {
            Some(snap) => crate::run_ids::RunIds::from_record_with_snapshot(
                cx,
                &mut *standing.store,
                snap,
                cert,
                standing.toolchain,
                &standing.tools,
                bump,
            )
            .map_err(refused_ids)?,
            None => crate::run_ids::RunIds::from_record(
                cx,
                &mut *standing.store,
                cert,
                standing.toolchain,
                &standing.tools,
                bump,
            )
            .map_err(refused_ids)?,
        };
        if let Some(ids) = existing {
            matched_ids = Some((ids, cert));
        }
    }
    let ids_ns = phases.since(began_ids);
    let (ids_line, matched_ids_table) = match matched_ids {
        Some((ids, matched_cert)) => (
            ids.line(&asked, ids_ns),
            Some(blaze_cas::Key(crate::run_ids::table_key(matched_cert, standing.toolchain, &standing.tools).0)),
        ),
        None => (crate::run_ids::IdsLine { rows: 0, read: 0, folded: 0, bytes: 0, ns: ids_ns }, None),
    };
    phases.mark_cx(cx, "build_jit_body_ids", frame);

    let run_shape = blaze_ids::ContentId::of(crate::engine_start::RUN_SHAPE, picked.root.as_bytes());
    let run_list_name = crate::start_list::ListName::of(&run_shape);
    let native_cas = blaze_cas::Key(native.key.0);
    let workspace_id = crate::engine_start::workspace_anchor_id(list, alloc);
    let build_shape = build_program_shape(picked, workspace_id, list.key(at));
    let jit_boot_shape = blaze_ids::ContentId::of(JIT_BUILD_SHAPE, &build_shape.0);
    let jit_today = crate::start_list::Today {
        certificate: crate::start_list::Certificate::of_answer(&standing),
        name: crate::start_list::ListName::of(&jit_boot_shape),
        // Root `native_cas` (plus `ids_table` only when already present; `keep_program` dedups).
        tables: [matched_ids_table.unwrap_or(native_cas), native_cas],
    };
    let pgo_key = crate::pgo_store::pgo_ptr_key(build_shape);

    let lent = standing.lent;
    let mut extra_keys: AVec<'_, blaze_cas::Key> = Vec::new_in(alloc);
    let has_pgo = match crate::pgo_store::load_pgo(lent, &pgo_key) {
        Ok(Some((pgo_rec_key, _))) => {
            extra_keys.push(pgo_key);
            extra_keys.push(pgo_rec_key);
            true
        }
        Ok(None) => false,
        Err(why) => return Err(box_err(ExportCliError::Pgo(why), heap)),
    };
    // Root JIT boot tables (`ids_table`, `native.key`, `pgo`) under `JIT_BUILD_SHAPE` once via the
    // linear `JitRootBudget` token, pin this cert's `.answer`/`.reach*` roots so GC can never sweep
    // its `UnitGraph` page, and renew `RUN_SHAPE` + `toolchain` in O(1) without overwriting or
    // unrooting `blaze run` / `jit-exec`'s JIT code/start-list root or `--aot-experimental`'s code root.
    let _roots_committed: JitRootsCommitted =
        JitRootBudget::new(jit_today, extra_keys).commit_boot_only(lent, heap)?;
    crate::engine_check::pin_jit_cert_roots(lent, standing.answer_root, standing.root, frame)?;
    crate::store::roots::renew_program(lent, &run_list_name);
    crate::store::roots::keep_toolchain(lent, standing.toolchain, &[], &[])
        .map_err(|why| box_err(ExportCliError::KeepRoots { class: "toolchain", why }, heap))?;
    let front_ns = phases.since(front_began);
    phases.mark_cx(cx, "build_jit_roots", frame);

    let emit_began = phases.now();
    report_build_activity(watch, "building", picked.bin, None, 1, "jit launcher", 0);
    let scope_kind = match standing.scope {
        crate::engine_check::CheckScope::Whole => crate::launcher_stub::JitScopeKind::Whole,
        crate::engine_check::CheckScope::Bin { .. } => crate::launcher_stub::JitScopeKind::Bin,
        crate::engine_check::CheckScope::Test { .. } => {
            return Err(box_err(
                ExportCliError::JitLauncher { shown: owned_str("unexpected test scope in `blaze build`", heap.alloc()) },
                heap,
            ));
        }
    };
    let blaze_exe = host.exe().map_err(|why| {
        box_err(
            ExportCliError::JitLauncher { shown: owned_fmt(format_args!("current blaze executable path unavailable: {why}"), frame, heap.alloc()) },
            heap,
        )
    })?;
    let launcher_path =
        crate::own_process::launcher_beside(&blaze_exe, frame).map_err(|why| box_err(ExportCliError::LauncherBeside(why), heap))?;
    let checkout_abs = standing.place.served.root_text().ok_or_else(|| {
        box_err(
            ExportCliError::JitLauncher { shown: owned_str("checkout absolute path is unavailable for JIT executable", heap.alloc()) },
            heap,
        )
    })?;
    let store_home = standing.place.home.ok_or_else(|| {
        box_err(
            ExportCliError::JitLauncher { shown: owned_str("HOME is unset; JIT executable requires a store home path", heap.alloc()) },
            heap,
        )
    })?;

    const JIT_LAUNCHER_BINARY_DOMAIN: &str = "blaze-cli jit launcher binary 1";

    let (bytes_written, unchanged) = if !cx.is_simulated() {
        let (mtime_ns, size) = crate::launcher_stub::stat_file(launcher_path.as_str()).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher {
                    shown: owned_fmt(format_args!("stat `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                },
                heap,
            )
        })?;
        // Ensure `<store_home>/.blaze/run` exists and compute the deterministic geometry sidecar path.
        let run_dir_rel = Path::new(blaze_paths::home::RUN).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
        let _ = fs.home(cx, store_home, &run_dir_rel);
        let path_hash = blaze_blake3::hash(launcher_path.as_str().as_bytes());
        let sidecar_path = bstd::mem::format_in!(
            frame,
            "{}/{}/launcher-geom-{}.bin",
            store_home.trim_end_matches('/'),
            blaze_paths::home::RUN,
            blaze_hex::Hex(&path_hash[..8]),
        );
        let pid = u32::try_from(blaze_sys::posix::thread::getpid()).unwrap_or(0);
        // Load cached 128-byte geometry keyed by `(mtime_ns, size)` so repeat builds NEVER
        // re-read, re-hash, or re-scan the ~25 MB template `blaze-launcher` binary.
        let mut cached_launcher_bytes: Option<AVec<'_, u8>> = None;
        let geom = if let Some(hit) = crate::launcher_stub::read_geometry_sidecar(sidecar_path.as_str())
            .filter(|g| g.matches(mtime_ns, size))
        {
            hit
        } else {
            let bytes = crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
                box_err(
                    ExportCliError::JitLauncher {
                        shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                    },
                    heap,
                )
            })?;
            let launcher_digest = blaze_ids::ContentId::of(JIT_LAUNCHER_BINARY_DOMAIN, bytes.as_slice()).0;
            let slot_offset = crate::launcher_stub::find_stub_slot(bytes.as_slice()).map_err(|why| {
                box_err(
                    ExportCliError::JitLauncher {
                        shown: owned_fmt(format_args!("locating EMBEDDED_STUB_SLOT in `{}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                    },
                    heap,
                )
            })?;
            let (codesig_off, page_hashes_off, page_size) = {
                #[cfg(target_os = "macos")]
                {
                    match crate::launcher_stub::inspect_macho_fast_resign(
                        bytes.as_slice(),
                        slot_offset,
                        crate::launcher_stub::STUB_SLOT_SIZE,
                    ) {
                        Ok(Some(info)) => (info.codesig_off, info.page_hashes_off, info.page_size),
                        Ok(None) | Err(_) => (0, 0, 0),
                    }
                }
                #[cfg(not(target_os = "macos"))]
                {
                    (0u64, 0u64, 0u32)
                }
            };
            let fresh = crate::launcher_stub::LauncherGeometry {
                mtime_ns,
                size,
                slot_off: slot_offset as u64,
                codesig_off,
                page_hashes_off,
                page_size,
                launcher_digest,
            };
            let _ = crate::launcher_stub::write_geometry_sidecar(sidecar_path.as_str(), &fresh, pid, alloc);
            cached_launcher_bytes = Some(bytes);
            fresh
        };

        let manifest = crate::launcher_stub::JitBuildManifest {
            blaze: String::from_str_in(&blaze_exe, alloc),
            checkout: String::from_str_in(checkout_abs, alloc),
            store_home: String::from_str_in(store_home, alloc),
            cargo_home: standing.place.cargo_home.map(|c| String::from_str_in(c, alloc)),
            sdk_root: standing.place.sdk.ok().map(|sdk| String::from_str_in(sdk.folder(), alloc)),
            cert: standing.root.0,
            package: String::from_str_in(picked.package, alloc),
            bin: String::from_str_in(picked.bin, alloc),
            manifest: String::from_str_in(picked.manifest, alloc),
            root: String::from_str_in(picked.root, alloc),
            edition: String::from_str_in(picked.edition, alloc),
            scope_kind,
            toolchain: standing.toolchain.0,
            pgo_key: pgo_key.0.0,
            launcher_digest: geom.launcher_digest,
        };
        let mut manifest_text = String::new_in(alloc);
        manifest.encode(&mut manifest_text);

        // Fast unchanged check: stat + single 16 KiB `pread` at `geom.slot_off` (zero 25 MB read).
        let mut existing_slot = [0u8; crate::launcher_stub::STUB_SLOT_SIZE];
        let is_unchanged = crate::launcher_stub::read_slot_at(output_path, geom.slot_off, geom.size, &mut existing_slot)
            .ok()
            .is_some_and(|present| {
                present && crate::launcher_stub::decode_patched_slot(&existing_slot) == Some(manifest_text.as_bytes())
            });
        if is_unchanged {
            (geom.size, true)
        } else {
            ensure_output_parent_dir(cx, fs, output_path, heap)?;
            match crate::launcher_stub::clone_and_patch_launcher(
                launcher_path.as_str(),
                output_path,
                &geom,
                manifest_text.as_bytes(),
                pid,
                alloc,
            ) {
                Ok(crate::launcher_stub::ClonePatchOutcome::ClonedFast | crate::launcher_stub::ClonePatchOutcome::CopiedFast) => {
                    (geom.size, false)
                }
                Ok(crate::launcher_stub::ClonePatchOutcome::NeedsFullResign) => {
                    // Non-1-blob Mach-O signature: full read + patch + full ad-hoc resign.
                    let mut launcher_bytes = match cached_launcher_bytes {
                        Some(bytes) => bytes,
                        None => crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
                            box_err(
                                ExportCliError::JitLauncher {
                                    shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                                },
                                heap,
                            )
                        })?,
                    };
                    let slot_offset = geom.slot_off as usize;
                    crate::launcher_stub::patch_stub_slot(launcher_bytes.as_mut_slice(), slot_offset, manifest_text.as_bytes()).map_err(|why| {
                        box_err(
                            ExportCliError::JitLauncher { shown: owned_fmt(format_args!("patching EMBEDDED_STUB_SLOT: {why}"), frame, heap.alloc()) },
                            heap,
                        )
                    })?;
                    #[cfg(target_os = "macos")]
                    crate::launcher_stub::resign_macho_after_patch(&mut launcher_bytes, slot_offset, crate::launcher_stub::STUB_SLOT_SIZE).map_err(|why| {
                        box_err(
                            ExportCliError::JitLauncher { shown: owned_fmt(format_args!("Mach-O ad-hoc re-sign failed: {why}"), frame, heap.alloc()) },
                            heap,
                        )
                    })?;
                    write_executable(cx, fs, output_path, launcher_bytes.as_slice(), heap)?;
                    (launcher_bytes.len() as u64, false)
                }
                Err(why) => {
                    return Err(box_err(
                        ExportCliError::JitLauncher {
                            shown: owned_fmt(format_args!("cloning/patching `{}` -> `{output_path}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                        },
                        heap,
                    ));
                }
            }
        }
    } else {
        let mut launcher_bytes = crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher {
                    shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                },
                heap,
            )
        })?;
        let launcher_digest = blaze_ids::ContentId::of(JIT_LAUNCHER_BINARY_DOMAIN, launcher_bytes.as_slice()).0;
        let manifest = crate::launcher_stub::JitBuildManifest {
            blaze: String::from_str_in(&blaze_exe, alloc),
            checkout: String::from_str_in(checkout_abs, alloc),
            store_home: String::from_str_in(store_home, alloc),
            cargo_home: standing.place.cargo_home.map(|c| String::from_str_in(c, alloc)),
            sdk_root: standing.place.sdk.ok().map(|sdk| String::from_str_in(sdk.folder(), alloc)),
            cert: standing.root.0,
            package: String::from_str_in(picked.package, alloc),
            bin: String::from_str_in(picked.bin, alloc),
            manifest: String::from_str_in(picked.manifest, alloc),
            root: String::from_str_in(picked.root, alloc),
            edition: String::from_str_in(picked.edition, alloc),
            scope_kind,
            toolchain: standing.toolchain.0,
            pgo_key: pgo_key.0.0,
            launcher_digest,
        };
        let mut manifest_text = String::new_in(alloc);
        manifest.encode(&mut manifest_text);
        let slot_offset = crate::launcher_stub::find_stub_slot(launcher_bytes.as_slice()).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher {
                    shown: owned_fmt(format_args!("locating EMBEDDED_STUB_SLOT in `{}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                },
                heap,
            )
        })?;
        crate::launcher_stub::patch_stub_slot(launcher_bytes.as_mut_slice(), slot_offset, manifest_text.as_bytes()).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher { shown: owned_fmt(format_args!("patching EMBEDDED_STUB_SLOT: {why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        #[cfg(target_os = "macos")]
        crate::launcher_stub::resign_macho_after_patch(&mut launcher_bytes, slot_offset, crate::launcher_stub::STUB_SLOT_SIZE).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher { shown: owned_fmt(format_args!("Mach-O ad-hoc re-sign failed: {why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        write_executable(cx, fs, output_path, launcher_bytes.as_slice(), heap)?;
        (launcher_bytes.len() as u64, false)
    };
    let emit_ns = phases.since(emit_began);
    phases.mark_cx(cx, "build_jit_launcher", frame);
    phases.export = Some(crate::phases::ExportProfile {
        is_jit: true,
        front_ns,
        launcher_ns: emit_ns,
        ..crate::phases::ExportProfile::default()
    });
    let ids_line = crate::run_ids::IdsLine { read: asked.bodies(), folded: asked.reads(), ..ids_line };
    phases.run_names = Some(run_names::NamesRead::of(read.counts(), &seen).with_ids(ids_line));
    if let Some(why) = seen.refused() {
        return Err(CliError::RunNames(run_names::RunNamesError::Trees { why }));
    }

    Ok(JitBuildSummary {
        output: output_path,
        bytes: bytes_written,
        unchanged,
        has_pgo,
        body_ids_ns: ids_ns,
        emit_ns,
    })
}

/// Prints the concise one-line summary for a default JIT-on-call `blaze build`.
pub(super) fn print_jit_summary(
    cx: &Cx,
    summary: &JitBuildSummary<'_>,
    wall_ns: u64,
    stats: bool,
    out: &Out,
    err: &Out,
) -> Result<(), CliError> {
    let wall_ms = wall_ns / 1_000_000;
    if summary.unchanged {
        out.line(cx, format_args!("built {} (jit-on-call, unchanged, {} bytes, {} ms)", summary.output, summary.bytes, wall_ms))?;
    } else {
        out.line(cx, format_args!("built {} (jit-on-call, {} bytes, {} ms)", summary.output, summary.bytes, wall_ms))?;
    }
    if stats {
        err.line(
            cx,
            format_args!(
                "build stats: mode=jit-on-call unchanged={} pgo={} bytes={} body_ids={}ms emit={}ms wall={}ms",
                summary.unchanged,
                summary.has_pgo,
                summary.bytes,
                summary.body_ids_ns / 1_000_000,
                summary.emit_ns / 1_000_000,
                wall_ms,
            ),
        )?;
    }
    Ok(())
}
