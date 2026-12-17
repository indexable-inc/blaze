//! Unified, wave-shared host-native sysroot resolution & persistence (Rules 18, 21, 30, 51, 70, 74).
//!
//! Replaces the global `SYSROOT_INIT_LOCK` mutex herd and the divergent hand-rolled toolchain
//! enumeration in `native_module_compile.rs`:
//!
//! 1. **Single source of truth (Rule 30):** Host sysroot crates are opened through
//!    [`blaze_world::toolchain::Toolchain::open`], producing the exact same `CrateItemKey`,
//!    `edition`, `implicit`, `cfg` (including `STD_SCRIPT_CFG` `backtrace_in_libstd`), and `deps`
//!    as `Stage::Names`.
//! 2. **Bounded wave-scoped singleflight (Rule 18):** Concurrent `MacroModule` compiles in the
//!    same wave synchronize on [`HostSysrootSingleflight`] (`BlazeLock` + per-waiter
//!    `blaze_core::wait::Parker` with explicit deadline and RAII leader-cleanup guard). Only ONE
//!    leader resolves/maps the host sysroot DAG (using full `cx.workers()` parallelism), then
//!    every concurrent module borrows `OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>` in O(1)
//!    with zero re-mmaps and zero re-decodes.
//! 3. **Zero double-resolve with `Stage::Names` (Rule 51, Rule 70):** A command-scoped
//!    [`HostSysrootLease`] held by both `Names<'f>` and `NativeWaveCache` shares verified
//!    `blaze_core::Mapping` records (`exports`, `read`, `names`, `items`, `links`, `expansions`)
//!    in both directions during a command, and drops to zero memory when the command ends.

use core::cell::{Cell, RefCell, UnsafeCell};
use core::sync::atomic::{AtomicUsize, Ordering};
use core::time::Duration;
use std::alloc::Global;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::{Arc, OnceLock, Weak};

use blaze_core::Mapping;
use blaze_core::lock::{Lock as BlazeLock, Signal as BlazeSignal};
use blaze_core::wait::{Clock as WaitClockTrait, Deadline, Parker, Waited};
use blaze_fetch::{FileBytes, PackView};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
use blaze_ids::producer::Producers;
use blaze_ladder::crates::{DirShelf, ShelfFile};
use blaze_ladder::front2::source::LoadedExpansion;
use blaze_mem::{Frame, Tag};
use blaze_own::{Alloc, Arc as OwnArc, Bump, Erased, Heap, SharedAlloc, Vec as OwnVec};
use blaze_scope::crate_env::{BinNames, CrateEnv, EnvFacts, SeenRoot};
use blaze_scope::crate_scope::{EXPORTS_DOMAIN, Kept, resolve_crate_verified_with};
use blaze_scope::expansion_records::{
    DIRECTORY_FORM, DIRECTORY_ROW, Directory, ExpansionRecord, compress_chunk, key_of, record_key,
};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::items_record::{self, VerifiedItems};
use blaze_scope::names_record;
use blaze_scope::resolve::{
    CrateInput, ParMapWork, ResolveOpts, SharedOutline, SharedPrepares, SourceTexts,
};
use blaze_scope::scope_record::Verified as VerifiedExports;
use blaze_scope::task::{Par, Scratch};
use blaze_surface::ScopeError;
use blaze_toolchain::{ToolchainId, ToolchainView};
use blaze_world::{Needs, Toolchain, ToolchainCrate};
use bstd::cx::Cx;

/// Version 3 requires an immutable, sealed snapshot including the optional Names sidecar.
const NATIVE_SYSROOT_DIR_DOMAIN: &str = "blaze-cli native sysroot dir 3";

/// Bounded wait cap for followers awaiting the host sysroot singleflight leader (Rule 18).
const SYSROOT_SINGLEFLIGHT_WAIT: Duration = Duration::from_secs(180);

/// Bounded wait cap for DAG workers waiting on upstream host sysroot crates (Rule 18).
const SYSROOT_DAG_WAIT: Duration = Duration::from_secs(120);

/// Soft virtual-address reservation for one host sysroot crate solve frame (commits zero pages
/// until touched, unmaps on drop).
const SYSROOT_CRATE_FRAME_RESERVE: usize = 4 << 30;

/// Virtual-address reservation for the sysroot solve's shared `Prepares` bump arena.
const SYSROOT_PREPARES_RESERVE: usize = 512 << 20;

/// Soft reservation for each worker's reusable thread-local macro-expansion scratch frame.
const SYSROOT_CALL_SCRATCH_RESERVE: usize = 1 << 30;

/// Resident budget kept warm in a worker's thread-local macro-expansion scratch frame between calls.
const SYSROOT_CALL_SCRATCH_KEEP: usize = 4 << 20;

/// Threshold above which a parallel zstd-compression scratch frame trims before dropping.
const EXPANSION_SCRATCH_TRIM_AT: usize = 16 << 20;
const EXPANSION_SCRATCH_KEEP: usize = 4 << 20;

/// Binary magic for the fast zero-decompress expansion lookup table (`expansions.bin`).
const EXPANSIONS_V2_MAGIC: [u8; 8] = *b"BZNEXP02";
const EXPANSIONS_V2_HEADER: usize = 12;
const EXPANSIONS_V2_ROW: usize = 48;

/// Binary magic for pre-compressed `Stage::Names` expansion records (`stage_names_exp.bin`),
/// eliminating zstd re-compression on cold checks when reusing disk-cached sysroot crates.
const STAGE_NAMES_EXP_MAGIC: [u8; 8] = *b"BZNEXP4N";
const STAGE_NAMES_EXP_HEADER: usize = 84;
const STAGE_NAMES_EXP_FILE: &str = "stage_names_exp.bin";

/// Binary magic for `meta.bin` (`unresolved: u32`, `handed_count: u32`, then `(key, digest)` rows).
const SYSROOT_META_MAGIC: [u8; 8] = *b"BZNSMET1";
const SYSROOT_META_HEADER: usize = 16;
const SYSROOT_META_ROW: usize = 64;

static STAGE_SEQ: AtomicUsize = AtomicUsize::new(0);

fn next_sysroot_stage_seq() -> usize {
    STAGE_SEQ.fetch_add(1, Ordering::Relaxed)
}

/// Encodes a 32-byte digest into a stack-allocated 64-byte lowercase ASCII hex array.
pub(crate) fn hex_bytes_buf(bytes: &[u8; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    for (i, byte) in bytes.iter().enumerate() {
        let hi = byte >> 4;
        let lo = byte & 15;
        if let Some(slot) = out.get_mut(2 * i) {
            *slot = if hi < 10 { b'0' + hi } else { b'a' + (hi - 10) };
        }
        if let Some(slot) = out.get_mut(2 * i + 1) {
            *slot = if lo < 10 { b'0' + lo } else { b'a' + (lo - 10) };
        }
    }
    out
}

/// Content-addressed key covering `(host_triple, tc_id, Names, Expander, Whole)` for the
/// persisted `<store>/native-sysroot-v1/<dir>/` directory (Rule 21).
pub(crate) fn sysroot_dir_key(
    host_triple: &str,
    tc_id: ToolchainId,
    producers: &Producers,
) -> ContentId {
    let mut h = blaze_ids::Hasher::new(NATIVE_SYSROOT_DIR_DOMAIN);
    h.part(host_triple.as_bytes());
    h.part(&tc_id.0);
    h.id(producers.get::<blaze_ids::producer::Names>().id());
    h.id(producers.get::<blaze_ids::producer::Expander>().id());
    h.id(producers.get::<blaze_ids::producer::Whole>().id());
    h.finish()
}

/// Deterministic directory basename `<tc_id_16>-<dir_key_16>` under `<store>/native-sysroot-v1/`.
pub(crate) fn native_sysroot_dir_name<'a>(
    host_triple: &str,
    tc_id: ToolchainId,
    producers: &Producers,
    alloc: Alloc<'a>,
) -> blaze_own::String<Alloc<'a>> {
    let digest = sysroot_dir_key(host_triple, tc_id, producers).0;
    let tc_hex = hex_bytes_buf(&tc_id.0);
    let prod_hex = hex_bytes_buf(&digest);
    let tc_prefix = core::str::from_utf8(tc_hex.get(..16).unwrap_or(&[])).unwrap_or("");
    let prod_prefix = core::str::from_utf8(prod_hex.get(..16).unwrap_or(&[])).unwrap_or("");
    let mut out = blaze_own::String::with_capacity_in(33, alloc);
    out.push_str(tc_prefix);
    out.push('-');
    out.push_str(prod_prefix);
    out
}

struct WaitClock<'a>(&'a bstd::clock::Clock);

impl WaitClockTrait for WaitClock<'_> {
    fn now(&self) -> Duration {
        self.0.now().since_start()
    }
}

fn bounded_deadline(cx: &Cx, clock: &WaitClock<'_>, limit: Duration) -> Deadline {
    let cap = Deadline::after(WaitClockTrait::now(clock), limit);
    match cx.deadline().finite() {
        Some(cx_dl) if cx_dl.get() < cap.get() => cx_dl,
        Some(_) | None => cap,
    }
}

// ============================================================================
// Expansions V2 (`BZNEXP02`) <-> Stage::Names (`Directory` + `Extras`) codecs
// ============================================================================

pub(crate) fn encode_expansions_v2<'a>(
    expansions: &blaze_own::cap::BTreeMap<LibKey, &str>,
    origins: &blaze_own::cap::BTreeMap<LibKey, &[u8]>,
) -> Option<crate::guarded::Scratch<'a, u8>> using alloc: Alloc<'a> {
    let count = u32::try_from(expansions.len()).ok()?;
    let table_len = expansions.len().checked_mul(EXPANSIONS_V2_ROW)?.checked_add(EXPANSIONS_V2_HEADER)?;
    let mut cursor = u32::try_from(table_len).ok()?;
    let mut end = table_len;
    for (call, text) in expansions.iter() {
        end = end.checked_add(text.len())?.checked_add(origins.get(call).map_or(0, |b| b.len()))?;
    }
    u32::try_from(end).ok()?;
    isize::try_from(end).ok()?;
    let mut out = crate::guarded::Scratch::with_capacity(end);
    out.extend_from_slice(&EXPANSIONS_V2_MAGIC);
    out.extend_from_slice(&count.to_le_bytes());
    for (call, text) in expansions.iter() {
        let orig = origins.get(call).copied().unwrap_or(&[]);
        let text_off = cursor;
        let text_len = u32::try_from(text.len()).ok()?;
        cursor = cursor.checked_add(text_len)?;
        let orig_off = cursor;
        let orig_len = u32::try_from(orig.len()).ok()?;
        cursor = cursor.checked_add(orig_len)?;
        out.extend_from_slice(&call.0.0);
        out.extend_from_slice(&text_off.to_le_bytes());
        out.extend_from_slice(&text_len.to_le_bytes());
        out.extend_from_slice(&orig_off.to_le_bytes());
        out.extend_from_slice(&orig_len.to_le_bytes());
    }
    for (call, text) in expansions.iter() {
        let orig = origins.get(call).copied().unwrap_or(&[]);
        out.extend_from_slice(text.as_bytes());
        out.extend_from_slice(orig);
    }
    Some(out)
}

pub(crate) fn validate_expansions_v2(bytes: &[u8]) -> Result<(), &'static str> {
    if bytes.len() < EXPANSIONS_V2_HEADER || bytes.get(..8) != Some(EXPANSIONS_V2_MAGIC.as_slice()) {
        return Err("invalid native sysroot expansions.bin header");
    }
    let count = usize::try_from(u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]))
        .map_err(|_| "native sysroot expansion count exceeds usize")?;
    let table_end = count
        .checked_mul(EXPANSIONS_V2_ROW)
        .and_then(|n| n.checked_add(EXPANSIONS_V2_HEADER))
        .ok_or("overflow in native sysroot expansions.bin index")?;
    if table_end > bytes.len() {
        return Err("truncated native sysroot expansions.bin index");
    }
    Ok(())
}

pub(crate) fn lookup_mapped_expansion_v2<'a>(
    bytes: &'a [u8],
    call: LibKey,
) -> Option<LoadedExpansion<'a>> {
    if bytes.len() < EXPANSIONS_V2_HEADER || bytes.get(..8) != Some(EXPANSIONS_V2_MAGIC.as_slice()) {
        return None;
    }
    let count = usize::try_from(u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]])).ok()?;
    let table_end = count.checked_mul(EXPANSIONS_V2_ROW)?.checked_add(EXPANSIONS_V2_HEADER)?;
    if table_end > bytes.len() {
        return None;
    }
    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let row_at = EXPANSIONS_V2_HEADER + mid * EXPANSIONS_V2_ROW;
        let row_key = bytes.get(row_at..row_at + 32)?;
        match row_key.cmp(&call.0.0) {
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
            core::cmp::Ordering::Equal => {
                let le32 = |off: usize| -> Option<usize> {
                    let s = bytes.get(row_at + off..row_at + off + 4)?;
                    usize::try_from(u32::from_le_bytes([s[0], s[1], s[2], s[3]])).ok()
                };
                let text_off = le32(32)?;
                let text_len = le32(36)?;
                let orig_off = le32(40)?;
                let orig_len = le32(44)?;
                let text_end = text_off.checked_add(text_len)?;
                let orig_end = orig_off.checked_add(orig_len)?;
                let text = core::str::from_utf8(bytes.get(text_off..text_end)?).ok()?;
                let orig_bytes = bytes.get(orig_off..orig_end)?;
                let origins = if orig_bytes.is_empty() {
                    Some((&[][..], &[][..]))
                } else {
                    Some(blaze_scope::expansion_origins::split(orig_bytes).ok()?)
                };
                return Some(LoadedExpansion { text, origins });
            }
        }
    }
    None
}

struct V2CallRow<'a> {
    call: LibKey,
    text: &'a str,
    call_part: &'a [u8],
    column: &'a [u8],
    dedup_key: ContentId,
}

fn parse_expansions_v2_rows<'a, 'b>(
    bytes: &'a [u8],
    alloc: Alloc<'b>,
) -> Option<crate::guarded::Scratch<'b, V2CallRow<'a>>> {
    with alloc = alloc {
        validate_expansions_v2(bytes).ok()?;
        let count = usize::try_from(u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]])).ok()?;
        let mut rows = crate::guarded::Scratch::with_capacity(count);
        for i in 0..count {
            let row_at = EXPANSIONS_V2_HEADER + i * EXPANSIONS_V2_ROW;
            let mut key_bytes = [0u8; 32];
            key_bytes.copy_from_slice(bytes.get(row_at..row_at + 32)?);
            let call = LibKey(ContentId(key_bytes));
            let le32 = |off: usize| -> Option<usize> {
                let s = bytes.get(row_at + off..row_at + off + 4)?;
                usize::try_from(u32::from_le_bytes([s[0], s[1], s[2], s[3]])).ok()
            };
            let text_off = le32(32)?;
            let text_len = le32(36)?;
            let orig_off = le32(40)?;
            let orig_len = le32(44)?;
            let text_end = text_off.checked_add(text_len)?;
            let orig_end = orig_off.checked_add(orig_len)?;
            let text = core::str::from_utf8(bytes.get(text_off..text_end)?).ok()?;
            let orig_bytes = bytes.get(orig_off..orig_end)?;
            let (call_part, column) = if orig_bytes.is_empty() {
                (&[][..], &[][..])
            } else {
                blaze_scope::expansion_origins::split(orig_bytes).ok()?
            };
            let dedup_key = key_of(text, column).ok()?;
            rows.push(V2CallRow { call, text, call_part, column, dedup_key });
        }
        rows.sort_unstable_by_key(|r| r.call);
        Some(rows)
    }
}

/// Encodes `BZNEXP02` expansion rows into the exact form-5 `Directory` + `Extras` +
/// `EXPANSIONS_OUT_DOMAIN` digest that `Stage::Names` (`names.rs::encode_expansions_section`) emits.
fn encode_expansions_v2_to_stage_names(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    v2_bytes: &[u8],
    expansions_out_domain: &'static str,
) -> Option<(OwnVec<u8, Global>, crate::work::Extras, ContentId)> {
    let frame = Frame::with_reserve(256 << 20, Tag::Nameres).ok()?;
    let erased = Erased::new(&frame);
    let alloc = erased.bump().alloc();
    let calls = parse_expansions_v2_rows(v2_bytes, alloc)?;
    let call_count = u32::try_from(calls.len()).ok()?;

    let mut by_key = with alloc = alloc { crate::guarded::Scratch::with_capacity(calls.len()) };
    with alloc = alloc { by_key.extend_from_iter(calls.iter().enumerate().map(|(i, c)| (c.dedup_key, i))); }
    by_key.sort_unstable();

    let mut unique = with alloc = alloc { crate::guarded::Scratch::new() };
    let mut call_to_unique = with alloc = alloc { crate::guarded::Scratch::new() };
    with alloc = alloc { call_to_unique.resize(calls.len(), 0); }
    let mut last: Option<(ContentId, usize, u32)> = None;
    for &(dedup_key, i) in by_key.iter() {
        let ci = calls.get(i)?;
        if let Some((_, first, uid)) = last.filter(|(held, _, _)| *held == dedup_key) {
            let a = calls.get(first)?;
            if a.text != ci.text || a.column != ci.column {
                return None;
            }
            if let Some(slot) = call_to_unique.get_mut(i) {
                *slot = uid;
            }
            continue;
        }
        let uid = u32::try_from(unique.len()).ok()?;
        with alloc = alloc { unique.push((ci.text, ci.column)); }
        if let Some(slot) = call_to_unique.get_mut(i) {
            *slot = uid;
        }
        last = Some((dedup_key, i, uid));
    }

    let n_rec = unique.len();
    let compress_one_chunk = |chunk: &[(&str, &[u8])]| -> Option<OwnVec<(ContentId, OwnVec<u8, Global>), Global>> {
        let max_raw: usize = chunk
            .iter()
            .map(|(text, col)| text.len().saturating_add(col.len()))
            .max()
            .unwrap_or(0);
        let reserve = (4usize << 20).max(max_raw.saturating_mul(8).saturating_add(2 << 20));
        let mut local = Frame::with_reserve(reserve, Tag::Nameres).ok()?;
        let res = {
            let local_erased = Erased::new(&local);
            let local_alloc = local_erased.bump().alloc();
            compress_chunk(chunk, local_alloc, Global).ok()
        };
        local.reset();
        if local.committed() > EXPANSION_SCRATCH_TRIM_AT {
            local.trim(EXPANSION_SCRATCH_KEEP);
        }
        res
    };

    let mut flat: OwnVec<(ContentId, OwnVec<u8, Global>), Global> = OwnVec::with_capacity_in(n_rec, Global);
    let par_workers = usize::try_from(workers.get().min(cx.workers())).unwrap_or(1);
    if par_workers > 1 && n_rec >= 128 {
        let chunk_size = n_rec.div_ceil(par_workers).max(32);
        let scope = cx.scope();
        scope.narrow_workers(workers, bstd::task::Class::Foreground);
        let jobs = with alloc = alloc {
            let chunks = unique.as_slice().chunks(chunk_size);
            let mut jobs = crate::guarded::Scratch::with_capacity(chunks.len());
            for chunk in chunks {
                jobs.push(scope.may_overlap(
                    "native sysroot: compress expansion chunk",
                    256 << 10,
                    move |_| Ok::<_, core::convert::Infallible>(compress_one_chunk(chunk)),
                ));
            }
            jobs
        };
        let mut ok = true;
        for job in jobs {
            match job.join(cx) {
                Ok(Some(part)) => flat.extend(part),
                Ok(None) | Err(_) => ok = false,
            }
        }
        if scope.join(cx).is_err() || !ok {
            return None;
        }
    } else {
        flat = compress_one_chunk(unique.as_slice())?;
    }

    let stored_keys = with alloc = alloc {
        let mut keys = crate::guarded::Scratch::with_capacity(n_rec);
        keys.extend_from_iter(flat.iter().map(|(key, _)| *key));
        keys
    };
    let rec_count = u32::try_from(n_rec).ok()?;
    let mut order = with alloc = alloc {
        let mut order = crate::guarded::Scratch::with_capacity(n_rec);
        order.extend_from_iter(0..n_rec);
        order
    };
    order.sort_unstable_by_key(|&u| stored_keys.get(u).copied().unwrap_or_default());
    let mut rank = with alloc = alloc {
        let mut rank = crate::guarded::Scratch::with_capacity(n_rec);
        rank.resize(n_rec, 0u32);
        rank
    };
    for (sorted_idx, &u) in order.iter().enumerate() {
        if let Some(slot) = rank.get_mut(u) {
            *slot = u32::try_from(sorted_idx).ok()?;
        }
    }

    let blob_len = calls.iter().try_fold(0usize, |sum, c| sum.checked_add(c.call_part.len()))?;
    let _ = u32::try_from(blob_len).ok()?;
    let keys_bytes = n_rec.checked_mul(32)?;
    let dir_cap = 16usize
        .checked_add(keys_bytes)?
        .checked_add(calls.len().checked_mul(DIRECTORY_ROW)?)?
        .checked_add(blob_len)?;
    let mut dir_bytes: OwnVec<u8, Global> = OwnVec::with_capacity_in(dir_cap, Global);
    dir_bytes.extend_from_slice(&call_count.to_le_bytes());
    dir_bytes.extend_from_slice(&DIRECTORY_FORM.to_le_bytes());
    dir_bytes.extend_from_slice(&rec_count.to_le_bytes());
    dir_bytes.resize(16, 0);
    for &u in order.iter() {
        if let Some(k) = stored_keys.get(u) {
            dir_bytes.extend_from_slice(&k.0);
        }
    }
    let mut at = 0u32;
    for (c, &u) in calls.iter().zip(call_to_unique.iter()) {
        dir_bytes.extend_from_slice(&c.call.0.0);
        let r = *rank.get(usize::try_from(u).ok()?)?;
        dir_bytes.extend_from_slice(&r.to_le_bytes());
        let text_len = u32::try_from(c.text.len()).ok()?;
        let col_len = u32::try_from(c.column.len()).ok()?;
        let part_len = u32::try_from(c.call_part.len()).ok()?;
        for word in [text_len, col_len, at, part_len] {
            dir_bytes.extend_from_slice(&word.to_le_bytes());
        }
        at = at.checked_add(part_len)?;
    }
    for c in calls.iter() {
        dir_bytes.extend_from_slice(c.call_part);
    }

    let mut records: OwnVec<(ContentId, OwnVec<u8, Global>), Global> =
        OwnVec::with_capacity_in(n_rec, Global);
    for &u in order.iter() {
        if let Some(slot) = flat.get_mut(u) {
            let (key, bytes) = core::mem::replace(slot, (ContentId::default(), OwnVec::new_in(Global)));
            records.push((key, bytes));
        }
    }
    drop(flat);

    let dir = Directory::open(dir_bytes.as_slice()).ok()?;
    let expansions_out = stage_names_exp_digest(dir, expansions_out_domain, |_| Some(()))?;
    let extras = crate::work::Extras { records, calls: call_count, released: None };
    Some((dir_bytes, extras, expansions_out))
}

/// Match names::encode_expansions_section. Check each referenced key in the same directory walk.
fn stage_names_exp_digest(
    dir: Directory<'_>,
    domain: &'static str,
    mut visit: impl FnMut(ContentId) -> Option<()>,
) -> Option<ContentId> {
    let calls = u32::try_from(dir.len()).ok()?;
    let mut hash = blaze_ids::Hasher::new(domain);
    hash.update(&u64::from(calls).to_le_bytes());
    for i in 0..dir.len() {
        let entry = dir.entry_at(i).ok()?;
        visit(entry.record)?;
        hash.id(&entry.call.0).id(&entry.record);
    }
    Some(hash.finish())
}

/// Bind the entire directory to the requested domain. The Stage::Names output identity
/// covers only call and record keys, so lengths, offsets and call data need this separate check.
fn stage_names_directory_digest(domain: &str, directory: &[u8]) -> ContentId {
    blaze_ids::Hasher::new("blaze-cli stage names exp directory 1")
        .part(domain.as_bytes())
        .part(directory)
        .finish()
}

/// Encodes `(dir_bytes, extras, expansions_out)` into the compact flat `BZNEXP4N` blob persisted
/// as `stage_names_exp.bin` alongside `expansions.bin` (Rule 21: domain-tagged).
fn encode_stage_names_exp_blob(
    dir_bytes: &[u8],
    extras: &crate::work::Extras,
    expansions_out: ContentId,
    expansions_out_domain: &'static str,
) -> Option<OwnVec<u8, Global>> {
    let dir_len = u32::try_from(dir_bytes.len()).ok()?;
    let rec_count = u32::try_from(extras.records.len()).ok()?;
    let mut total = STAGE_NAMES_EXP_HEADER.checked_add(dir_bytes.len())?;
    for (_, bytes) in extras.records.iter() {
        let _ = u32::try_from(bytes.len()).ok()?;
        total = total.checked_add(36)?.checked_add(bytes.len())?;
    }
    let directory_digest = stage_names_directory_digest(expansions_out_domain, dir_bytes);
    let mut out: OwnVec<u8, Global> = OwnVec::with_capacity_in(total, Global);
    out.extend_from_slice(&STAGE_NAMES_EXP_MAGIC);
    out.extend_from_slice(&directory_digest.0);
    out.extend_from_slice(&expansions_out.0);
    out.extend_from_slice(&extras.calls.to_le_bytes());
    out.extend_from_slice(&dir_len.to_le_bytes());
    out.extend_from_slice(&rec_count.to_le_bytes());
    out.extend_from_slice(dir_bytes);
    for (k, bytes) in extras.records.iter() {
        out.extend_from_slice(&k.0);
        let len = u32::try_from(bytes.len()).ok()?;
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(bytes.as_slice());
    }
    Some(out)
}

/// Verify the stored bytes and exact directory coverage before constructing CAS extras.
fn decode_stage_names_exp_blob(
    bytes: &[u8],
    expansions_out_domain: &'static str,
) -> Option<(OwnVec<u8, Global>, crate::work::Extras, ContentId)> {
    if bytes.len() < STAGE_NAMES_EXP_HEADER || bytes.get(..8) != Some(STAGE_NAMES_EXP_MAGIC.as_slice()) {
        return None;
    }
    let mut out_id = [0u8; 32];
    out_id.copy_from_slice(bytes.get(40..72)?);
    let expansions_out = ContentId(out_id);
    let calls = u32::from_le_bytes([bytes[72], bytes[73], bytes[74], bytes[75]]);
    let dir_len = usize::try_from(u32::from_le_bytes([bytes[76], bytes[77], bytes[78], bytes[79]])).ok()?;
    let rec_count = usize::try_from(u32::from_le_bytes([bytes[80], bytes[81], bytes[82], bytes[83]])).ok()?;
    let dir_end = STAGE_NAMES_EXP_HEADER.checked_add(dir_len)?;
    let dir_slice = bytes.get(STAGE_NAMES_EXP_HEADER..dir_end)?;
    if rec_count > bytes.len().checked_sub(dir_end)? / 36 {
        return None;
    }
    let mut dir_bytes: OwnVec<u8, Global> = OwnVec::with_capacity_in(dir_len, Global);
    dir_bytes.extend_from_slice(dir_slice);
    let directory_digest = stage_names_directory_digest(expansions_out_domain, dir_bytes.as_slice());
    if bytes.get(8..40)? != directory_digest.0.as_slice() {
        return None;
    }
    let dir = Directory::open(dir_bytes.as_slice()).ok()?;
    if calls != u32::try_from(dir.len()).ok()?
        || rec_count != usize::try_from(dir.records()).ok()?
        || rec_count > dir.len()
    {
        return None;
    }

    let mut cursor = dir_end;
    let mut records: OwnVec<(ContentId, OwnVec<u8, Global>), Global> = OwnVec::with_capacity_in(rec_count, Global);
    for _ in 0..rec_count {
        let data_start = cursor.checked_add(36)?;
        let header = bytes.get(cursor..data_start)?;
        let len = usize::try_from(u32::from_le_bytes(header.get(32..)?.try_into().ok()?)).ok()?;
        let data_end = data_start.checked_add(len)?;
        let data = bytes.get(data_start..data_end)?;
        let mut rec: OwnVec<u8, Global> = OwnVec::with_capacity_in(len, Global);
        rec.extend_from_slice(data);
        let key = record_key(rec.as_slice());
        if header.get(..32)? != key.0.as_slice() {
            return None;
        }
        if let Some((previous, _)) = records.as_slice().last() {
            if *previous >= key {
                return None;
            }
        }
        records.push((key, rec));
        cursor = data_end;
    }
    if cursor != bytes.len() {
        return None;
    }
    // Several calls can share one record. Every call must resolve and every record must be used.
    let mut seen = OwnVec::with_capacity_in(rec_count, Global);
    seen.resize(rec_count, false);
    let digest = stage_names_exp_digest(dir, expansions_out_domain, |key| {
        let pos = records.as_slice().binary_search_by_key(&key, |(k, _)| *k).ok()?;
        *seen.get_mut(pos)? = true;
        Some(())
    })?;
    if digest != expansions_out || seen.iter().any(|used| !*used) {
        return None;
    }
    let extras = crate::work::Extras { records, calls, released: None };
    Some((dir_bytes, extras, digest))
}

/// Decodes a `Stage::Names` form-5 `Directory` + compressed `Extras` pair into `BZNEXP02`
/// lazily when `Stage::Names` resolved a host toolchain crate before `native_module_compile`.
fn decode_stage_names_expansions_to_v2(
    dir_bytes: &[u8],
    extras: &[(ContentId, Mapping)],
) -> Option<Mapping> {
    let dir = Directory::open(dir_bytes).ok()?;
    let frame = Frame::with_reserve(256 << 20, Tag::Nameres).ok()?;
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let encoded = with alloc = alloc {
        let mut exp_map = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
        let mut orig_map = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
        for i in 0..dir.len() {
            let entry = dir.entry_at(i).ok()?;
            let pos = extras.binary_search_by_key(&entry.record, |(k, _)| *k).ok()?;
            let (_, rec_mapping) = extras.get(pos)?;
            let rec = ExpansionRecord::open_in(rec_mapping.bytes(), bump).ok()?;
            exp_map.0.insert(entry.call, rec.text);
            if entry.call_part.is_empty() && rec.column.is_empty() {
                orig_map.0.insert(entry.call, &[][..]);
            } else {
                let mut joined: OwnVec<u8, Bump<'_>> =
                    OwnVec::with_capacity_in(entry.call_part.len().checked_add(rec.column.len())?, bump);
                joined.extend_from_slice(entry.call_part);
                joined.extend_from_slice(rec.column);
                orig_map.0.insert(entry.call, joined.into_bump_slice());
            }
        }
        encode_expansions_v2(&exp_map.0, &orig_map.0)?
    };
    Some(Mapping::copy(encoded.as_slice()))
}

// ============================================================================
// `meta.bin` codec (`unresolved: u32` + sorted handed `(CrateItemKey, ContentId)`)
// ============================================================================

fn encode_sysroot_meta<'a>(
    unresolved: u32,
    handed_deps: &[(CrateItemKey, ContentId)],
    alloc: Alloc<'a>,
) -> Result<crate::guarded::Scratch<'a, u8>, &'static str> {
    with alloc = alloc {
        let count = u32::try_from(handed_deps.len()).map_err(|_| "sysroot dependency count exceeds u32")?;
        let len = handed_deps.len().checked_mul(SYSROOT_META_ROW).and_then(|n| n.checked_add(SYSROOT_META_HEADER))
            .filter(|&n| isize::try_from(n).is_ok()).ok_or("sysroot metadata exceeds address space")?;
        let mut out = crate::guarded::Scratch::with_capacity(len);
        out.extend_from_slice(&SYSROOT_META_MAGIC);
        out.extend_from_slice(&unresolved.to_le_bytes());
        out.extend_from_slice(&count.to_le_bytes());
        for &(dep_key, dep_digest) in handed_deps {
            out.extend_from_slice(&dep_key.0.0);
            out.extend_from_slice(&dep_digest.0);
        }
        Ok(out)
    }
}

fn decode_sysroot_meta(bytes: &[u8]) -> Option<(u32, Arc<[(CrateItemKey, ContentId)]>)> {
    if bytes.len() < SYSROOT_META_HEADER || bytes.get(..8) != Some(SYSROOT_META_MAGIC.as_slice()) {
        return None;
    }
    let unresolved = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    let count = usize::try_from(u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]])).ok()?;
    let expected = count.checked_mul(SYSROOT_META_ROW)?.checked_add(SYSROOT_META_HEADER)?;
    if bytes.len() != expected {
        return None;
    }
    let mut handed = std::vec::Vec::with_capacity(count);
    for i in 0..count {
        let at = SYSROOT_META_HEADER + i * SYSROOT_META_ROW;
        let mut k = [0u8; 32];
        let mut d = [0u8; 32];
        k.copy_from_slice(bytes.get(at..at + 32)?);
        d.copy_from_slice(bytes.get(at + 32..at + 64)?);
        handed.push((CrateItemKey(ContentId(k)), ContentId(d)));
    }
    Some((unresolved, Arc::from(handed)))
}

// ============================================================================
// Shared Immutable Host Sysroot Crate & Wave-Scoped ResolvedHostSysroot
// ============================================================================

/// Expansion backing for a [`SharedSysrootCrate`]: either immediately available as `BZNEXP02`
/// (produced by `native_sysroot` or mapped from disk) or lazily decoded from `Stage::Names`'s
/// `(Directory, Extras)` only if `native_module_compile` actually asks for it.
#[derive(Clone)]
enum SharedExpansions {
    ReadyV2(Mapping),
    LazyFromNames {
        dir: Mapping,
        extras: Arc<[(ContentId, Mapping)]>,
        v2: Arc<OnceLock<Option<Mapping>>>,
    },
}

/// Verified, 16-byte-aligned host toolchain crate records shared in memory between
/// `native_module_compile` and `Stage::Names` (Rules 51, 70, 74).
#[derive(Clone)]
pub(crate) struct SharedSysrootCrate {
    pub(crate) key: CrateItemKey,
    pub(crate) exports: Mapping,
    pub(crate) read: Mapping,
    pub(crate) names: Mapping,
    pub(crate) items: Mapping,
    pub(crate) links: Mapping,
    expansions: SharedExpansions,
    stage_names_exp: Option<Mapping>,
    handed_deps: Arc<[(CrateItemKey, ContentId)]>,
    pub(crate) unresolved: u32,
}

impl SharedSysrootCrate {
    /// Returns the `BZNEXP02` expansion table bytes (O(1) when ready, decoded once lazily when
    /// published from `Stage::Names`).
    pub(crate) fn expansions_v2(&self) -> Option<&[u8]> {
        match &self.expansions {
            SharedExpansions::ReadyV2(m) => Some(m.bytes()),
            SharedExpansions::LazyFromNames { dir, extras, v2 } => v2
                .get_or_init(|| decode_stage_names_expansions_to_v2(dir.bytes(), extras))
                .as_ref()
                .map(Mapping::bytes),
        }
    }

    /// Rule 21 airtight check: returns `true` iff every dependency recorded in `self.handed_deps`
    /// is present in `deps` with the exact same `EXPORTS_DOMAIN` digest.
    pub(crate) fn matches_deps(&self, deps: &[VerifiedExports<'_>], alloc: impl core::alloc::Allocator) -> bool {
        let mut by_key = blaze_own::BTreeMap::new_in(alloc);
        for dep in deps {
            by_key.entry(dep.key()).or_insert(dep);
        }
        for &(want_key, want_digest) in self.handed_deps.iter() {
            let Some(found) = by_key.get(&want_key) else {
                return false;
            };
            let actual_digest = ContentId::of(EXPORTS_DOMAIN, found.bytes());
            if actual_digest != want_digest {
                return false;
            }
        }
        true
    }
}

/// Complete, verified host sysroot snapshot for one `(host_triple, tc_id, producers, needs_bstd)`
/// tuple, shared across every concurrent `MacroModule` compile in the active wave via `OwnArc`
/// (zero re-mmaps, zero re-decodes, zero `SYSROOT_INIT_LOCK`).
pub(crate) struct ResolvedHostSysroot {
    crates: OwnArc<[SharedSysrootCrate], SharedAlloc<'static>>,
    target_cfg: OwnArc<
        [(
            blaze_own::String<SharedAlloc<'static>>,
            Option<blaze_own::String<SharedAlloc<'static>>>,
        )],
        SharedAlloc<'static>,
    >,
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<SharedSysrootCrate>();
    assert_send_sync::<ResolvedHostSysroot>();
};

impl ResolvedHostSysroot {
    #[inline]
    pub(crate) fn crate_at(&self, tc_index: usize) -> Option<&SharedSysrootCrate> {
        self.crates.get(tc_index)
    }

    #[inline]
    pub(crate) fn target_cfg(
        &self,
    ) -> &[(
        blaze_own::String<SharedAlloc<'static>>,
        Option<blaze_own::String<SharedAlloc<'static>>>,
    )] {
        &self.target_cfg
    }
}

/// [`Kept`] adapter handing every pre-resolved host sysroot crate (`krate >= tc_base`) directly
/// from an in-memory [`ResolvedHostSysroot`] to `blaze_scope::crate_scope::resolve_kept`.
pub(crate) struct ResolvedHostSysrootKept<'s> {
    tc_base: usize,
    sysroot: &'s ResolvedHostSysroot,
}

impl<'s> ResolvedHostSysrootKept<'s> {
    pub(crate) fn new(tc_base: usize, sysroot: &'s ResolvedHostSysroot) -> Self {
        Self { tc_base, sysroot }
    }
}

impl Kept for ResolvedHostSysrootKept<'_> {
    fn find(&self, krate: usize) -> Option<(&[u8], &[u8], &[u8])> {
        let tc_idx = krate.checked_sub(self.tc_base)?;
        let entry = self.sysroot.crate_at(tc_idx)?;
        Some((entry.exports.bytes(), &[], entry.read.bytes()))
    }

    fn made(&self, _krate: usize, _record: &[u8], _inner: &[u8], _read: &[u8]) {}
}

// ============================================================================
// Command-Scoped Bridge Between `Stage::Names` and `native_module_compile`
// ============================================================================

enum InFlightCrateState {
    Running { waiters: std::vec::Vec<Arc<Parker>> },
    Done(Option<SharedSysrootCrate>),
}

struct InFlightCrate {
    state: BlazeLock<InFlightCrateState>,
}

impl InFlightCrate {
    fn new() -> Self {
        Self {
            state: BlazeLock::new(
                "native_sysroot.crate_singleflight.inflight",
                InFlightCrateState::Running { waiters: std::vec::Vec::new() },
            ),
        }
    }

    fn finish(&self, outcome: Option<SharedSysrootCrate>) {
        let mut guard = self.state.lock();
        let prev = core::mem::replace(&mut *guard, InFlightCrateState::Done(outcome));
        drop(guard);
        if let InFlightCrateState::Running { waiters } = prev {
            for waiter in waiters {
                waiter.unpark();
            }
        }
    }

    fn wait(&self, cx: &Cx, clock: &bstd::clock::Clock) -> Option<SharedSysrootCrate> {
        let _span = cx.span("crate scope: wait host sysroot crate singleflight");
        let wait_clock = WaitClock(clock);
        let deadline = bounded_deadline(cx, &wait_clock, SYSROOT_SINGLEFLIGHT_WAIT);
        let parker = Arc::new(Parker::new());
        let mut registered = false;
        loop {
            {
                let mut guard = self.state.lock();
                match &mut *guard {
                    InFlightCrateState::Done(outcome) => return outcome.clone(),
                    InFlightCrateState::Running { waiters } => {
                        if !registered {
                            waiters.push(Arc::clone(&parker));
                            registered = true;
                        }
                    }
                }
            }
            match parker.park(
                "crate scope: wait host sysroot crate singleflight",
                Some(deadline),
                &wait_clock,
            ) {
                Ok(Waited::Ready(())) => continue,
                Ok(Waited::Deadline) | Err(_) => return None,
            }
        }
    }
}

struct HostSysrootBridgeInner {
    registered_keys: BTreeSet<CrateItemKey>,
    sysroot_dir: Option<std::path::PathBuf>,
    crates: BTreeMap<CrateItemKey, SharedSysrootCrate>,
    in_flight: BTreeMap<CrateItemKey, Arc<InFlightCrate>>,
}

struct HostSysrootBridge {
    inner: BlazeLock<HostSysrootBridgeInner>,
}

impl HostSysrootBridge {
    fn new() -> Self {
        Self {
            inner: BlazeLock::new(
                "native_sysroot.command_bridge",
                HostSysrootBridgeInner {
                    registered_keys: BTreeSet::new(),
                    sysroot_dir: None,
                    crates: BTreeMap::new(),
                    in_flight: BTreeMap::new(),
                },
            ),
        }
    }
}

static ACTIVE_HOST_SYSROOT: BlazeLock<Option<Weak<HostSysrootBridge>>> =
    BlazeLock::new("native_sysroot.active_bridge", None);

/// Strong command-scoped lease keeping [`HostSysrootBridge`] alive while either `Names<'f>` or
/// `NativeWaveCache` is live, reclaiming 100% of memory immediately at command end (Rules 51 & 70).
#[derive(Clone)]
pub(crate) struct HostSysrootLease(Arc<HostSysrootBridge>);

/// Acquires or creates the active command's [`HostSysrootLease`].
pub(crate) fn acquire_command_lease() -> HostSysrootLease {
    let mut guard = ACTIVE_HOST_SYSROOT.lock();
    if let Some(existing) = guard.as_ref().and_then(|weak| weak.upgrade()) {
        return HostSysrootLease(existing);
    }
    let created = Arc::new(HostSysrootBridge::new());
    *guard = Some(Arc::downgrade(&created));
    HostSysrootLease(created)
}

fn active_bridge() -> Option<Arc<HostSysrootBridge>> {
    let guard = ACTIVE_HOST_SYSROOT.lock();
    guard.as_ref().and_then(|weak| weak.upgrade())
}

/// Registers host toolchain `CrateItemKey`s discovered by `Names::of_list` or `Toolchain::open`
/// so `Stage::Names` knows which crates participate in host-sysroot sharing.
pub(crate) fn register_host_toolchain_keys(
    lease: &HostSysrootLease,
    keys: impl IntoIterator<Item = CrateItemKey>,
) {
    let mut guard = lease.0.inner.lock();
    guard.registered_keys.extend(keys);
}

/// Configures the command bridge's content-addressed `<store>/native-sysroot-v1/<dir>/` disk
/// directory right at command start so `Stage::Names` (including wave-0 `core` at `t = 0.0 s`)
/// hits disk-cached sysroot records immediately without waiting for `native_module_compile`.
pub(crate) fn configure_command_bridge_disk_dir(
    lease: &HostSysrootLease,
    store: &Path,
    host_triple: &str,
    tc_id: ToolchainId,
    producers: &Producers,
) {
    let Ok(name_frame) = Frame::new(Tag::Other) else {
        return;
    };
    let name_erased = Erased::new(&name_frame);
    let dir_name = native_sysroot_dir_name(host_triple, tc_id, producers, name_erased.handle());
    let sysroot_dir = store.join("native-sysroot-v1").join(dir_name.as_str());
    let mut guard = lease.0.inner.lock();
    guard.sysroot_dir = Some(sysroot_dir);
}

fn bridge_get(key: CrateItemKey) -> Option<SharedSysrootCrate> {
    let bridge = active_bridge()?;
    let guard = bridge.inner.lock();
    guard.crates.get(&key).cloned()
}

fn bridge_insert(entry: SharedSysrootCrate) {
    if let Some(bridge) = active_bridge() {
        let mut guard = bridge.inner.lock();
        guard.registered_keys.insert(entry.key);
        guard.crates.entry(entry.key).or_insert(entry);
    }
}

/// RAII leadership guard for one host toolchain crate in [`HostSysrootBridge`]'s per-crate
/// singleflight map: ensures concurrent `Stage::Names` and `resolve_or_load_host_sysroot` callers
/// coalesce onto ONE resolution and never hang on error or panic (Rules 18 & 20).
pub(crate) struct CrateFlightLead {
    bridge: Arc<HostSysrootBridge>,
    key: CrateItemKey,
    flight: Arc<InFlightCrate>,
    completed: bool,
}

impl CrateFlightLead {
    fn finish(mut self, entry: Option<SharedSysrootCrate>) {
        {
            let mut guard = self.bridge.inner.lock();
            if let Some(ref e) = entry {
                guard.registered_keys.insert(e.key);
                guard.crates.entry(e.key).or_insert_with(|| e.clone());
            }
            if guard
                .in_flight
                .get(&self.key)
                .map_or(false, |cur| Arc::ptr_eq(cur, &self.flight))
            {
                guard.in_flight.remove(&self.key);
            }
        }
        self.completed = true;
        self.flight.finish(entry);
    }
}

impl Drop for CrateFlightLead {
    fn drop(&mut self) {
        if !self.completed {
            {
                let mut guard = self.bridge.inner.lock();
                if guard
                    .in_flight
                    .get(&self.key)
                    .map_or(false, |cur| Arc::ptr_eq(cur, &self.flight))
                {
                    guard.in_flight.remove(&self.key);
                }
            }
            self.flight.finish(None);
        }
    }
}

enum CrateClaim {
    Ready(SharedSysrootCrate),
    Leader(CrateFlightLead),
    Bypass,
}

/// Atomically checks RAM -> persisted `<sysroot_dir>/<key>/` on disk -> active singleflight
/// leader -> claims leadership for one host toolchain crate `key`. Shared by BOTH `Stage::Names`
/// and `resolve_or_load_host_sysroot` so `core` (and every other sysroot crate) is resolved at
/// most once per command and reused from disk at `t = 0.0 s` (Rule 18, Rule 30).
fn bridge_claim_or_wait_on(
    bridge: &Arc<HostSysrootBridge>,
    cx: &Cx,
    clock: &bstd::clock::Clock,
    key: CrateItemKey,
    disk_dir_override: Option<&Path>,
    require_registered: bool,
) -> CrateClaim {
    let mut probed_disk = false;
    for _attempt in 0..4 {
        let (wait_flight, disk_dir) = {
            let mut guard = bridge.inner.lock();
            if let Some(entry) = guard.crates.get(&key) {
                return CrateClaim::Ready(entry.clone());
            }
            if require_registered && !guard.registered_keys.contains(&key) {
                return CrateClaim::Bypass;
            }
            if let Some(flight) = guard.in_flight.get(&key) {
                (Some(Arc::clone(flight)), None)
            } else {
                let dir = if probed_disk {
                    None
                } else {
                    disk_dir_override
                        .map(Path::to_path_buf)
                        .or_else(|| guard.sysroot_dir.clone())
                };
                if dir.is_some() {
                    (None, dir)
                } else {
                    guard.registered_keys.insert(key);
                    let flight = Arc::new(InFlightCrate::new());
                    guard.in_flight.insert(key, Arc::clone(&flight));
                    return CrateClaim::Leader(CrateFlightLead {
                        bridge: Arc::clone(bridge),
                        key,
                        flight,
                        completed: false,
                    });
                }
            }
        };

        if let Some(flight) = wait_flight {
            if let Some(entry) = flight.wait(cx, clock) {
                return CrateClaim::Ready(entry);
            }
            // Leader failed or timed out without publishing; re-check once or take over.
            continue;
        }

        if let Some(dir) = disk_dir {
            probed_disk = true;
            if let Some(on_disk) = load_sysroot_crate_from_disk(&dir, key) {
                let mut guard = bridge.inner.lock();
                guard.registered_keys.insert(key);
                let stored = guard.crates.entry(key).or_insert(on_disk).clone();
                return CrateClaim::Ready(stored);
            }
            // Not on disk: loop to double-check `crates`/`in_flight` and claim leadership.
            continue;
        }
    }
    CrateClaim::Bypass
}

fn bridge_claim_or_wait(
    cx: &Cx,
    clock: &bstd::clock::Clock,
    key: CrateItemKey,
    disk_dir_override: Option<&Path>,
    require_registered: bool,
) -> CrateClaim {
    let Some(bridge) = active_bridge() else {
        if let Some(on_disk) = disk_dir_override.and_then(|dir| load_sysroot_crate_from_disk(dir, key)) {
            return CrateClaim::Ready(on_disk);
        }
        return CrateClaim::Bypass;
    };
    bridge_claim_or_wait_on(&bridge, cx, clock, key, disk_dir_override, require_registered)
}

fn build_stage_names_resolution_from_shared(
    cx: &Cx,
    job: &crate::names::ScopeJob<'_>,
    entry: &SharedSysrootCrate,
    out_domain: &'static str,
    names_out_domain: &'static str,
    items_out_domain: &'static str,
    expansions_out_domain: &'static str,
) -> Option<crate::names::Resolution> {
    if !entry.matches_deps(job.deps, job.kept) {
        return None;
    }
    let _span = cx.span("crate scope: reuse resolved host sysroot crate");
    let cached = entry.stage_names_exp.as_ref()
        .and_then(|blob| decode_stage_names_exp_blob(blob.bytes(), expansions_out_domain));
    let (dir_bytes, extras, expansions_out) = if let Some(decoded) = cached {
        decoded
    } else {
        let v2 = entry.expansions_v2()?;
        // Native-first snapshots have no compressed sidecar. Never mutate a sealed directory.
        encode_expansions_v2_to_stage_names(cx, job.workers, v2, expansions_out_domain)?
    };

    let exports = entry.exports.bytes();
    let names = entry.names.bytes();
    let items = entry.items.bytes();
    let links = entry.links.bytes();
    let names_out = ContentId::of(names_out_domain, names);
    let items_out = ContentId::of(items_out_domain, items);

    let payload = crate::names::sections::write(
        entry.unresolved,
        [exports, &[], names, items, &[], dir_bytes.as_slice(), links, &[]],
    );

    let mut out_h = blaze_ids::Hasher::new(out_domain);
    out_h
        .update(&u64::try_from(exports.len()).unwrap_or(u64::MAX).to_le_bytes())
        .update(exports);
    out_h.id(&names_out);
    out_h.id(&items_out);
    out_h.id(&expansions_out);
    out_h.update(&0u64.to_le_bytes()); // toolchain crates read zero checkout files
    let out = out_h.finish();

    let resolved = crate::names::resolved_from_host_sysroot(payload, out, extras, job.kept);
    Some(crate::names::Resolution::Made {
        resolved,
        ok: true,
        unresolved: entry.unresolved,
        oracle: None,
        d189: None,
    })
}

/// Outcome of [`acquire_for_stage_names`] for `names::resolve_with_prepares`.
pub(crate) enum StageNamesAcquire {
    /// Reused from RAM, disk-cached `<store>/native-sysroot-v1/<dir>/`, or a coalesced leader.
    Reused(crate::names::Resolution),
    /// Caller must run `blaze-scope`, holding an optional [`CrateFlightLead`] to publish and wake
    /// any concurrent `resolve_or_load_host_sysroot` follower.
    Resolve(Option<CrateFlightLead>),
}

/// Fast-path lookup & singleflight entry called by `names::resolve_with_prepares`:
/// 1. Reuses an eligible host toolchain crate from RAM or disk `<store>/native-sysroot-v1/<dir>/`
///    right at `t = 0.0 s` (even before or without `resolve_or_load_host_sysroot`).
/// 2. Coalesces with an in-flight `resolve_or_load_host_sysroot` leader on a cold `BLAZE_HOME`
///    so `core` is NEVER double-resolved.
/// 3. Claims leadership when `Stage::Names` arrives first so `resolve_or_load_host_sysroot`
///    coalesces onto `Stage::Names` instead of double-resolving (Rules 18, 21, 30).
pub(crate) fn acquire_for_stage_names(
    cx: &Cx,
    job: &crate::names::ScopeJob<'_>,
    out_domain: &'static str,
    names_out_domain: &'static str,
    items_out_domain: &'static str,
    expansions_out_domain: &'static str,
) -> StageNamesAcquire {
    if job.member
        || job.input.script.is_some()
        || !job.corrected.is_empty()
        || job.oracle.on()
        || job.block_scopes != blaze_scope::surface::BlockScopes::Modules
        || job.input.cfg.iter().any(|(k, _)| *k == "test")
    {
        return StageNamesAcquire::Resolve(None);
    }
    match bridge_claim_or_wait(cx, job.clock, job.input.key, None, true) {
        CrateClaim::Ready(entry) => {
            if let Some(res) = build_stage_names_resolution_from_shared(
                cx,
                job,
                &entry,
                out_domain,
                names_out_domain,
                items_out_domain,
                expansions_out_domain,
            ) {
                return StageNamesAcquire::Reused(res);
            }
            StageNamesAcquire::Resolve(None)
        }
        CrateClaim::Leader(lead) => StageNamesAcquire::Resolve(Some(lead)),
        CrateClaim::Bypass => StageNamesAcquire::Resolve(None),
    }
}

/// Fast-path publisher called by `names::resolve_with_prepares`: when `Stage::Names` resolves a
/// registered host toolchain crate first, publishes its verified sections into the command's
/// [`HostSysrootBridge`], wakes any coalesced `resolve_or_load_host_sysroot` follower, and
/// persists `<sysroot_dir>/<key>/` (including pre-compressed `stage_names_exp.bin`) to disk.
pub(crate) fn publish_from_stage_names(
    job: &crate::names::ScopeJob<'_>,
    resolved: &crate::names::Resolved,
    unresolved: u32,
    expansions_out_domain: &'static str,
    lead: Option<CrateFlightLead>,
) {
    if job.member
        || job.input.script.is_some()
        || !job.corrected.is_empty()
        || job.oracle.on()
        || job.block_scopes != blaze_scope::surface::BlockScopes::Modules
        || job.input.cfg.iter().any(|(k, _)| *k == "test")
    {
        if let Some(lead) = lead {
            lead.finish(None);
        }
        return;
    }
    let (files, absent, data) = resolved.checkout_reads();
    if !files.is_empty() || !absent.is_empty() || !data.is_empty() {
        if let Some(lead) = lead {
            lead.finish(None);
        }
        return;
    }
    let Some(bridge) = active_bridge() else {
        if let Some(lead) = lead {
            lead.finish(None);
        }
        return;
    };
    let disk_dir = {
        let guard = bridge.inner.lock();
        if lead.is_none()
            && (!guard.registered_keys.contains(&job.input.key)
                || guard.crates.contains_key(&job.input.key))
        {
            return;
        }
        guard.sysroot_dir.clone()
    };
    let Ok(secs) = crate::names::sections::sections(resolved.payload()) else {
        if let Some(lead) = lead {
            lead.finish(None);
        }
        return;
    };
    if secs.exports.is_empty() || secs.names.is_empty() || secs.items.is_empty() {
        if let Some(lead) = lead {
            lead.finish(None);
        }
        return;
    }
    let exports = Mapping::copy(secs.exports);
    let names = Mapping::copy(secs.names);
    let items = Mapping::copy(secs.items);
    let links = Mapping::copy(secs.links);
    if VerifiedExports::check_header(exports.bytes()).is_err()
        || names_record::Verified::check_header(names.bytes()).is_err()
        || VerifiedItems::check_header(items.bytes()).is_err()
    {
        if let Some(lead) = lead {
            lead.finish(None);
        }
        return;
    }
    let mut handed_vec: std::vec::Vec<(CrateItemKey, ContentId)> =
        std::vec::Vec::with_capacity(job.deps.len());
    for dep in job.deps {
        handed_vec.push((dep.key(), ContentId::of(EXPORTS_DOMAIN, dep.bytes())));
    }
    handed_vec.sort_unstable();
    handed_vec.dedup();
    let Ok(read_frame) = Frame::with_reserve(1 << 20, Tag::Nameres) else {
        if let Some(lead) = lead {
            lead.finish(None);
        }
        return;
    };
    let read_erased = Erased::new(&read_frame);
    let read_bytes = blaze_scope::asked::encode_handed(
        job.input.key,
        &handed_vec,
        read_erased.handle(),
    );
    let read = Mapping::copy(read_bytes.as_slice());

    let dir = Mapping::copy(secs.expansions);
    let extras_src = resolved.expansions();
    let mut extras_copied: std::vec::Vec<(ContentId, Mapping)> =
        std::vec::Vec::with_capacity(extras_src.records.len());
    for (k, bytes) in extras_src.records.iter() {
        extras_copied.push((*k, Mapping::copy(bytes.as_slice())));
    }
    extras_copied.sort_unstable_by_key(|(k, _)| *k);

    let stage_names_exp = Directory::open(secs.expansions).ok().and_then(|d| {
        let expansions_out = stage_names_exp_digest(d, expansions_out_domain, |_| Some(()))?;
        let blob = encode_stage_names_exp_blob(secs.expansions, extras_src, expansions_out, expansions_out_domain)?;
        Some(Mapping::copy(blob.as_slice()))
    });

    let entry = SharedSysrootCrate {
        key: job.input.key,
        exports,
        read,
        names,
        items,
        links,
        expansions: SharedExpansions::LazyFromNames {
            dir,
            extras: Arc::from(extras_copied),
            v2: Arc::new(OnceLock::new()),
        },
        stage_names_exp,
        handed_deps: Arc::from(handed_vec),
        unresolved,
    };
    if let Some(lead) = lead {
        lead.finish(Some(entry.clone()));
    } else {
        let mut guard = bridge.inner.lock();
        guard.crates.entry(entry.key).or_insert_with(|| entry.clone());
    }
    // Persist the freshly resolved sysroot crate (and its pre-compressed `stage_names_exp.bin`)
    // to `<store>/native-sysroot-v1/<dir>/` so future cold checks hit disk at `t = 0.0 s`.
    if let Some(sysroot_dir) = disk_dir {
        if let Ok(meta_frame) = Frame::with_reserve(256 << 10, Tag::Other) {
            let meta_erased = Erased::new(&meta_frame);
            if let Err(error) = publish_sysroot_crate_to_disk(&sysroot_dir, &entry, meta_erased.handle()) {
                std::eprintln!("blaze: publish native sysroot {}: {error}", sysroot_dir.display());
            }
        }
    }
}

// ============================================================================
// Bounded Wave-Scoped Singleflight (`HostSysrootSingleflight`, replacing `SYSROOT_INIT_LOCK`)
// ============================================================================

enum InFlightSysrootState {
    Running {
        waiters: OwnVec<OwnArc<Parker, SharedAlloc<'static>>, SharedAlloc<'static>>,
    },
    Done(
        Result<
            OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>,
            blaze_own::String<SharedAlloc<'static>>,
        >,
    ),
}

struct InFlightSysroot {
    state: BlazeLock<InFlightSysrootState>,
}

impl InFlightSysroot {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            state: BlazeLock::new(
                "native_sysroot.singleflight.inflight",
                InFlightSysrootState::Running { waiters: OwnVec::new_in(shared) },
            ),
        }
    }

    fn finish(
        &self,
        outcome: Result<
            OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>,
            blaze_own::String<SharedAlloc<'static>>,
        >,
    ) {
        let mut guard = self.state.lock();
        let prev = core::mem::replace(&mut *guard, InFlightSysrootState::Done(outcome));
        drop(guard);
        if let InFlightSysrootState::Running { waiters } = prev {
            for waiter in waiters {
                waiter.unpark();
            }
        }
    }

    fn wait(
        &self,
        cx: &Cx,
        clock: &bstd::clock::Clock,
        shared: SharedAlloc<'static>,
    ) -> Result<OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>, std::string::String> {
        let _span = cx.span("native compile: wait host sysroot singleflight");
        let wait_clock = WaitClock(clock);
        let deadline = bounded_deadline(cx, &wait_clock, SYSROOT_SINGLEFLIGHT_WAIT);
        let parker = OwnArc::new_in(Parker::new(), shared);
        let mut registered = false;
        loop {
            {
                let mut guard = self.state.lock();
                match &mut *guard {
                    InFlightSysrootState::Done(Ok(arc)) => return Ok(OwnArc::clone(arc)),
                    InFlightSysrootState::Done(Err(msg)) => {
                        return Err(std::string::String::from(msg.as_str()));
                    }
                    InFlightSysrootState::Running { waiters } => {
                        if !registered {
                            waiters.push(OwnArc::clone(&parker));
                            registered = true;
                        }
                    }
                }
            }
            match parker.park(
                "native compile: wait host sysroot singleflight",
                Some(deadline),
                &wait_clock,
            ) {
                Ok(Waited::Ready(())) => continue,
                Ok(Waited::Deadline) => {
                    return Err(std::format!(
                        "timed out after {}s waiting for host sysroot singleflight leader",
                        SYSROOT_SINGLEFLIGHT_WAIT.as_secs()
                    ));
                }
                Err(error) => {
                    return Err(std::format!(
                        "host sysroot singleflight park failed: {error}"
                    ));
                }
            }
        }
    }
}

enum SysrootSlot {
    Ready(OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>),
    InFlight(OwnArc<InFlightSysroot, SharedAlloc<'static>>),
}

/// Wave-scoped singleflight table stored on `NativeWaveCache`: eliminates the global
/// `SYSROOT_INIT_LOCK` mutex herd so at most one leader resolves/loads the host sysroot DAG per
/// wave while followers wait with a bounded `Parker` deadline (Rule 18).
pub(crate) struct HostSysrootSingleflight {
    slots: BlazeLock<Map<(ContentId, bool), SysrootSlot, FixedState, SharedAlloc<'static>>>,
    shared: SharedAlloc<'static>,
}

const _: fn() = || {
    fn assert_sync<T: Sync>() {}
    assert_sync::<HostSysrootSingleflight>();
};

impl HostSysrootSingleflight {
    pub(crate) fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            slots: BlazeLock::new(
                "native_sysroot.singleflight.slots",
                Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
            ),
            shared,
        }
    }

    /// Runs `resolve_leader` at most once per `(dir_key, needs_bstd)` key; concurrent callers park
    /// with a bounded deadline and receive a zero-copy clone of `OwnArc<ResolvedHostSysroot>`.
    pub(crate) fn get_or_resolve(
        &self,
        cx: &Cx,
        clock: &bstd::clock::Clock,
        key: (ContentId, bool),
        resolve_leader: impl FnOnce() -> Result<ResolvedHostSysroot, std::string::String>,
    ) -> Result<OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>, std::string::String> {
        let inflight = {
            let mut guard = self.slots.lock();
            match guard.get(&key) {
                Some(SysrootSlot::Ready(arc)) => return Ok(OwnArc::clone(arc)),
                Some(SysrootSlot::InFlight(flight)) => Err(OwnArc::clone(flight)),
                None => {
                    let flight = OwnArc::new_in(InFlightSysroot::new_in(self.shared), self.shared);
                    guard.insert(key, SysrootSlot::InFlight(OwnArc::clone(&flight)));
                    Ok(flight)
                }
            }
        };

        let flight = match inflight {
            Ok(leader_flight) => leader_flight,
            Err(follower_flight) => return follower_flight.wait(cx, clock, self.shared),
        };

        struct LeaderGuard<'a> {
            owner: &'a HostSysrootSingleflight,
            key: (ContentId, bool),
            flight: OwnArc<InFlightSysroot, SharedAlloc<'static>>,
            completed: bool,
        }

        impl Drop for LeaderGuard<'_> {
            fn drop(&mut self) {
                if !self.completed {
                    {
                        let mut guard = self.owner.slots.lock();
                        guard.remove(&self.key);
                    }
                    let msg = blaze_own::String::from_str_in(
                        "host sysroot singleflight leader panicked before completing",
                        self.owner.shared,
                    );
                    self.flight.finish(Err(msg));
                }
            }
        }

        let mut guard = LeaderGuard { owner: self, key, flight, completed: false };
        match resolve_leader() {
            Ok(resolved) => {
                let arc = OwnArc::new_in(resolved, self.shared);
                {
                    let mut slots = self.slots.lock();
                    slots.insert(key, SysrootSlot::Ready(OwnArc::clone(&arc)));
                }
                guard.completed = true;
                guard.flight.finish(Ok(OwnArc::clone(&arc)));
                Ok(arc)
            }
            Err(err_msg) => {
                {
                    let mut slots = self.slots.lock();
                    slots.remove(&key);
                }
                guard.completed = true;
                let shared_msg = blaze_own::String::from_str_in(&err_msg, self.shared);
                guard.flight.finish(Err(shared_msg));
                Err(err_msg)
            }
        }
    }
}

// ============================================================================
// Disk Load / Atomic Publish (`<store>/native-sysroot-v1/<dir>/<crate_key_hex>/`)
// ============================================================================

const MANIFEST_FILE: &str = "manifest.bin";
const SECTION_FILES: [&str; 8] = [
    "exports.bin", "read.bin", "names.bin", "items.bin", "links.bin", "meta.bin",
    "expansions.bin", STAGE_NAMES_EXP_FILE,
];
const MANIFEST_LEN: usize = 8 + 32 * SECTION_FILES.len() + 32;

/// Canonical fixed-order digest table followed by its root. Hash optional presence separately
/// from the bytes, so even an empty file cannot stand in for an absent sidecar.
fn snapshot_manifest(
    sysroot_dir: &Path,
    key: CrateItemKey,
    sections: [Option<&[u8]>; SECTION_FILES.len()],
) -> [u8; MANIFEST_LEN] {
    let mut manifest = [0u8; MANIFEST_LEN];
    manifest[..8].copy_from_slice(b"BZNSMF01");
    let mut root = blaze_ids::Hasher::new("blaze-cli native sysroot snapshot 1");
    root.opt_part(sysroot_dir.file_name().map(|name| name.as_encoded_bytes())).id(&key.0);
    for (i, (name, bytes)) in SECTION_FILES.iter().zip(sections).enumerate() {
        let mut section = blaze_ids::Hasher::new("blaze-cli native sysroot section 1");
        section.part(name.as_bytes()).opt_part(bytes);
        let at = 8 + 32 * i;
        manifest[at..at + 32].copy_from_slice(&section.finish().0);
    }
    let end = MANIFEST_LEN - 32;
    root.update(&manifest[..end]);
    manifest[end..].copy_from_slice(&root.finish().0);
    manifest
}

#[derive(Debug)]
enum SnapshotError {
    Read(&'static str, std::io::Error),
    Unexpected(std::ffi::OsString),
    Digest(&'static str),
    Invalid(&'static str),
}

impl core::fmt::Display for SnapshotError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Read(name, error) => write!(f, "read {name}: {error}"),
            Self::Unexpected(name) => write!(f, "unexpected snapshot entry {name:?}"),
            Self::Digest(name) => write!(f, "missing or incorrect digest for {name}"),
            Self::Invalid(name) => write!(f, "invalid {name}"),
        }
    }
}

fn load_sysroot_crate_from_disk(
    sysroot_dir: &Path,
    key: CrateItemKey,
) -> Option<SharedSysrootCrate> {
    let key_hex_buf = hex_bytes_buf(&key.0.0);
    let key_hex = match core::str::from_utf8(&key_hex_buf) {
        Ok(key) => key,
        Err(error) => {
            std::eprintln!("blaze: invalid native sysroot key encoding: {error}");
            return None;
        }
    };
    let dir = sysroot_dir.join(key_hex);
    match read_snapshot(sysroot_dir, &dir, key) {
        Ok(entry) => Some(entry),
        Err(SnapshotError::Read("directory", ref error))
            if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => {
            std::eprintln!("blaze: rejecting native sysroot {}: {error}", dir.display());
            None
        }
    }
}

fn read_snapshot(
    sysroot_dir: &Path,
    dir: &Path,
    key: CrateItemKey,
) -> Result<SharedSysrootCrate, SnapshotError> {
    // Reject unsealed entries and non-regular files before opening any mapping.
    let entries = std::fs::read_dir(dir).map_err(|e| SnapshotError::Read("directory", e))?;
    for item in entries {
        let item = item.map_err(|e| SnapshotError::Read("directory entry", e))?;
        let name = item.file_name();
        let known = name.to_str().map_or(false, |s| s == MANIFEST_FILE || SECTION_FILES.contains(&s));
        if !known || !item.file_type().map_err(|e| SnapshotError::Read("file type", e))?.is_file() {
            return Err(SnapshotError::Unexpected(name));
        }
    }
    let map = |name: &'static str| {
        Mapping::map_file(&dir.join(name)).map_err(|e| SnapshotError::Read(name, e))
    };
    let manifest = map(MANIFEST_FILE)?;
    let [exports, read, names, items, links, meta, expansions, sidecar] = SECTION_FILES.map(map);
    let (exports, read, names, items) = (exports?, read?, names?, items?);
    let (links, meta, expansions) = (links?, meta?, expansions?);
    let stage_names_exp = match sidecar {
        Ok(mapping) => Some(mapping),
        Err(SnapshotError::Read(_, ref error)) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => return Err(error),
    };
    // Verify exactly the mappings retained by the reader, before decoding any section.
    let expected = snapshot_manifest(sysroot_dir, key, [
        Some(exports.bytes()), Some(read.bytes()), Some(names.bytes()), Some(items.bytes()),
        Some(links.bytes()), Some(meta.bytes()), Some(expansions.bytes()),
        stage_names_exp.as_ref().map(Mapping::bytes),
    ]);
    if manifest.bytes() != expected.as_slice() {
        for (i, name) in SECTION_FILES.iter().enumerate() {
            let at = 8 + 32 * i;
            if manifest.bytes().get(at..at + 32) != expected.get(at..at + 32) {
                return Err(SnapshotError::Digest(*name));
            }
        }
        return Err(SnapshotError::Digest(MANIFEST_FILE));
    }
    validate_expansions_v2(expansions.bytes()).map_err(SnapshotError::Invalid)?;
    if !matches!(VerifiedExports::check_header(exports.bytes()), Ok(v) if v.key() == key) {
        return Err(SnapshotError::Invalid("exports.bin"));
    }
    if !matches!(names_record::Verified::check_header(names.bytes()), Ok(v) if v.key() == key) {
        return Err(SnapshotError::Invalid("names.bin"));
    }
    if !matches!(VerifiedItems::check_header(items.bytes()), Ok(v) if v.key() == key) {
        return Err(SnapshotError::Invalid("items.bin"));
    }
    let (unresolved, handed_deps) =
        decode_sysroot_meta(meta.bytes()).ok_or(SnapshotError::Invalid("meta.bin"))?;
    Ok(SharedSysrootCrate {
        key,
        exports,
        read,
        names,
        items,
        links,
        expansions: SharedExpansions::ReadyV2(expansions),
        stage_names_exp,
        handed_deps,
        unresolved,
    })
}

fn publish_sysroot_crate_to_disk(
    sysroot_dir: &Path,
    entry: &SharedSysrootCrate,
    alloc: Alloc<'_>,
) -> Result<(), std::string::String> {
    let expansions = entry.expansions_v2()
        .ok_or_else(|| std::string::String::from("cannot decode native sysroot expansions"))?;
    validate_expansions_v2(expansions).map_err(std::string::String::from)?;
    if entry.exports.bytes().is_empty() || entry.names.bytes().is_empty() || entry.items.bytes().is_empty() {
        return Err(std::string::String::from("empty native sysroot exports, names or items"));
    }
    let key_hex_buf = hex_bytes_buf(&entry.key.0.0);
    let key_hex = core::str::from_utf8(&key_hex_buf).map_err(|error| std::format!("invalid native sysroot key encoding: {error}"))?;
    let meta = encode_sysroot_meta(entry.unresolved, &entry.handed_deps, alloc)?;
    let final_dir = sysroot_dir.join(key_hex);
    if final_dir.try_exists().map_err(|e| std::format!("inspect {}: {e}", final_dir.display()))? {
        return read_snapshot(sysroot_dir, &final_dir, entry.key)
            .map(|_| ())
            .map_err(|e| std::format!("existing snapshot {}: {e}", final_dir.display()));
    }
    std::fs::create_dir_all(sysroot_dir)
        .map_err(|e| std::format!("create {}: {e}", sysroot_dir.display()))?;
    let stage_root = sysroot_dir.parent().unwrap_or(sysroot_dir).join(".stage");
    std::fs::create_dir_all(&stage_root)
        .map_err(|e| std::format!("create {}: {e}", stage_root.display()))?;
    let stage = loop {
        let seq = next_sysroot_stage_seq();
        let path = stage_root.join(std::format!("{key_hex}.{}.{seq}", std::process::id()));
        match std::fs::create_dir(&path) {
            Ok(()) => break path,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(std::format!("create {}: {e}", path.display())),
        }
    };
    let sections = [
        Some(entry.exports.bytes()), Some(entry.read.bytes()), Some(entry.names.bytes()),
        Some(entry.items.bytes()), Some(entry.links.bytes()), Some(meta.as_slice()),
        Some(expansions), entry.stage_names_exp.as_ref().map(Mapping::bytes),
    ];
    let manifest = snapshot_manifest(sysroot_dir, entry.key, sections);
    for (name, bytes) in SECTION_FILES.into_iter().zip(sections)
        .chain(core::iter::once((MANIFEST_FILE, Some(manifest.as_slice()))))
    {
        if let Some(bytes) = bytes {
            if let Err(error) = std::fs::write(stage.join(name), bytes) {
                std::fs::remove_dir_all(&stage)
                    .map_err(|e| std::format!("write {name}: {error}, cleanup {}: {e}", stage.display()))?;
                return Err(std::format!("write {name}: {error}"));
            }
        }
    }
    if let Err(error) = std::fs::rename(&stage, &final_dir) {
        std::fs::remove_dir_all(&stage)
            .map_err(|e| std::format!("publish {}: {error}, cleanup {}: {e}", final_dir.display(), stage.display()))?;
        // A competing writer wins only if its snapshot is complete and valid.
        read_snapshot(sysroot_dir, &final_dir, entry.key)
            .map_err(|e| std::format!("publish {}: {error}, destination: {e}", final_dir.display()))?;
    }
    Ok(())
}

// ============================================================================
// Parallel Host Sysroot DAG Resolver (Zero User Crates, Exact `Stage::Names` Semantics)
// ============================================================================

std::thread_local! {
    static SYSROOT_CALL_SCRATCH: RefCell<Option<Frame>> = const { RefCell::new(None) };
    static SYSROOT_SOLVE_SCRATCH: RefCell<Option<Frame>> = const { RefCell::new(None) };
    static SYSROOT_SCRATCH_DEPTH: Cell<usize> = const { Cell::new(0) };
}

struct SysrootScratchGuard;

impl SysrootScratchGuard {
    fn enter() -> Self {
        SYSROOT_SCRATCH_DEPTH.with(|d| d.set(d.get().saturating_add(1)));
        Self
    }
}

impl Drop for SysrootScratchGuard {
    fn drop(&mut self) {
        let left = SYSROOT_SCRATCH_DEPTH.with(|d| {
            let next = d.get().saturating_sub(1);
            d.set(next);
            next
        });
        if left == 0 {
            for slot in [&SYSROOT_CALL_SCRATCH, &SYSROOT_SOLVE_SCRATCH] {
                if let Some(mut frame) = slot.with(|s| s.try_borrow_mut().ok().and_then(|mut g| g.take())) {
                    frame.reset();
                    if frame.committed() > 0 {
                        frame.trim(0);
                    }
                }
            }
        }
    }
}

/// Thread-safe [`Par`] implementation for parallel host-sysroot DAG resolution: parallelizes both
/// `outline_files` and macro-expansion `map` waves across `cx.scope()` with thread-local scratch
/// frames reclaimed on scope exit (zero `unsafe`, Rule 11 & Rule 70).
struct SysrootPar<'c> {
    cx: &'c Cx,
    workers: core::num::NonZeroU32,
    shared: SharedAlloc<'static>,
    failure: BlazeLock<Option<std::string::String>>,
}

impl SysrootPar<'_> {
    // Scratch hooks are infallible. Record a refused frame for the solve boundary
    // and let the caller own the work until the failed solve can return its error.
    fn scratch(
        &self,
        key: &'static std::thread::LocalKey<RefCell<Option<Frame>>>,
        reserve: impl FnOnce() -> Result<Frame, blaze_mem::MemError>,
        keep: usize,
        work: impl FnOnce(&Frame),
    ) -> Scratch {
        let used = key.with(|slot| -> Result<(), blaze_mem::MemError> {
            let Ok(mut slot) = slot.try_borrow_mut() else {
                let frame = reserve()?;
                work(&frame);
                return Ok(());
            };
            let frame = match *slot {
                Some(ref mut frame) => frame,
                None => slot.insert(reserve()?),
            };
            work(frame);
            frame.reset();
            if frame.committed() > keep {
                frame.trim(keep);
            }
            Ok(())
        });
        match used {
            Ok(()) => Scratch::Reset,
            Err(error) => {
                self.failure.lock().get_or_insert_with(|| std::format!("reserve native sysroot scratch: {error}"));
                Scratch::Kept
            }
        }
    }
}

impl Par for SysrootPar<'_> {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut blaze_scope::GuardedVec<'_, T>) {
        let par_workers = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if par_workers <= 1 || n < 4 {
            out.reserve(n);
            for i in 0..n {
                out.push(f(i));
            }
            return;
        }
        let mut slots: OwnVec<UnsafeCell<Option<T>>, SharedAlloc<'static>> =
            OwnVec::with_capacity_in(n, self.shared);
        slots.resize_with(n, || UnsafeCell::new(None));
        let next = AtomicUsize::new(0);
        let denom = par_workers.saturating_mul(4).max(1);
        let stride = if n >= par_workers.saturating_mul(8) { (n / denom).clamp(1, 16) } else { 1 };
        let work = ParMapWork::new(&f, slots.as_slice(), &next, stride);
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let helpers = par_workers.saturating_sub(1).min(n.saturating_sub(1));
        let mut jobs = OwnVec::with_capacity_in(helpers, self.shared);
        for _ in 0..helpers {
            jobs.push(scope.may_overlap(
                "native sysroot: parallel map",
                64 << 10,
                move |_| {
                    let _guard = SysrootScratchGuard::enter();
                    work.drain();
                    Ok::<_, core::convert::Infallible>(())
                },
            ));
        }
        {
            let _guard = SysrootScratchGuard::enter();
            work.drain();
        }
        let mut failed = None;
        for job in jobs {
            if let Err(why) = job.join(self.cx) {
                failed.get_or_insert(why);
            }
        }
        if let Err(why) = scope.join(self.cx) {
            failed.get_or_insert(why);
        }
        if let Some(why) = failed {
            self.failure.lock().get_or_insert_with(|| std::format!("parallel map of {n} items failed: {why}"));
        }
        out.reserve(n);
        for (idx, slot) in slots.into_iter().enumerate() {
            match slot.into_inner() {
                Some(v) => out.push(v),
                // Par::map requires one T per input and gives no failure channel. A worker
                // that unwound mid-call cannot be replayed or replaced with an invented T.
                None => {
                    let failure = self.failure.lock().take();
                    panic!("native sysroot: parallel map item {idx} missing after join: {failure:?}");
                }
            }
        }
    }

    fn outline_files<'a>(
        &self,
        krate: &'a str,
        files: &[(&'a str, &'a str)],
        edition: blaze_surface::Edition,
        defaults: blaze_zir::Extensions,
        alloc: Alloc<'a>,
        out: &mut blaze_scope::GuardedVec<'a, blaze_zir::file_items::Outline<'a>>,
    ) -> Result<(), blaze_scope::resolve::NamesError<'a>> {
        let par_workers = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if files.len() < 2 || par_workers <= 1 {
            for &(path, text) in files {
                let file_defaults = edition::default_extensions_for_path(path, defaults);
                out.push(blaze_zir::file_items::outline_with_defaults(
                    text,
                    edition,
                    blaze_zir::Bodies::Skipped,
                    file_defaults,
                    alloc,
                ));
            }
            return Ok(());
        }
        let n = files.len();
        let heap = self.shared;
        let next = AtomicUsize::new(0);
        let next_ref = &next;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let helpers = par_workers.saturating_sub(1).min(n.saturating_sub(1));
        let mut jobs = OwnVec::with_capacity_in(helpers, alloc);
        for _ in 0..helpers {
            jobs.push(scope.may_overlap(
                "native sysroot: outline module file",
                64 << 10,
                move |_| {
                    let mut local: OwnVec<(usize, SharedOutline<'static>), SharedAlloc<'static>> =
                        OwnVec::new_in(heap);
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        let Some(&(path, text)) = files.get(idx) else {
                            break;
                        };
                        let file_defaults = edition::default_extensions_for_path(path, defaults);
                        local.push((idx, SharedOutline::parse_with_defaults(text, edition, file_defaults, heap)));
                    }
                    Ok::<_, core::convert::Infallible>(local)
                },
            ));
        }
        let mut slots: OwnVec<Option<SharedOutline<'static>>, SharedAlloc<'static>> =
            OwnVec::with_capacity_in(n, heap);
        slots.resize_with(n, || None);
        loop {
            let idx = next_ref.fetch_add(1, Ordering::Relaxed);
            let Some(&(path, text)) = files.get(idx) else {
                break;
            };
            let file_defaults = edition::default_extensions_for_path(path, defaults);
            if let Some(slot) = slots.get_mut(idx) {
                *slot = Some(SharedOutline::parse_with_defaults(text, edition, file_defaults, heap));
            }
        }
        let mut failed = None;
        for job in jobs {
            match job.join(self.cx) {
                Ok(local) => {
                    for (idx, parsed) in local {
                        if let Some(slot) = slots.get_mut(idx) {
                            *slot = Some(parsed);
                        }
                    }
                }
                Err(why) => {
                    failed.get_or_insert(why);
                }
            }
        }
        if let Err(why) = scope.join(self.cx) {
            failed.get_or_insert(why);
        }
        if let Some(why) = failed {
            let words = blaze_own::format_in!(self.shared, "{why}");
            return Err(blaze_scope::resolve::NamesError::OutlineWorker {
                krate,
                path: krate,
                why: blaze_own::Box::leak_static(words.into_boxed_str()),
            });
        }
        out.reserve(n);
        for (idx, slot) in slots.into_iter().enumerate() {
            let parsed = match slot {
                Some(file) => file,
                None => return Err(blaze_scope::resolve::NamesError::OutlineWorker {
                    krate,
                    path: files.get(idx).map_or(krate, |(path, _)| *path),
                    why: "native sysroot outline worker returned no result",
                }),
            };
            out.push(parsed.into_frame(alloc));
        }
        Ok(())
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> Scratch {
        self.scratch(&SYSROOT_CALL_SCRATCH, || Frame::with_reserve(SYSROOT_CALL_SCRATCH_RESERVE, Tag::Expand),
            SYSROOT_CALL_SCRATCH_KEEP, |frame| work(Erased::new(frame).arena()))
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
        self.scratch(&SYSROOT_SOLVE_SCRATCH, || Frame::new(Tag::Nameres), 0,
            |frame| work(Erased::new(frame).handle()))
    }

    fn track_by_place(&self) -> bool {
        false
    }
}

/// Immutable, `Sync` `SourceTexts` for one host toolchain crate backed by its verified `PackView`
/// and a thread-safe `Bump` (zero `RefCell` / zero disk I/O).
struct SysrootCrateSources<'a> {
    pack: PackView<'a>,
    prefix: &'a str,
    env: Option<CrateEnv<'a>>,
    bump: Bump<'a>,
}

impl<'a> SourceTexts<'a> for SysrootCrateSources<'a> {
    fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
        let rel = path.strip_prefix(self.prefix)?;
        let entry = self.pack.find_entry(rel)?;
        let bytes: &'a [u8] = match entry.read_in(self.bump).ok()? {
            FileBytes::Borrowed(b) => b,
            FileBytes::Owned(b) => self.bump.alloc_slice_copy(b.as_slice()),
        };
        core::str::from_utf8(bytes).ok()
    }

    fn read_data(&self, _krate: usize, _from: &str, path: &str) -> Option<&'a [u8]> {
        let rel = path.strip_prefix(self.prefix)?;
        let entry = self.pack.find_entry(rel)?;
        match entry.read_in(self.bump).ok()? {
            FileBytes::Borrowed(b) => Some(b),
            FileBytes::Owned(b) => Some(self.bump.alloc_slice_copy(b.as_slice())),
        }
    }

    fn crate_env(&self, _krate: usize) -> Option<&CrateEnv<'a>> {
        self.env.as_ref()
    }
}

fn count_non_member_unresolved(names: &blaze_scope::resolve::CrateNames<'_>) -> Result<u32, &'static str> {
    let mut count = u32::try_from(names.notes.len()).map_err(|_| "host sysroot note count exceeds u32")?;
    for r in names.done.values() {
        for error in r.scope.as_ref().errors.iter() {
            if matches!(error, ScopeError::Import { .. } | ScopeError::Macro { .. }) {
                count = count.checked_add(1).ok_or("host sysroot unresolved count exceeds u32")?;
            }
        }
    }
    Ok(count)
}

#[expect(clippy::too_many_arguments, reason = "single host-sysroot crate solve with explicit inputs and shared prepares")]
fn resolve_one_sysroot_crate<'tc>(
    cx: &Cx,
    tc_crates: &[ToolchainCrate<'tc>],
    tc_packs: &[PackView<'_>],
    all_sysroot: [Option<usize>; 5],
    at: usize,
    done_exports: &[(CrateItemKey, Mapping)],
    shared_prepares: &SharedPrepares<bstd::mem::SharedBump>,
    per_crate_workers: core::num::NonZeroU32,
    shared: SharedAlloc<'static>,
) -> Result<SharedSysrootCrate, std::string::String> {
    let tc = tc_crates.get(at).ok_or_else(|| std::format!("invalid sysroot crate index {at}"))?;
    let frame = Frame::with_reserve(SYSROOT_CRATE_FRAME_RESERVE, Tag::Nameres)
        .map_err(|e| std::format!("reserve sysroot frame for `{}`: {e:?}", tc.name))?;
    let par_workers = usize::try_from(per_crate_workers.get().min(cx.workers())).unwrap_or(1);
    let par_arena = if par_workers > 1 {
        let opts = blaze_mem::ChildOpts {
            name: "native sysroot: parallel crate arena",
            share: blaze_mem::bound::Share::Fraction { num: 1, den: 2 },
        };
        Some(
            frame
                .shared_child(opts, Tag::Nameres, shared)
                .map_err(|e| std::format!("reserve sysroot parallel arena for `{}`: {e:?}", tc.name))?,
        )
    } else {
        None
    };
    let parallel_bump = par_arena.as_ref().map(|child| Bump::of(child.bump()));
    let effective_workers = if parallel_bump.is_some() { par_workers } else { 1 };
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let read_bump = parallel_bump.unwrap_or(bump);

    // Local dependency order matches `Stage::Names` (`engine_names.rs` + `sysroot_given(true, ...)`).
    let mut local_globals = with alloc = alloc {
        crate::guarded::Scratch::with_capacity(tc.deps.len() + 4)
    };
    let mut positions = blaze_own::BTreeMap::new_in(bump);
    let mut place = |g: usize| -> usize {
        if let Some(&p) = positions.get(&g) {
            return p;
        }
        let p = local_globals.len();
        let _previous = positions.insert(g, p);
        with alloc = alloc { local_globals.push(g); }
        p
    };
    let mut own_deps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::with_capacity_in(tc.deps.len(), bump);
    for &(alias, dep_g) in tc.deps {
        own_deps.push((alias, place(dep_g)));
    }
    let own_deps_slice: &[(&str, usize)] = own_deps.into_bump_slice();

    let given = crate::names::sysroot_given(true, at, all_sysroot, tc.deps);
    let mut sys_ids = [None; 5];
    for ((slot, id), give) in sys_ids.iter_mut().zip(all_sysroot).zip(given) {
        if let Some(id) = id {
            if give {
                *slot = Some(CrateId(u32::try_from(place(id)).map_err(|_| "sysroot dependency index exceeds u32")?));
            } else if id == at {
                // Updated below once final `local_globals.len()` is known.
                *slot = Some(CrateId(u32::MAX));
            }
        }
    }

    let facts = EnvFacts {
        crate_name: tc.name,
        package: None,
        bin: None,
        seen: SeenRoot::Package,
        read_folder: tc.shown_from,
        build_script: false,
        script: None,
        test_or_bench: false,
        bin_exes: BinNames::NONE,
        meta: None,
    };
    let env = Some(CrateEnv::of(facts, alloc).map_err(|e| std::format!("host sysroot crate environment: {e}"))?);
    let sources = SysrootCrateSources {
        pack: *tc_packs.get(at).ok_or_else(|| std::format!("missing pack for host sysroot crate {}", tc.name))?,
        prefix: tc.shown_from,
        env,
        bump: read_bump,
    };
    let par = SysrootPar {
        cx, workers: per_crate_workers, shared,
        failure: BlazeLock::new("native_sysroot.solve_failure", None),
    };
    let resolve_opts =
        ResolveOpts { write_inner: false, parallel_bump, par_workers: effective_workers };

    let mut tries = 0usize;
    let max_tries = tc_crates.len().saturating_add(1);
    let mut globals_by_key = blaze_own::BTreeMap::new_in(bump);
    let (done, handed_deps) = loop {
        tries += 1;
        let me = u32::try_from(local_globals.len()).map_err(|_| "sysroot crate index exceeds u32")?;
        let resolve_slot = |idx: usize| -> Option<CrateId> {
            match (sys_ids[idx], all_sysroot[idx]) {
                (_, Some(id)) if id == at => Some(CrateId(me)),
                (other, _) => other,
            }
        };
        let local_sysroot = Sysroot {
            core: resolve_slot(0),
            alloc: resolve_slot(1),
            std: resolve_slot(2),
            proc_macro: resolve_slot(3),
            bstd: resolve_slot(4),
        };
        let mut verified_deps = with alloc = alloc {
            crate::guarded::Scratch::with_capacity(local_globals.len())
        };
        let mut handed_vec: std::vec::Vec<(CrateItemKey, ContentId)> =
            std::vec::Vec::with_capacity(local_globals.len());
        for &g in local_globals.iter() {
            let dependency = tc_crates.get(g).ok_or_else(|| std::format!("sysroot {} dependency index {g} out of range", tc.name))?;
            let (dep_key, dep_exports) = done_exports.get(g).ok_or_else(|| std::format!("missing export slot for sysroot crate {}", dependency.name))?;
            if dep_exports.bytes().is_empty() {
                return Err(std::format!(
                    "host sysroot `{}` requested unresolved dependency `{}`",
                    tc.name,
                    dependency.name
                ));
            }
            let proof = VerifiedExports::check_header(dep_exports.bytes()).map_err(|e| {
                std::format!(
                    "host sysroot `{}` dependency `{}` exports header invalid: {e:?}",
                    tc.name,
                    dependency.name
                )
            })?;
            with alloc = alloc { verified_deps.push(proof); }
            handed_vec.push((*dep_key, ContentId::of(EXPORTS_DOMAIN, dep_exports.bytes())));
        }
        let local_input = CrateInput {
            name: tc.name,
            key: tc.key,
            edition: tc.edition,
            implicit: tc.implicit,
            root: tc.root,
            shown_from: tc.shown_from,
            features: tc.features,
            deps: own_deps_slice,
            cfg: tc.cfg,
            script: None,
        };
        let resolved = crate::work::unwinding_msg(|| resolve_crate_verified_with(
            &local_input,
            verified_deps.as_slice(),
            local_sysroot,
            &sources,
            at,
            &par,
            shared_prepares.prepares(),
            resolve_opts,
            bump,
        ), shared).map_err(|why| std::format!("host sysroot crate {}: {}", tc.name, why.as_str()))?;
        if let Some(why) = par.failure.lock().take() {
            return Err(std::format!("resolving host sysroot crate {}: {why}", tc.name));
        }
        match resolved {
            Ok(done) => {
                handed_vec.sort_unstable();
                handed_vec.dedup();
                break (done, handed_vec);
            }
            Err(blaze_scope::crate_scope::CrateScopeError::Need(keys)) if tries <= max_tries => {
                if globals_by_key.is_empty() {
                    for (index, krate) in tc_crates.iter().enumerate() {
                        globals_by_key.entry(krate.key).or_insert(index);
                    }
                }
                for needed_key in keys.iter() {
                    let Some(&g) = globals_by_key.get(needed_key) else {
                        return Err(std::format!(
                            "host sysroot `{}` needed unknown crate key {needed_key:?}",
                            tc.name
                        ));
                    };
                    if !positions.contains_key(&g) {
                        let _previous = positions.insert(g, local_globals.len());
                        with alloc = alloc { local_globals.push(g); }
                    }
                }
            }
            Err(err) => {
                return Err(std::format!("resolving host sysroot crate `{}`: {err:?}", tc.name));
            }
        }
    };

    let exports = Mapping::copy(&done.record);
    let read_bytes = blaze_scope::asked::encode_handed(tc.key, &handed_deps, alloc);
    let read = Mapping::copy(read_bytes.as_slice());

    let names_bytes = names_record::encode(erased.arena(), done.names)
        .map_err(|e| std::format!("names_record encode for host sysroot `{}`: {e:?}", tc.name))?;
    let names = Mapping::copy(&names_bytes);

    // `include_grain = false`: matches `Stage::Names` byte-for-byte and skips ~130k grain hashes.
    let items_bytes = items_record::encode_for(done.names, false, alloc)
        .map_err(|e| std::format!("items_record encode for host sysroot `{}`: {e:?}", tc.name))?;
    let items = Mapping::copy(&items_bytes);

    let links_buf = blaze_ladder::native_links::scope_table(done.names, bump)
        .map_err(|e| std::format!("link table encode for host sysroot `{}`: {e:?}", tc.name))?;
    let links = Mapping::copy(links_buf.as_slice());

    let exp_v2 = with alloc = alloc {
        let mut e_map = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
        let mut o_map = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
        for (call, e) in done.names.expansions.iter() {
            if let Some(m) = e.made.as_ref() {
                e_map.0.insert(*call, m.text);
                let orig: &[u8] = match &m.origins {
                    Ok(b) => b,
                    Err(_) => &[],
                };
                o_map.0.insert(*call, orig);
            }
        }
        encode_expansions_v2(&e_map.0, &o_map.0).ok_or_else(|| std::format!("host sysroot expansion offsets exceed u32 for {}", tc.name))?
    };
    let expansions = SharedExpansions::ReadyV2(Mapping::copy(exp_v2.as_slice()));
    let unresolved = count_non_member_unresolved(done.names)?;

    Ok(SharedSysrootCrate {
        key: tc.key,
        exports,
        read,
        names,
        items,
        links,
        expansions,
        stage_names_exp: None,
        handed_deps: Arc::from(handed_deps),
        unresolved,
    })
}

struct DagQueue {
    blocked: std::vec::Vec<u32>,
    ready: std::vec::Vec<usize>,
    results: std::vec::Vec<Option<SharedSysrootCrate>>,
    exports: std::vec::Vec<Option<(CrateItemKey, Mapping)>>,
    in_flight: usize,
    left: usize,
    failed: Option<std::string::String>,
}

fn resolve_missing_sysroot_crates<'tc>(
    cx: &Cx,
    clock: &bstd::clock::Clock,
    sysroot_dir: &Path,
    tc: &Toolchain<'tc, ShelfFile>,
    entries: std::vec::Vec<Option<SharedSysrootCrate>>,
    shared: SharedAlloc<'static>,
) -> Result<std::vec::Vec<SharedSysrootCrate>, std::string::String> {
    let tc_crates = tc.crates();
    let n = tc_crates.len();
    if entries.len() != n {
        return Err(std::format!("expected {n} host sysroot entries, got {}", entries.len()));
    }
    let mut tc_packs: std::vec::Vec<PackView<'_>> = std::vec::Vec::with_capacity(n);
    for c in tc_crates {
        let pack = PackView::open_verified(tc.pack(c))
            .map_err(|_| std::format!("invalid host toolchain pack `{}`", c.name))?;
        tc_packs.push(pack);
    }

    let all_sysroot = [tc.core(), tc.alloc(), tc.std(), tc.proc_macro(), tc.bstd()];
    let mut dependents: std::vec::Vec<std::vec::Vec<usize>> = std::vec![std::vec::Vec::new(); n];
    let mut blocked: std::vec::Vec<u32> = std::vec![0; n];
    for (at, c) in tc_crates.iter().enumerate() {
        let mut seen_deps: std::vec::Vec<usize> = c.deps.iter().map(|&(_, d)| d).collect();
        let given = crate::names::sysroot_given(true, at, all_sysroot, c.deps);
        for (id, give) in all_sysroot.into_iter().zip(given) {
            if let Some(id) = id.filter(|_| give) {
                seen_deps.push(id);
            }
        }
        seen_deps.sort_unstable();
        seen_deps.dedup();
        for d in seen_deps {
            if d != at {
                dependents.get_mut(d).ok_or_else(|| std::format!("sysroot {} dependency index {d} out of range", c.name))?.push(at);
                blocked[at] = blocked[at].checked_add(1).ok_or("sysroot dependency count exceeds u32")?;
            }
        }
    }

    // Pre-populate already-cached crates (from `HostSysrootBridge` or disk) and unblock dependents.
    let mut exports: std::vec::Vec<Option<(CrateItemKey, Mapping)>> = std::vec![None; n];
    let mut left = n;
    for at in 0..n {
        if let Some(entry) = entries[at].as_ref() {
            exports[at] = Some((entry.key, entry.exports.clone()));
            left = left.saturating_sub(1);
            for &dep_of in &dependents[at] {
                blocked[dep_of] = blocked[dep_of].saturating_sub(1);
            }
        }
    }
    if left == 0 {
        return entries
            .into_iter()
            .enumerate()
            .map(|(i, e)| {
                e.ok_or_else(|| std::format!("missing pre-cached sysroot crate {}", tc_crates[i].name))
            })
            .collect();
    }

    let ready: std::vec::Vec<usize> = (0..n)
        .filter(|&at| entries[at].is_none() && blocked[at] == 0)
        .collect();

    let prepares_bump = bstd::mem::SharedBump::new(SYSROOT_PREPARES_RESERVE, Tag::Expand)
        .map_err(|e| std::format!("reserve host sysroot prepares arena: {e:?}"))?;
    let shared_prepares = SharedPrepares::new(prepares_bump, shared);

    let queue = BlazeLock::new(
        "native_sysroot.dag_queue",
        DagQueue {
            blocked,
            ready,
            results: entries,
            exports,
            in_flight: 0,
            left,
            failed: None,
        },
    );
    let woken = BlazeSignal::new("native_sysroot.dag_queue.woken");

    let total_workers = usize::try_from(cx.workers()).unwrap_or(1).max(1);
    let dag_workers = total_workers.min(left).max(1);
    let per_crate_u32 = u32::try_from((total_workers / dag_workers.min(4)).max(1)).unwrap_or(1);
    let per_crate_workers =
        core::num::NonZeroU32::new(per_crate_u32).unwrap_or(core::num::NonZeroU32::MIN);

    let run_worker = |worker_cx: &Cx| {
        let _scratch_guard = SysrootScratchGuard::enter();
        loop {
            let (at, snapshot_exports) = {
                let mut q = queue.lock();
                let should_wait =
                    |q: &mut DagQueue| q.failed.is_none() && q.left > 0 && q.ready.is_empty() && q.in_flight > 0;
                let timed_out = woken.wait_while_for(&mut q, should_wait, SYSROOT_DAG_WAIT);
                if q.failed.is_some() || q.left == 0 {
                    return;
                }
                if timed_out && q.ready.is_empty() {
                    q.failed = Some(std::format!(
                        "timed out after {}s waiting on host sysroot DAG dependencies",
                        SYSROOT_DAG_WAIT.as_secs()
                    ));
                    woken.notify_all();
                    return;
                }
                let Some(at) = q.ready.pop() else {
                    q.failed = Some(std::string::String::from(
                        "host sysroot DAG stalled with unresolved crates and zero ready work",
                    ));
                    woken.notify_all();
                    return;
                };
                q.in_flight += 1;
                // Cheap refcount clones of upstream `Mapping`s so the lock is dropped before solve.
                let mut snap: std::vec::Vec<(CrateItemKey, Mapping)> = std::vec::Vec::with_capacity(n);
                for (i, slot) in q.exports.iter().enumerate() {
                    if let Some((k, m)) = slot {
                        snap.push((*k, m.clone()));
                    } else {
                        snap.push((tc_crates[i].key, Mapping::copy(&[])));
                    }
                }
                (at, snap)
            };

            // Coalesce with `Stage::Names` (or disk cache) via `HostSysrootBridge`'s per-crate
            // singleflight so `core` (and every other sysroot crate) is NEVER double-resolved
            // between `Stage::Names` and `resolve_or_load_host_sysroot` (Rule 18, Rule 30).
            let (outcome, lead) = match bridge_claim_or_wait(
                worker_cx,
                clock,
                tc_crates[at].key,
                Some(sysroot_dir),
                false,
            ) {
                CrateClaim::Ready(entry) if entry.expansions_v2().is_some() => (Ok(entry), None),
                CrateClaim::Ready(_) => (
                    resolve_one_sysroot_crate(
                        worker_cx,
                        tc_crates,
                        &tc_packs,
                        all_sysroot,
                        at,
                        &snapshot_exports,
                        &shared_prepares,
                        per_crate_workers,
                        shared,
                    ),
                    None,
                ),
                CrateClaim::Leader(lead) => (
                    resolve_one_sysroot_crate(
                        worker_cx,
                        tc_crates,
                        &tc_packs,
                        all_sysroot,
                        at,
                        &snapshot_exports,
                        &shared_prepares,
                        per_crate_workers,
                        shared,
                    ),
                    Some(lead),
                ),
                CrateClaim::Bypass => (
                    resolve_one_sysroot_crate(
                        worker_cx,
                        tc_crates,
                        &tc_packs,
                        all_sysroot,
                        at,
                        &snapshot_exports,
                        &shared_prepares,
                        per_crate_workers,
                        shared,
                    ),
                    None,
                ),
            };

            match (&outcome, lead) {
                (Ok(entry), leader) => {
                    match leader {
                        Some(lead) => lead.finish(Some(entry.clone())),
                        None => bridge_insert(entry.clone()),
                    }
                    if let Ok(meta_frame) = Frame::with_reserve(256 << 10, Tag::Other) {
                        let meta_erased = Erased::new(&meta_frame);
                        if let Err(error) = publish_sysroot_crate_to_disk(sysroot_dir, entry, meta_erased.handle()) {
                            std::eprintln!("blaze: publish native sysroot {}: {error}", sysroot_dir.display());
                        }
                    }
                }
                (Err(_), Some(lead)) => {
                    lead.finish(None);
                }
                (Err(_), None) => {}
            }

            {
                let mut q = queue.lock();
                q.in_flight = q.in_flight.saturating_sub(1);
                match outcome {
                    Ok(entry) => {
                        q.exports[at] = Some((entry.key, entry.exports.clone()));
                        q.results[at] = Some(entry);
                        q.left = q.left.saturating_sub(1);
                        for &dep_of in &dependents[at] {
                            q.blocked[dep_of] = q.blocked[dep_of].saturating_sub(1);
                            if q.blocked[dep_of] == 0 && q.results[dep_of].is_none() {
                                q.ready.push(dep_of);
                            }
                        }
                    }
                    Err(msg) => {
                        if q.failed.is_none() {
                            q.failed = Some(msg);
                        }
                    }
                }
                woken.notify_all();
            }
        }
    };

    if dag_workers <= 1 {
        run_worker(cx);
    } else {
        let scope = cx.scope();
        let helpers = dag_workers.saturating_sub(1);
        let mut handles = OwnVec::with_capacity_in(helpers, shared);
        for _ in 0..helpers {
            handles.push(scope.may_overlap(
                "native sysroot: resolve worker",
                2 << 20,
                |worker_cx: &Cx| -> Result<(), core::convert::Infallible> {
                    run_worker(worker_cx);
                    Ok(())
                },
            ));
        }
        run_worker(cx);
        let mut failed = None;
        for h in handles {
            if let Err(why) = h.join(cx) {
                failed.get_or_insert(why);
            }
        }
        if let Err(why) = scope.join(cx) {
            failed.get_or_insert(why);
        }
        if let Some(why) = failed {
            return Err(std::format!("host sysroot DAG worker failed: {why}"));
        }
    }

    let q = queue.into_inner();
    if let Some(err) = q.failed {
        return Err(err);
    }
    q.results
        .into_iter()
        .enumerate()
        .map(|(i, slot)| {
            slot.ok_or_else(|| {
                std::format!("host sysroot crate `{}` missing after DAG resolve", tc_crates[i].name)
            })
        })
        .collect()
}

// ============================================================================
// Public Entry Points for `native_module_compile.rs`
// ============================================================================

/// Opens the pinned host toolchain via [`blaze_world::toolchain::Toolchain::open_without_std_backtrace`]
/// (Rule 30: `core`/`alloc`/etc. keep the exact same `CrateItemKey`, `edition`, `implicit`, `cfg`,
/// and `deps` as `Stage::Names` while `std` omits its optional DWARF `backtrace` symbolizer so
/// host proc-macro `.dylib`s and `build.rs` executables — which carry zero DWARF info — do not
/// compile `gimli`/`object`/`addr2line`/`miniz_oxide`).
pub(crate) fn open_host_toolchain<'tc>(
    store: &Path,
    tc_id: ToolchainId,
    host_triple: &'tc str,
    needs_bstd: bool,
    bump: Bump<'tc>,
) -> Result<Toolchain<'tc, ShelfFile>, std::string::String> {
    let shelf_path = store.join("toolchain");
    let mut shelf = DirShelf::new(shelf_path.to_string_lossy().into_owned());
    let needs = Needs { std: true, bstd: needs_bstd, proc_macro: true, test: false };
    Toolchain::open_without_std_backtrace(&mut shelf, tc_id, host_triple, needs, bump)
        .map_err(|e| std::format!("open host toolchain {tc_id} for `{host_triple}`: {e}"))
}

fn load_host_target_cfg(
    store: &Path,
    tc_id: ToolchainId,
    host_triple: &str,
    shared: SharedAlloc<'static>,
) -> Result<
    OwnArc<
        [(
            blaze_own::String<SharedAlloc<'static>>,
            Option<blaze_own::String<SharedAlloc<'static>>>,
        )],
        SharedAlloc<'static>,
    >,
    std::string::String,
> {
    let shelf_path = store.join("toolchain");
    let mut shelf = DirShelf::new(shelf_path.to_string_lossy().into_owned());
    let manifest_file = blaze_toolchain::shelf::open_manifest(&mut shelf, tc_id)
        .map_err(|e| std::format!("open toolchain manifest {tc_id}: {e}"))?;
    let tc_view = ToolchainView::open(manifest_file.as_ref(), tc_id)
        .map_err(|e| std::format!("invalid toolchain manifest {tc_id}: {e}"))?;
    let mut atoms: std::vec::Vec<(
        blaze_own::String<SharedAlloc<'static>>,
        Option<blaze_own::String<SharedAlloc<'static>>>,
    )> = blaze_toolchain::target_cfg(&tc_view, host_triple)
        .ok_or_else(|| std::format!("toolchain {tc_id} has no cfg for `{host_triple}`"))?
        .map(|(n, v)| {
            (
                blaze_own::String::from_str_in(n, shared),
                v.map(|val| blaze_own::String::from_str_in(val, shared)),
            )
        })
        .collect();
    atoms.sort_unstable_by(|a, b| {
        (a.0.as_str(), a.1.as_deref()).cmp(&(b.0.as_str(), b.1.as_deref()))
    });
    atoms.dedup_by(|a, b| a.0.as_str() == b.0.as_str() && a.1.as_deref() == b.1.as_deref());
    Ok(OwnArc::from_slice_in(&atoms, shared))
}

/// Resolves or loads the complete host sysroot DAG once per wave via [`HostSysrootSingleflight`]
/// (zero `SYSROOT_INIT_LOCK`), reusing any crates already resolved by `Stage::Names` or persisted
/// under `<store>/native-sysroot-v1/<dir>/`, and sharing freshly resolved crates back to both
/// concurrent `MacroModule` tasks and `Stage::Names`.
#[expect(clippy::too_many_arguments, reason = "explicit host sysroot resolution capabilities (Rule 75)")]
pub(crate) fn resolve_or_load_host_sysroot<'tc>(
    cx: &Cx,
    clock: &bstd::clock::Clock,
    store: &Path,
    host_triple: &str,
    tc_id: ToolchainId,
    needs_bstd: bool,
    tc: &Toolchain<'tc, ShelfFile>,
    producers: &Producers,
    singleflight: Option<&HostSysrootSingleflight>,
    heap: &'static Heap,
) -> Result<OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>, std::string::String> {
    let shared = heap.shared();
    let dir_key = sysroot_dir_key(host_triple, tc_id, producers);
    let resolve_fn = || -> Result<ResolvedHostSysroot, std::string::String> {
        let _span = cx.span("native compile: resolve_or_load_host_sysroot");
        let name_frame = Frame::new(Tag::Other)
            .map_err(|e| std::format!("reserve sysroot dir name frame: {e:?}"))?;
        let name_erased = Erased::new(&name_frame);
        let dir_name = native_sysroot_dir_name(host_triple, tc_id, producers, name_erased.handle());
        let mut sysroot_dir = store.join("native-sysroot-v1").join(dir_name.as_str());

        let target_cfg = load_host_target_cfg(store, tc_id, host_triple, shared)?;

        // Ensure the active command bridge also knows `sysroot_dir` and all host toolchain keys.
        // If `Stage::Names` or `native_module_compile` already established a `sysroot_dir` on the
        // command bridge, reuse it so probe checking hits the exact same disk cache (Rule 51).
        if let Some(bridge) = active_bridge() {
            let mut guard = bridge.inner.lock();
            if let Some(existing) = guard.sysroot_dir.clone() {
                sysroot_dir = existing;
            } else {
                guard.sysroot_dir = Some(sysroot_dir.clone());
            }
            for c in tc.crates() {
                guard.registered_keys.insert(c.key);
            }
        }

        // Harvest any crates already resolved by `Stage::Names` or persisted on disk.
        let tc_crates = tc.crates();
        let mut initial: std::vec::Vec<Option<SharedSysrootCrate>> =
            std::vec::Vec::with_capacity(tc_crates.len());
        for c in tc_crates {
            if let Some(in_mem) = bridge_get(c.key) {
                if in_mem.expansions_v2().is_some() {
                    initial.push(Some(in_mem));
                    continue;
                }
            }
            if let Some(on_disk) = load_sysroot_crate_from_disk(&sysroot_dir, c.key) {
                bridge_insert(on_disk.clone());
                initial.push(Some(on_disk));
                continue;
            }
            initial.push(None);
        }

        let resolved_vec =
            resolve_missing_sysroot_crates(cx, clock, &sysroot_dir, tc, initial, shared)?;
        let crates = OwnArc::from_slice_in(&resolved_vec, shared);
        Ok(ResolvedHostSysroot { crates, target_cfg })
    };

    match singleflight {
        Some(sf) => sf.get_or_resolve(cx, clock, (dir_key, needs_bstd), resolve_fn),
        None => Ok(OwnArc::new_in(resolve_fn()?, shared)),
    }
}

/// Test-only helper: loads an already-verified `<store>/native-sysroot-v1/<tc_id_16>-*` snapshot
/// matching every `CrateItemKey` in `tc.crates()` (checking every header via
/// `load_sysroot_crate_from_disk`) so unit tests run against the real pinned `core`/`alloc`/`std`
/// in milliseconds without re-resolving 1,500+ stdlib files under unoptimized baseline JIT.
#[cfg(test)]
pub(crate) fn load_verified_sysroot_from_store<'tc>(
    store: &Path,
    host_triple: &str,
    tc_id: ToolchainId,
    tc: &Toolchain<'tc, ShelfFile>,
    heap: &'static Heap,
) -> Option<OwnArc<ResolvedHostSysroot, SharedAlloc<'static>>> {
    let shared = heap.shared();
    let target_cfg = load_host_target_cfg(store, tc_id, host_triple, shared).ok()?;
    let tc_hex_buf = hex_bytes_buf(&tc_id.0);
    let tc_prefix = core::str::from_utf8(&tc_hex_buf[..16]).ok()?;
    let root = store.join("native-sysroot-v1");
    let entries = std::fs::read_dir(&root).ok()?;
    let mut dirs: std::vec::Vec<std::path::PathBuf> = entries
        .flatten()
        .filter_map(|e| {
            let name = e.file_name();
            let s = name.to_str()?;
            if s.starts_with(tc_prefix) && e.file_type().ok()?.is_dir() {
                Some(e.path())
            } else {
                None
            }
        })
        .collect();
    dirs.sort();
    let tc_crates = tc.crates();
    for dir in dirs {
        let mut loaded = std::vec::Vec::with_capacity(tc_crates.len());
        let mut all_ok = true;
        for c in tc_crates {
            if let Some(item) = load_sysroot_crate_from_disk(&dir, c.key) {
                loaded.push(item);
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            let crates = OwnArc::from_slice_in(&loaded, shared);
            return Some(OwnArc::new_in(ResolvedHostSysroot { crates, target_cfg }, shared));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{
        CrateClaim, HostSysrootBridge, HostSysrootSingleflight, ResolvedHostSysroot, SharedExpansions,
        SharedSysrootCrate, bridge_claim_or_wait_on, decode_stage_names_exp_blob,
        decode_stage_names_expansions_to_v2, encode_expansions_v2, encode_expansions_v2_to_stage_names,
        encode_stage_names_exp_blob, lookup_mapped_expansion_v2, publish_sysroot_crate_to_disk,
    };
    use blaze_core::Mapping;
    use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
    use blaze_mem::{Frame, Tag};
    use blaze_own::{Arc as OwnArc, Erased};
    use blaze_scope::crate_scope::{EXPORTS_DOMAIN, error_record};
    use blaze_scope::scope_record::Verified as VerifiedExports;
    use blaze_surface::Edition;
    use core::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    #[test]
    fn singleflight_runs_leader_once_across_concurrent_followers() {
        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let sf = OwnArc::new_in(HostSysrootSingleflight::new_in(shared), shared);
        let runs = Arc::new(AtomicUsize::new(0));
        let key = (ContentId([0x42; 32]), false);
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(11, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let barrier = Arc::new(std::sync::Barrier::new(8));

        std::thread::scope(|s| {
            let mut handles = std::vec::Vec::new();
            for _ in 0..8 {
                let sf = OwnArc::clone(&sf);
                let runs = Arc::clone(&runs);
                let barrier = Arc::clone(&barrier);
                let io = &io;
                let clock = &clock;
                handles.push(s.spawn(move || {
                    let cx = io.cx(bstd::test::BUDGET, 1 << 20).expect("cx");
                    barrier.wait();
                    sf.get_or_resolve(&cx, clock, key, || {
                        runs.fetch_add(1, Ordering::SeqCst);
                        Ok(ResolvedHostSysroot {
                            crates: OwnArc::from_slice_in(&[], shared),
                            target_cfg: OwnArc::from_slice_in(&[], shared),
                        })
                    })
                    .expect("singleflight succeeds")
                }));
            }
            for h in handles {
                let res = h.join().expect("thread join");
                assert_eq!(res.crates.len(), 0);
            }
        });
        assert_eq!(
            runs.load(Ordering::SeqCst),
            1,
            "HostSysrootSingleflight must run the leader closure exactly once"
        );
    }

    #[test]
    fn expansions_v2_and_stage_names_directory_round_trip() {
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(19, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");

        let k1 = LibKey(ContentId([0x11; 32]));
        let k2 = LibKey(ContentId([0x22; 32]));
        let v2 = with alloc = alloc {
            let mut exps = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
            let mut origs = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
            exps.0.insert(k1, "pub fn alpha() -> u32 { 1 }");
            exps.0.insert(k2, "pub fn beta() -> u32 { 2 }");
            origs.0.insert(k1, &[][..]);
            origs.0.insert(k2, &[][..]);

            encode_expansions_v2(&exps.0, &origs.0).expect("fixture expansions fit the wire format")
        };
        let workers = core::num::NonZeroU32::new(2).expect("2");
        let (dir_bytes, extras, _out) = encode_expansions_v2_to_stage_names(
            &cx,
            workers,
            v2.as_slice(),
            "test expansions out 1",
        )
        .expect("v2 -> Stage::Names");
        assert_eq!(extras.calls, 2);

        let mut mapped_extras: std::vec::Vec<(ContentId, Mapping)> = extras
            .records
            .iter()
            .map(|(k, b)| (*k, Mapping::copy(b.as_slice())))
            .collect();
        mapped_extras.sort_unstable_by_key(|(k, _)| *k);
        let rebuilt = decode_stage_names_expansions_to_v2(dir_bytes.as_slice(), &mapped_extras)
            .expect("Stage::Names -> v2");

        let e1 = lookup_mapped_expansion_v2(rebuilt.bytes(), k1).expect("k1");
        let e2 = lookup_mapped_expansion_v2(rebuilt.bytes(), k2).expect("k2");
        assert_eq!(e1.text, "pub fn alpha() -> u32 { 1 }");
        assert_eq!(e2.text, "pub fn beta() -> u32 { 2 }");
    }

    #[test]
    fn shared_sysroot_crate_matches_deps_enforces_exact_exports_digest() {
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let dep_key = CrateItemKey(ContentId([0xaa; 32]));
        let rec_v1 = error_record(dep_key, "core", Edition::E2024, alloc).expect("rec v1");
        let rec_v2 = error_record(dep_key, "core_mutated", Edition::E2024, alloc).expect("rec v2");
        let m1 = Mapping::copy(&rec_v1);
        let m2 = Mapping::copy(&rec_v2);
        let v1 = VerifiedExports::check_header(m1.bytes()).expect("v1");
        let v2 = VerifiedExports::check_header(m2.bytes()).expect("v2");
        let digest1 = ContentId::of(EXPORTS_DOMAIN, v1.bytes());

        let entry = SharedSysrootCrate {
            key: CrateItemKey(ContentId([0xbb; 32])),
            exports: Mapping::copy(&[]),
            read: Mapping::copy(&[]),
            names: Mapping::copy(&[]),
            items: Mapping::copy(&[]),
            links: Mapping::copy(&[]),
            expansions: SharedExpansions::ReadyV2(Mapping::copy(&[])),
            stage_names_exp: None,
            handed_deps: Arc::from([(dep_key, digest1)]),
            unresolved: 0,
        };
        assert!(entry.matches_deps(&[v1], alloc), "matching exports digest must pass");
        assert!(!entry.matches_deps(&[v2], alloc), "mismatched exports digest must be rejected (Rule 21)");
        assert!(!entry.matches_deps(&[], alloc), "missing dependency must be rejected (Rule 21)");
    }

    #[test]
    fn stage_names_and_resolve_or_load_coalesce_singleflight_once() {
        use super::{CrateClaim, HostSysrootBridge, bridge_claim_or_wait_on};

        let bridge = Arc::new(HostSysrootBridge::new());
        let core_key = CrateItemKey(ContentId([0xc0; 32]));
        {
            let mut guard = bridge.inner.lock();
            guard.registered_keys.insert(core_key);
        }
        let resolves = Arc::new(AtomicUsize::new(0));
        let barrier = Arc::new(std::sync::Barrier::new(6));
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(37, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");

        std::thread::scope(|s| {
            let mut handles = std::vec::Vec::new();
            for i in 0..6 {
                let bridge = Arc::clone(&bridge);
                let resolves = Arc::clone(&resolves);
                let barrier = Arc::clone(&barrier);
                let io = &io;
                let clock = &clock;
                // Half mimic `Stage::Names` (`require_registered = true`), half mimic
                // `resolve_or_load_host_sysroot` (`require_registered = false`).
                let require_registered = i % 2 == 0;
                handles.push(s.spawn(move || {
                    let cx = io.cx(bstd::test::BUDGET, 1 << 20).expect("cx");
                    barrier.wait();
                    match bridge_claim_or_wait_on(&bridge, &cx, clock, core_key, None, require_registered) {
                        CrateClaim::Leader(lead) => {
                            resolves.fetch_add(1, Ordering::SeqCst);
                            let entry = SharedSysrootCrate {
                                key: core_key,
                                exports: Mapping::copy(b"core-exports"),
                                read: Mapping::copy(&[]),
                                names: Mapping::copy(b"core-names"),
                                items: Mapping::copy(b"core-items"),
                                links: Mapping::copy(&[]),
                                expansions: SharedExpansions::ReadyV2(Mapping::copy(&[])),
                                stage_names_exp: None,
                                handed_deps: Arc::from([]),
                                unresolved: 0,
                            };
                            lead.finish(Some(entry.clone()));
                            entry
                        }
                        CrateClaim::Ready(entry) => entry,
                        CrateClaim::Bypass => panic!("registered core key must never bypass"),
                    }
                }));
            }
            for h in handles {
                let entry = h.join().expect("join");
                assert_eq!(entry.key, core_key);
                assert_eq!(entry.exports.bytes(), b"core-exports");
            }
        });
        assert_eq!(
            resolves.load(Ordering::SeqCst),
            1,
            "Stage::Names(core) and resolve_or_load_host_sysroot must coalesce onto exactly 1 resolution"
        );
    }

    #[test]
    fn disk_snapshot_rejects_each_corrupt_section_before_reuse() {
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(41, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");

        let core_key = CrateItemKey(ContentId([0xd1; 32]));
        struct Source;
        impl<'a> blaze_scope::resolve::SourceTexts<'a> for Source {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == "/core/lib.rs").then_some("#![no_core]\npub struct Value;")
            }
        }
        let input = super::CrateInput {
            name: "core",
            key: core_key,
            edition: Edition::E2021,
            implicit: blaze_unit_graph::Implicit {
                std: blaze_unit_graph::StdIs::Rust,
                prelude: blaze_unit_graph::Prelude::Rust(edition::Edition::Edition2021),
                proc_macro: false,
                entry: false,
            },
            root: "/core/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let (solved, _) = blaze_scope::crate_scope::resolve_by_records(
            &[input], super::Sysroot::default(), &Source, &blaze_scope::task::Serial,
            &blaze_scope::crate_scope::Ready::serial(super::SYSROOT_DAG_WAIT), erased.bump(),
        ).expect("resolve fixture");
        let fixture = solved.first().expect("one crate");
        let names = super::names_record::encode(erased.arena(), fixture.names).expect("names");
        let items = super::items_record::encode_for(fixture.names, false, alloc).expect("items");
        let k1 = LibKey(ContentId([0x33; 32]));
        let v2 = with alloc = alloc {
            let mut exps = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
            let mut origs = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
            exps.0.insert(k1, "pub const CORE_VAL: u32 = 7;");
            origs.0.insert(k1, &[][..]);
            encode_expansions_v2(&exps.0, &origs.0).expect("fixture expansions fit the wire format")
        };

        let domain = "test stage names exp domain";
        let workers = core::num::NonZeroU32::new(1).expect("1");
        let (dir_bytes, extras, exp_out) =
            encode_expansions_v2_to_stage_names(&cx, workers, v2.as_slice(), domain)
                .expect("encode stage names exp");
        let blob = encode_stage_names_exp_blob(dir_bytes.as_slice(), &extras, exp_out, domain)
            .expect("encode BZNEXP4N blob");

        // Verify BZNEXP4N round-trip and domain rejection (Rule 21).
        let (dec_dir, dec_extras, dec_out) =
            decode_stage_names_exp_blob(blob.as_slice(), domain).expect("decode BZNEXP4N");
        assert_eq!(dec_dir.as_slice(), dir_bytes.as_slice());
        assert_eq!(dec_extras.calls, extras.calls);
        assert_eq!(dec_extras.records.len(), extras.records.len());
        assert_eq!(dec_out, exp_out);
        assert!(
            decode_stage_names_exp_blob(blob.as_slice(), "wrong domain").is_none(),
            "mismatched expansions_out_domain must miss cleanly"
        );
        // This single-call directory has a 16-byte header and one 32-byte record key.
        let key_start = super::STAGE_NAMES_EXP_HEADER + 16;
        let text_len = key_start + 32 + 32 + 4;
        let record_start = super::STAGE_NAMES_EXP_HEADER + dir_bytes.len();
        let mut damaged = blob.as_slice().to_vec();
        for at in [
            8, 40, 72, key_start, text_len, text_len + 4, text_len + 8, text_len + 12,
            record_start, blob.len() - 1,
        ] {
            damaged[at] ^= 1;
            assert!(decode_stage_names_exp_blob(&damaged, domain).is_none(), "byte {at}");
            damaged[at] ^= 1;
        }
        damaged[80..84].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(decode_stage_names_exp_blob(&damaged, domain).is_none());

        // Publish real headers so a digest regression cannot be masked by a decoder miss.
        let tmp = std::env::temp_dir().join(std::format!(
            "blaze-sysroot-t0-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let sysroot_dir = tmp.join("native-sysroot-v1").join("test-dir");

        let entry = SharedSysrootCrate {
            key: core_key,
            exports: Mapping::copy(&fixture.record),
            read: Mapping::copy(b"read"),
            names: Mapping::copy(&names),
            items: Mapping::copy(&items),
            links: Mapping::copy(b"links"),
            expansions: SharedExpansions::ReadyV2(Mapping::copy(v2.as_slice())),
            stage_names_exp: Some(Mapping::copy(blob.as_slice())),
            handed_deps: Arc::from([]),
            unresolved: 0,
        };
        publish_sysroot_crate_to_disk(&sysroot_dir, &entry, alloc).expect("publish to disk");

        let key_hex_buf = super::hex_bytes_buf(&core_key.0.0);
        let key_hex = core::str::from_utf8(&key_hex_buf).expect("hex");
        let dir = sysroot_dir.join(key_hex);
        let load = || super::read_snapshot(&sysroot_dir, &dir, core_key);
        assert_eq!(load().expect("sealed snapshot").expansions_v2(), Some(v2.as_slice()));
        let unexpected = dir.join("extra.bin");
        std::fs::write(&unexpected, b"unsealed").expect("extra section");
        assert!(matches!(load(), Err(super::SnapshotError::Unexpected(_))));
        std::fs::remove_file(unexpected).expect("remove extra section");
        for name in super::SECTION_FILES {
            let file = dir.join(name);
            let mut bytes = std::fs::read(&file).expect("published section");
            // In expansions.bin this changes only the text, preserving every offset and length.
            *bytes.last_mut().expect("nonempty fixture") ^= 1;
            std::fs::write(&file, &bytes).expect("damage");
            assert!(matches!(load(), Err(super::SnapshotError::Digest(bad)) if bad == name), "{name}");
            *bytes.last_mut().expect("nonempty fixture") ^= 1;
            std::fs::write(&file, &bytes).expect("restore");
        }
        let sidecar = dir.join(super::STAGE_NAMES_EXP_FILE);
        std::fs::remove_file(&sidecar).expect("remove sealed sidecar");
        assert!(matches!(load(), Err(super::SnapshotError::Digest(super::STAGE_NAMES_EXP_FILE))));
        std::fs::write(&sidecar, blob.as_slice()).expect("restore");
        let manifest = dir.join(super::MANIFEST_FILE);
        let mut seal = std::fs::read(&manifest).expect("manifest");
        *seal.last_mut().expect("snapshot digest") ^= 1;
        std::fs::write(&manifest, &seal).expect("damage root");
        assert!(matches!(load(), Err(super::SnapshotError::Digest(super::MANIFEST_FILE))));
        std::fs::write(&manifest, &seal[..8]).expect("truncate digest table");
        assert!(matches!(load(), Err(super::SnapshotError::Digest(_))));
        std::fs::remove_file(&manifest).expect("remove manifest");
        assert!(matches!(load(), Err(super::SnapshotError::Read(super::MANIFEST_FILE, _))));

        let native_dir = tmp.join("native-sysroot-v1").join("native-first");
        let native = SharedSysrootCrate { stage_names_exp: None, ..entry };
        publish_sysroot_crate_to_disk(&native_dir, &native, alloc).expect("publish without sidecar");
        let native_crate = native_dir.join(key_hex);
        assert!(super::read_snapshot(&native_dir, &native_crate, core_key).is_ok());
        std::fs::write(native_crate.join(super::STAGE_NAMES_EXP_FILE), blob.as_slice())
            .expect("inject unsealed sidecar");
        assert!(matches!(
            super::read_snapshot(&native_dir, &native_crate, core_key),
            Err(super::SnapshotError::Digest(super::STAGE_NAMES_EXP_FILE))
        ));

        // A missing manifest must never yield a Ready claim.
        let bridge = Arc::new(HostSysrootBridge::new());
        {
            let mut guard = bridge.inner.lock();
            guard.registered_keys.insert(core_key);
            guard.sysroot_dir = Some(sysroot_dir);
        }
        let claim = bridge_claim_or_wait_on(&bridge, &cx, &clock, core_key, None, true);
        assert!(
            matches!(claim, CrateClaim::Leader(_)),
            "a fresh bridge must reject the unsealed snapshot"
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
