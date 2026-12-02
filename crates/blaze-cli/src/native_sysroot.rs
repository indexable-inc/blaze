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
use blaze_own::{AVec, Alloc, Arc as OwnArc, Bump, Erased, Heap, SharedAlloc, Vec as OwnVec};
use blaze_scope::crate_env::{BinNames, CrateEnv, EnvFacts, SeenRoot};
use blaze_scope::crate_scope::{EXPORTS_DOMAIN, Kept, resolve_crate_verified_with};
use blaze_scope::expansion_records::{
    DIRECTORY_FORM, DIRECTORY_ROW, Directory, ExpansionRecord, compress_chunk, key_of,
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

/// Hash domain for `<store>/native-sysroot-v1/<dir>/` (Rule 21, Rule 26):
/// bumped to `2` for unified `Toolchain::open` keys (`backtrace_in_libstd` + dependency keys),
/// `include_grain = false` items records matching `Stage::Names`, plus `links.bin` and `meta.bin`.
const NATIVE_SYSROOT_DIR_DOMAIN: &str = "blaze-cli native sysroot dir 2";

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
        _ => cap,
    }
}

// ============================================================================
// Expansions V2 (`BZNEXP02`) <-> Stage::Names (`Directory` + `Extras`) codecs
// ============================================================================

pub(crate) fn encode_expansions_v2<'a>(
    expansions: &blaze_own::BTreeMap<LibKey, &str, Alloc<'a>>,
    origins: &blaze_own::BTreeMap<LibKey, &[u8], Alloc<'a>>,
    alloc: Alloc<'a>,
) -> AVec<'a, u8> {
    let count = expansions.len();
    let table_len = EXPANSIONS_V2_HEADER + count * EXPANSIONS_V2_ROW;
    let mut payload_len = 0usize;
    for (call, text) in expansions.iter() {
        payload_len += text.len() + origins.get(call).map_or(0, |b| b.len());
    }
    let mut out: AVec<'a, u8> = OwnVec::with_capacity_in(table_len + payload_len, alloc);
    out.extend_from_slice(&EXPANSIONS_V2_MAGIC);
    out.extend_from_slice(&u32::try_from(count).unwrap_or(u32::MAX).to_le_bytes());
    let mut cursor = table_len;
    for (call, text) in expansions.iter() {
        let orig = origins.get(call).copied().unwrap_or(&[]);
        let text_off = u32::try_from(cursor).unwrap_or(u32::MAX);
        let text_len = u32::try_from(text.len()).unwrap_or(u32::MAX);
        cursor += text.len();
        let orig_off = u32::try_from(cursor).unwrap_or(u32::MAX);
        let orig_len = u32::try_from(orig.len()).unwrap_or(u32::MAX);
        cursor += orig.len();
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
    out
}

pub(crate) fn validate_expansions_v2(bytes: &[u8]) -> Result<(), &'static str> {
    if bytes.len() < EXPANSIONS_V2_HEADER || bytes.get(..8) != Some(EXPANSIONS_V2_MAGIC.as_slice()) {
        return Err("invalid native sysroot expansions.bin header");
    }
    let count = usize::try_from(u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]))
        .unwrap_or(usize::MAX);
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
                    Some(
                        blaze_scope::expansion_origins::split(orig_bytes)
                            .unwrap_or((&[][..], &[][..])),
                    )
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
) -> Option<AVec<'b, V2CallRow<'a>>> {
    validate_expansions_v2(bytes).ok()?;
    let count = usize::try_from(u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]])).ok()?;
    let mut rows: AVec<'b, V2CallRow<'a>> = OwnVec::with_capacity_in(count, alloc);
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

    let mut by_key: AVec<'_, (ContentId, usize)> = OwnVec::with_capacity_in(calls.len(), alloc);
    by_key.extend(calls.iter().enumerate().map(|(i, c)| (c.dedup_key, i)));
    by_key.sort_unstable();

    let mut unique: AVec<'_, (&str, &[u8])> = OwnVec::new_in(alloc);
    let mut call_to_unique: AVec<'_, u32> = OwnVec::new_in(alloc);
    call_to_unique.resize(calls.len(), 0);
    let mut last: Option<(ContentId, usize, u32)> = None;
    for &(dedup_key, i) in by_key.iter() {
        let ci = calls.get(i)?;
        if let Some((_, first, uid)) = last.filter(|(held, _, _)| *held == dedup_key) {
            if let Some(a) = calls.get(first)
                && (a.text != ci.text || a.column != ci.column)
            {
                return None;
            }
            if let Some(slot) = call_to_unique.get_mut(i) {
                *slot = uid;
            }
            continue;
        }
        let uid = u32::try_from(unique.len()).ok()?;
        unique.push((ci.text, ci.column));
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
        let mut jobs = AVec::new_in(alloc);
        for chunk in unique.as_slice().chunks(chunk_size) {
            jobs.push(scope.may_overlap(
                "native sysroot: compress expansion chunk",
                256 << 10,
                move |_| Ok::<_, core::convert::Infallible>(compress_one_chunk(chunk)),
            ));
        }
        let mut ok = true;
        for job in jobs {
            match job.join(cx) {
                Ok(Some(part)) => flat.extend(part),
                _ => ok = false,
            }
        }
        if scope.join(cx).is_err() || !ok {
            return None;
        }
    } else {
        flat = compress_one_chunk(unique.as_slice())?;
    }

    let mut stored_keys: AVec<'_, ContentId> = OwnVec::with_capacity_in(n_rec, alloc);
    for (k, _) in flat.iter() {
        stored_keys.push(*k);
    }
    let rec_count = u32::try_from(n_rec).ok()?;
    let mut order: AVec<'_, usize> = OwnVec::from_iter_in(0..n_rec, alloc);
    order.sort_unstable_by_key(|&u| stored_keys.get(u).copied().unwrap_or_default());
    let mut rank: AVec<'_, u32> = OwnVec::new_in(alloc);
    rank.resize(n_rec, 0);
    for (sorted_idx, &u) in order.iter().enumerate() {
        if let Some(slot) = rank.get_mut(u) {
            *slot = u32::try_from(sorted_idx).unwrap_or(u32::MAX);
        }
    }

    let blob_len: usize = calls.iter().map(|c| c.call_part.len()).sum();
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
        let r = usize::try_from(u).ok().and_then(|idx| rank.get(idx).copied()).unwrap_or(0);
        dir_bytes.extend_from_slice(&r.to_le_bytes());
        let text_len = u32::try_from(c.text.len()).unwrap_or(0);
        let col_len = u32::try_from(c.column.len()).unwrap_or(0);
        let part_len = u32::try_from(c.call_part.len()).unwrap_or(0);
        for word in [text_len, col_len, at, part_len] {
            dir_bytes.extend_from_slice(&word.to_le_bytes());
        }
        at = at.saturating_add(part_len);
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
    let calls_u32 = u32::try_from(dir.len()).ok()?;
    let mut expansions_hash = blaze_ids::Hasher::new(expansions_out_domain);
    expansions_hash.update(&u64::from(calls_u32).to_le_bytes());
    for i in 0..dir.len() {
        let entry = dir.entry_at(i).ok()?;
        expansions_hash.id(&entry.call.0).id(&entry.record);
    }
    let expansions_out = expansions_hash.finish();
    let extras = crate::work::Extras { records, calls: calls_u32, released: None };
    Some((dir_bytes, extras, expansions_out))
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
    let mut exp_map: blaze_own::BTreeMap<LibKey, &str, Alloc<'_>> = blaze_own::BTreeMap::new_in(alloc);
    let mut orig_map: blaze_own::BTreeMap<LibKey, &[u8], Alloc<'_>> = blaze_own::BTreeMap::new_in(alloc);
    for i in 0..dir.len() {
        let entry = dir.entry_at(i).ok()?;
        let pos = extras.binary_search_by_key(&entry.record, |(k, _)| *k).ok()?;
        let (_, rec_mapping) = extras.get(pos)?;
        let rec = ExpansionRecord::open_in(rec_mapping.bytes(), bump).ok()?;
        exp_map.insert(entry.call, rec.text);
        if entry.call_part.is_empty() && rec.column.is_empty() {
            orig_map.insert(entry.call, &[]);
        } else {
            let mut joined: OwnVec<u8, Bump<'_>> =
                OwnVec::with_capacity_in(entry.call_part.len() + rec.column.len(), bump);
            joined.extend_from_slice(entry.call_part);
            joined.extend_from_slice(rec.column);
            orig_map.insert(entry.call, joined.into_bump_slice());
        }
    }
    let encoded = encode_expansions_v2(&exp_map, &orig_map, alloc);
    Some(Mapping::copy(encoded.as_slice()))
}

// ============================================================================
// `meta.bin` codec (`unresolved: u32` + sorted handed `(CrateItemKey, ContentId)`)
// ============================================================================

fn encode_sysroot_meta<'a>(
    unresolved: u32,
    handed_deps: &[(CrateItemKey, ContentId)],
    alloc: Alloc<'a>,
) -> AVec<'a, u8> {
    let count = u32::try_from(handed_deps.len()).unwrap_or(u32::MAX);
    let mut out: AVec<'a, u8> =
        OwnVec::with_capacity_in(SYSROOT_META_HEADER + handed_deps.len() * SYSROOT_META_ROW, alloc);
    out.extend_from_slice(&SYSROOT_META_MAGIC);
    out.extend_from_slice(&unresolved.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    for &(dep_key, dep_digest) in handed_deps {
        out.extend_from_slice(&dep_key.0.0);
        out.extend_from_slice(&dep_digest.0);
    }
    out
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
    pub(crate) fn matches_deps(&self, deps: &[VerifiedExports<'_>]) -> bool {
        for &(want_key, want_digest) in self.handed_deps.iter() {
            let Some(found) = deps.iter().find(|d| d.key() == want_key) else {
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

struct HostSysrootBridgeInner {
    registered_keys: BTreeSet<CrateItemKey>,
    crates: BTreeMap<CrateItemKey, SharedSysrootCrate>,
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
                    crates: BTreeMap::new(),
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
    if let Some(weak) = guard.as_ref()
        && let Some(existing) = weak.upgrade()
    {
        return HostSysrootLease(existing);
    }
    let created = Arc::new(HostSysrootBridge::new());
    *guard = Some(Arc::downgrade(&created));
    HostSysrootLease(created)
}

fn active_bridge() -> Option<Arc<HostSysrootBridge>> {
    let guard = ACTIVE_HOST_SYSROOT.lock();
    guard.as_ref().and_then(Weak::upgrade)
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

/// Fast-path lookup called by `names::resolve_with_prepares`: when `job` is an eligible host
/// toolchain crate already resolved by `native_module_compile`, constructs the byte-identical
/// `Stage::Names` [`Resolution::Made`] without re-running `blaze-scope` (Rule 21, Rule 30).
pub(crate) fn try_reuse_in_stage_names(
    cx: &Cx,
    job: &crate::names::ScopeJob<'_>,
    out_domain: &'static str,
    names_out_domain: &'static str,
    items_out_domain: &'static str,
    expansions_out_domain: &'static str,
) -> Option<crate::names::Resolution> {
    if job.member
        || job.input.script.is_some()
        || !job.corrected.is_empty()
        || job.oracle.on()
        || job.block_scopes != blaze_scope::surface::BlockScopes::Modules
        || job.input.cfg.iter().any(|(k, _)| *k == "test")
    {
        return None;
    }
    let entry = bridge_get(job.input.key)?;
    if !entry.matches_deps(job.deps) {
        return None;
    }
    let _span = cx.span("crate scope: reuse resolved host sysroot crate");
    let v2 = entry.expansions_v2()?;
    let (dir_bytes, extras, expansions_out) =
        encode_expansions_v2_to_stage_names(cx, job.workers, v2, expansions_out_domain)?;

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

/// Fast-path publisher called by `names::resolve_with_prepares`: when `Stage::Names` resolves a
/// registered host toolchain crate first, publishes its verified sections into the command's
/// [`HostSysrootBridge`] so `native_module_compile` reuses it directly without double-resolving.
pub(crate) fn publish_from_stage_names(
    job: &crate::names::ScopeJob<'_>,
    resolved: &crate::names::Resolved,
    unresolved: u32,
) {
    if job.member
        || job.input.script.is_some()
        || !job.corrected.is_empty()
        || job.oracle.on()
        || job.block_scopes != blaze_scope::surface::BlockScopes::Modules
        || job.input.cfg.iter().any(|(k, _)| *k == "test")
    {
        return;
    }
    let (files, absent, data) = resolved.checkout_reads();
    if !files.is_empty() || !absent.is_empty() || !data.is_empty() {
        return;
    }
    let Some(bridge) = active_bridge() else {
        return;
    };
    {
        let guard = bridge.inner.lock();
        if !guard.registered_keys.contains(&job.input.key) || guard.crates.contains_key(&job.input.key)
        {
            return;
        }
    }
    let Ok(secs) = crate::names::sections::sections(resolved.payload()) else {
        return;
    };
    if secs.exports.is_empty() || secs.names.is_empty() || secs.items.is_empty() {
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
        handed_deps: Arc::from(handed_vec),
        unresolved,
    };
    let mut guard = bridge.inner.lock();
    guard.crates.entry(entry.key).or_insert(entry);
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

fn load_sysroot_crate_from_disk(
    sysroot_dir: &Path,
    key: CrateItemKey,
) -> Option<SharedSysrootCrate> {
    let key_hex_buf = hex_bytes_buf(&key.0.0);
    let key_hex = core::str::from_utf8(&key_hex_buf).ok()?;
    let dir = sysroot_dir.join(key_hex);
    let exports = Mapping::map_file(&dir.join("exports.bin")).ok()?;
    let read = Mapping::map_file(&dir.join("read.bin")).ok()?;
    let names = Mapping::map_file(&dir.join("names.bin")).ok()?;
    let items = Mapping::map_file(&dir.join("items.bin")).ok()?;
    let links = Mapping::map_file(&dir.join("links.bin")).ok()?;
    let meta = Mapping::map_file(&dir.join("meta.bin")).ok()?;
    let expansions = Mapping::map_file(&dir.join("expansions.bin")).ok()?;

    if exports.bytes().is_empty()
        || names.bytes().is_empty()
        || items.bytes().is_empty()
        || validate_expansions_v2(expansions.bytes()).is_err()
        || VerifiedExports::check_header(exports.bytes()).is_err()
        || names_record::Verified::check_header(names.bytes()).is_err()
        || VerifiedItems::check_header(items.bytes()).is_err()
    {
        return None;
    }
    let (unresolved, handed_deps) = decode_sysroot_meta(meta.bytes())?;
    Some(SharedSysrootCrate {
        key,
        exports,
        read,
        names,
        items,
        links,
        expansions: SharedExpansions::ReadyV2(expansions),
        handed_deps,
        unresolved,
    })
}

fn publish_sysroot_crate_to_disk(
    sysroot_dir: &Path,
    entry: &SharedSysrootCrate,
    alloc: Alloc<'_>,
) -> Result<(), std::string::String> {
    let Some(expansions) = entry.expansions_v2() else {
        return Ok(());
    };
    if entry.exports.bytes().is_empty()
        || entry.names.bytes().is_empty()
        || entry.items.bytes().is_empty()
        || validate_expansions_v2(expansions).is_err()
    {
        return Ok(());
    }
    let key_hex_buf = hex_bytes_buf(&entry.key.0.0);
    let key_hex = core::str::from_utf8(&key_hex_buf).unwrap_or("");
    let final_dir = sysroot_dir.join(key_hex);
    if final_dir.join("expansions.bin").is_file() {
        return Ok(());
    }
    std::fs::create_dir_all(sysroot_dir)
        .map_err(|e| std::format!("create {}: {e}", sysroot_dir.display()))?;
    let stage_root = sysroot_dir.parent().unwrap_or(sysroot_dir).join(".stage");
    std::fs::create_dir_all(&stage_root)
        .map_err(|e| std::format!("create {}: {e}", stage_root.display()))?;
    let seq = next_sysroot_stage_seq();
    let stage = stage_root.join(std::format!("{key_hex}.{}.{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&stage);
    std::fs::create_dir_all(&stage)
        .map_err(|e| std::format!("create {}: {e}", stage.display()))?;
    let meta = encode_sysroot_meta(entry.unresolved, &entry.handed_deps, alloc);
    std::fs::write(stage.join("exports.bin"), entry.exports.bytes())
        .map_err(|e| std::format!("write exports.bin: {e}"))?;
    std::fs::write(stage.join("read.bin"), entry.read.bytes())
        .map_err(|e| std::format!("write read.bin: {e}"))?;
    std::fs::write(stage.join("names.bin"), entry.names.bytes())
        .map_err(|e| std::format!("write names.bin: {e}"))?;
    std::fs::write(stage.join("items.bin"), entry.items.bytes())
        .map_err(|e| std::format!("write items.bin: {e}"))?;
    std::fs::write(stage.join("links.bin"), entry.links.bytes())
        .map_err(|e| std::format!("write links.bin: {e}"))?;
    std::fs::write(stage.join("meta.bin"), meta.as_slice())
        .map_err(|e| std::format!("write meta.bin: {e}"))?;
    std::fs::write(stage.join("expansions.bin"), expansions)
        .map_err(|e| std::format!("write expansions.bin: {e}"))?;
    if std::fs::rename(&stage, &final_dir).is_err() {
        let _ = std::fs::remove_dir_all(&stage);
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
}

impl Par for SysrootPar<'_> {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut AVec<'_, T>) {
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
            panic!("native sysroot: parallel map of {n} items failed: {why}");
        }
        out.reserve(n);
        for (idx, slot) in slots.into_iter().enumerate() {
            match slot.into_inner() {
                Some(v) => out.push(v),
                None => panic!("native sysroot: parallel map item {idx} missing after join"),
            }
        }
    }

    fn outline_files<'a>(
        &self,
        krate: &'a str,
        files: &[(&'a str, &'a str)],
        edition: blaze_surface::Edition,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, blaze_file_items::Outline<'a>>,
    ) -> Result<(), blaze_scope::resolve::NamesError<'a>> {
        let par_workers = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if files.len() < 2 || par_workers <= 1 {
            for &(_, text) in files {
                out.push(blaze_file_items::outline_auto_extensions(
                    text,
                    edition,
                    blaze_file_items::Bodies::Skipped,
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
                        let Some(&(_, text)) = files.get(idx) else {
                            break;
                        };
                        local.push((idx, SharedOutline::parse(text, edition, heap)));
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
            let Some(&(_, text)) = files.get(idx) else {
                break;
            };
            if let Some(slot) = slots.get_mut(idx) {
                *slot = Some(SharedOutline::parse(text, edition, heap));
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
                None => {
                    let Some(&(_, text)) = files.get(idx) else {
                        continue;
                    };
                    SharedOutline::parse(text, edition, heap)
                }
            };
            out.push(parsed.into_frame(alloc));
        }
        Ok(())
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> Scratch {
        let used = SYSROOT_CALL_SCRATCH.with(|slot| {
            let Ok(mut guard) = slot.try_borrow_mut() else {
                return false;
            };
            if guard.is_none() {
                let frame = Frame::with_reserve(SYSROOT_CALL_SCRATCH_RESERVE, Tag::Expand)
                    .unwrap_or_else(|e| panic!("native sysroot call scratch frame: {e:?}"));
                *guard = Some(frame);
            }
            let local = guard.as_mut().expect("sysroot call scratch initialized");
            {
                let erased = Erased::new(&*local);
                work(erased.arena());
            }
            local.reset();
            if local.committed() > SYSROOT_CALL_SCRATCH_KEEP {
                local.trim(SYSROOT_CALL_SCRATCH_KEEP);
            }
            true
        });
        if !used {
            let local = Frame::with_reserve(SYSROOT_CALL_SCRATCH_RESERVE, Tag::Expand)
                .unwrap_or_else(|e| panic!("native sysroot reentrant call scratch frame: {e:?}"));
            let erased = Erased::new(&local);
            work(erased.arena());
        }
        Scratch::Reset
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
        let used = SYSROOT_SOLVE_SCRATCH.with(|slot| {
            let Ok(mut guard) = slot.try_borrow_mut() else {
                return false;
            };
            if guard.is_none() {
                let frame = Frame::new(Tag::Nameres)
                    .unwrap_or_else(|e| panic!("native sysroot solve scratch frame: {e:?}"));
                *guard = Some(frame);
            }
            let local = guard.as_mut().expect("sysroot solve scratch initialized");
            {
                let erased = Erased::new(&*local);
                work(erased.handle());
            }
            local.reset();
            local.trim(0);
            true
        });
        if !used {
            let local = Frame::new(Tag::Nameres)
                .unwrap_or_else(|e| panic!("native sysroot reentrant solve scratch frame: {e:?}"));
            let erased = Erased::new(&local);
            work(erased.handle());
        }
        Scratch::Reset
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

fn count_non_member_unresolved(names: &blaze_scope::resolve::CrateNames<'_>) -> u32 {
    let mut count = u32::try_from(names.notes.len()).unwrap_or(u32::MAX);
    for r in names.done.values() {
        for error in r.scope.errors.iter() {
            if matches!(error, ScopeError::Import { .. } | ScopeError::Macro { .. }) {
                count = count.saturating_add(1);
            }
        }
    }
    count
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
    let tc = &tc_crates[at];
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
    let mut local_globals: AVec<'_, usize> = OwnVec::with_capacity_in(tc.deps.len() + 4, alloc);
    let mut place = |g: usize| -> usize {
        if let Some(p) = local_globals.iter().position(|&x| x == g) {
            return p;
        }
        let p = local_globals.len();
        local_globals.push(g);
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
                *slot = Some(CrateId(u32::try_from(place(id)).unwrap_or(u32::MAX)));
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
    let env = CrateEnv::of(facts, alloc).ok();
    let sources = SysrootCrateSources {
        pack: tc_packs[at],
        prefix: tc.shown_from,
        env,
        bump: read_bump,
    };
    let par = SysrootPar { cx, workers: per_crate_workers, shared };
    let resolve_opts =
        ResolveOpts { write_inner: false, parallel_bump, par_workers: effective_workers };

    let mut tries = 0usize;
    let max_tries = tc_crates.len().saturating_add(1);
    let (done, handed_deps) = loop {
        tries += 1;
        let me = u32::try_from(local_globals.len()).unwrap_or(u32::MAX);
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
        let mut verified_deps: AVec<'_, VerifiedExports<'_>> =
            OwnVec::with_capacity_in(local_globals.len(), alloc);
        let mut handed_vec: std::vec::Vec<(CrateItemKey, ContentId)> =
            std::vec::Vec::with_capacity(local_globals.len());
        for &g in local_globals.iter() {
            let (dep_key, dep_exports) = &done_exports[g];
            if dep_exports.bytes().is_empty() {
                return Err(std::format!(
                    "host sysroot `{}` requested unresolved dependency `{}`",
                    tc.name,
                    tc_crates[g].name
                ));
            }
            let proof = VerifiedExports::check_header(dep_exports.bytes()).map_err(|e| {
                std::format!(
                    "host sysroot `{}` dependency `{}` exports header invalid: {e:?}",
                    tc.name,
                    tc_crates[g].name
                )
            })?;
            verified_deps.push(proof);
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
        match resolve_crate_verified_with(
            &local_input,
            verified_deps.as_slice(),
            local_sysroot,
            &sources,
            at,
            &par,
            shared_prepares.prepares(),
            resolve_opts,
            bump,
        ) {
            Ok(done) => {
                handed_vec.sort_unstable();
                handed_vec.dedup();
                break (done, handed_vec);
            }
            Err(blaze_scope::crate_scope::CrateScopeError::Need(keys)) if tries <= max_tries => {
                for needed_key in keys.iter() {
                    let Some(g) = tc_crates.iter().position(|c| c.key == *needed_key) else {
                        return Err(std::format!(
                            "host sysroot `{}` needed unknown crate key {needed_key:?}",
                            tc.name
                        ));
                    };
                    if !local_globals.contains(&g) {
                        local_globals.push(g);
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

    let mut links_buf: AVec<'_, u8> = OwnVec::new_in(alloc);
    blaze_ladder::native_links::scope_table(done.names, &mut links_buf, bump)
        .map_err(|e| std::format!("link table encode for host sysroot `{}`: {e:?}", tc.name))?;
    let links = Mapping::copy(links_buf.as_slice());

    let mut e_map = blaze_own::BTreeMap::new_in(alloc);
    let mut o_map = blaze_own::BTreeMap::new_in(alloc);
    for (call, e) in done.names.expansions.iter() {
        if let Some(m) = e.made.as_ref() {
            e_map.insert(*call, m.text);
            let orig: &[u8] = match &m.origins {
                Ok(b) => b,
                Err(_) => &[],
            };
            o_map.insert(*call, orig);
        }
    }
    let exp_v2 = encode_expansions_v2(&e_map, &o_map, alloc);
    let expansions = SharedExpansions::ReadyV2(Mapping::copy(exp_v2.as_slice()));
    let unresolved = count_non_member_unresolved(done.names);

    Ok(SharedSysrootCrate {
        key: tc.key,
        exports,
        read,
        names,
        items,
        links,
        expansions,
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
    sysroot_dir: &Path,
    tc: &Toolchain<'tc, ShelfFile>,
    mut entries: std::vec::Vec<Option<SharedSysrootCrate>>,
    shared: SharedAlloc<'static>,
) -> Result<std::vec::Vec<SharedSysrootCrate>, std::string::String> {
    let tc_crates = tc.crates();
    let n = tc_crates.len();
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
            if give && let Some(id) = id {
                seen_deps.push(id);
            }
        }
        seen_deps.sort_unstable();
        seen_deps.dedup();
        for d in seen_deps {
            if d != at && d < n {
                dependents[d].push(at);
                blocked[at] = blocked[at].saturating_add(1);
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

            let outcome = resolve_one_sysroot_crate(
                worker_cx,
                tc_crates,
                &tc_packs,
                all_sysroot,
                at,
                &snapshot_exports,
                &shared_prepares,
                per_crate_workers,
                shared,
            );

            if let Ok(ref entry) = outcome {
                bridge_insert(entry.clone());
                if let Ok(meta_frame) = Frame::with_reserve(256 << 10, Tag::Other) {
                    let meta_erased = Erased::new(&meta_frame);
                    let _ = publish_sysroot_crate_to_disk(sysroot_dir, entry, meta_erased.handle());
                }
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
        let run_worker_ref = &run_worker;
        for _ in 0..helpers {
            handles.push(scope.may_overlap(
                "native sysroot: resolve worker",
                2 << 20,
                move |worker_cx: &Cx| -> Result<(), core::convert::Infallible> {
                    run_worker_ref(worker_cx);
                    Ok(())
                },
            ));
        }
        run_worker(cx);
        for h in handles {
            let _ = h.join(cx);
        }
        let _ = scope.join(cx);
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

/// Opens the pinned host toolchain via [`blaze_world::toolchain::Toolchain::open`] (Rule 30: exact
/// same `CrateItemKey`, `edition`, `implicit`, `cfg` incl. `backtrace_in_libstd`, and `deps` as
/// `Stage::Names`).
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
    Toolchain::open(&mut shelf, tc_id, host_triple, needs, bump)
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
        let sysroot_dir = store.join("native-sysroot-v1").join(dir_name.as_str());

        let target_cfg = load_host_target_cfg(store, tc_id, host_triple, shared)?;

        // Register all host toolchain keys on the active command bridge (if any) and harvest any
        // crates already resolved by `Stage::Names` or persisted on disk.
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

        let resolved_vec = resolve_missing_sysroot_crates(cx, &sysroot_dir, tc, initial, shared)?;
        let crates = OwnArc::from_slice_in(&resolved_vec, shared);
        Ok(ResolvedHostSysroot { crates, target_cfg })
    };

    match singleflight {
        Some(sf) => sf.get_or_resolve(cx, clock, (dir_key, needs_bstd), resolve_fn),
        None => Ok(OwnArc::new_in(resolve_fn()?, shared)),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        HostSysrootSingleflight, ResolvedHostSysroot, SharedExpansions, SharedSysrootCrate,
        decode_stage_names_expansions_to_v2, encode_expansions_v2,
        encode_expansions_v2_to_stage_names, lookup_mapped_expansion_v2,
    };
    use blaze_core::Mapping;
    use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
    use blaze_mem::{Frame, Tag};
    use blaze_own::{Arc as OwnArc, BTreeMap, Erased};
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
        let mut exps = BTreeMap::new_in(alloc);
        let mut origs = BTreeMap::new_in(alloc);
        exps.insert(k1, "pub fn alpha() -> u32 { 1 }");
        exps.insert(k2, "pub fn beta() -> u32 { 2 }");
        origs.insert(k1, &[][..]);
        origs.insert(k2, &[][..]);

        let v2 = encode_expansions_v2(&exps, &origs, alloc);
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
            handed_deps: Arc::from([(dep_key, digest1)]),
            unresolved: 0,
        };
        assert!(entry.matches_deps(&[v1]), "matching exports digest must pass");
        assert!(!entry.matches_deps(&[v2]), "mismatched exports digest must be rejected (Rule 21)");
        assert!(!entry.matches_deps(&[]), "missing dependency must be rejected (Rule 21)");
    }
}
