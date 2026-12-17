//! The `Names` stage of `blaze engine-check` (end-state.md D157): one `CrateScope` task a
//! crate of the names world (members, dependencies, the toolchain shelf's crates), in the phase
//! `Phase { stage: Names, wave: the crate's depth }`, so a crate is entered after every crate it
//! reads has published its exports in the request's live scope table.
//!
//! The coordinator lends mapped dependency exports and the script output to each job. A
//! worker prepares the local crate indices and environment, resolves the crate, and returns
//! its record and engine cells. The coordinator publishes the results in engine task order.
//!
//! A crate's macro expansion rounds stay inside its task for now. A crate whose package has a
//! build script is handed its run's record after that producer settles (engine_scripts.rs); a
//! failed run fails the crate `Waited` on it, as the old path's do.

use core::convert::Infallible;
use std::sync::OnceLock;

#[path = "engine_outlines.rs"]
pub(crate) mod engine_outlines;

use blaze_build::compiled_world::{ChunkItem, CrateApiSummary, CrateShardSplit};
use blaze_drive::cells::Cell;
use blaze_drive::{Input, Key, Kind, Locate, Name, Part, TaskFailure, Why};
use blaze_engine::{Buffer, CellId, Done, Phase, Planned, SVec, Stage, Task as EngineTask};
use blaze_ids::ContentId;
use blaze_own::{BTreeMap, Heap4, Share, SharedAlloc, Vec};
use std::alloc::Global;
use blaze_scope::crate_env::EnvLent;
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, SourceTexts};
use blaze_scope::scope_record::{CheckedHead, ModuleBitmap, Verified};
use bstd::cx::Cx;
use bstd::int::Int;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::{Frame, Tag};
use bstd::task::Class;

use crate::engine_check::{EngineCheckError, Table, global};
use crate::engine_records::{EngineRecords, InPlace, ReadError};
use crate::engine_tasks::{CELLS, EXPORTS, Outlined, WHOLE};
use crate::engine_units::{Failure, Published};
use crate::fetch::FetchEnv;
use crate::names::{DepExports, Names, NamesPool, Resolution, Resolved, ScopeJob};
use crate::work;
use crate::CliError;

/// Why engine_names.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A stop met after the one the wave returns.
    AfterStop,
    /// A fault met after the first one a slot keeps ([`keep_first`]): the first is returned.
    AfterFirstFault,
    /// A failed task's read of a dependency's exports, named by its whole cell instead.
    CoarserRead,
    /// The kept snapshot's refusal of a key, answered by taking a fresh snapshot.
    FreshSnapshot,
    /// The error's words are kept in the refusal said for it.
    SaidInRefusal,
    /// A snapshot read for a bitmap, read again at the dependency's verify, where it is said.
    SaidAtVerify,
    /// Reading a previous names record to narrow Bloom wake masks failed; omitting the mask wakes all readers soundly.
    PrevNamesRead,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AfterStop => "after-stop: the pass (the Names wave, the Names and Scripts stages' drain, a check's outline wave) already stops with an earlier error in the order its caller ranks them, which is returned; this one was met after it on the way out",
            Ignore::AfterFirstFault => "after-first-fault: a slot that keeps the first fault of a pass (a pool, a store read inside a decoder's callback) already holds one, which the pass returns; this later one was met on the way out",
            Ignore::CoarserRead => "coarser-read: a failed task names the reads it failed under; a dependency whose exports' record does not read from the snapshot is named by its whole cell, which every change of its exports also moves, so no change is missed; the failure itself is the task's answer",
            Ignore::FreshSnapshot => "fresh-snapshot: the kept snapshot refused the dependency's key, so a fresh snapshot is taken and the record read from it, where a refusal is returned or said",
            Ignore::SaidInRefusal => "said-in-refusal: the error's words are kept in the dependency's `Unreadable` row and the crate's refusal (\"the record of its dependency\"); the crate is refused, never checked as if it had read",
            Ignore::SaidAtVerify => "said-at-verify: the module bitmap is an aid to the rebind; the same key is read again where the dependency's exports are verified, and that refusal is the crate's failure, in words",
            Ignore::PrevNamesRead => "prev-names-read: reading the previous names record to compute finer Bloom wake masks failed; returning no mask wakes every reader of the module unconditionally",
        }
    }
}

/// Combines two ranked stop results, keeping the first error and ignoring the later one by name.
pub(crate) fn join_stop(first: Result<(), CliError>, next: Result<(), CliError>) -> Result<(), CliError> {
    match (first, next) {
        (Err(first), Err(later)) => {
            bstd::error::ignored(later, Ignore::AfterStop);
            Err(first)
        }
        (Ok(()), next) => next,
        (Err(first), Ok(())) => Err(first),
    }
}

/// The first error of 4 ranked stops, the rest ignored by name.
pub(crate) fn first_stop4(a: Result<(), CliError>, b: Result<(), CliError>, c: Result<(), CliError>, d: Result<(), CliError>) -> Result<(), CliError> {
    join_stop(join_stop(join_stop(a, b), c), d)
}

/// The first error of 5 ranked stops, the rest ignored by name.
fn first_stop5(a: Result<(), CliError>, b: Result<(), CliError>, c: Result<(), CliError>, d: Result<(), CliError>, e: Result<(), CliError>) -> Result<(), CliError> {
    join_stop(first_stop4(a, b, c, d), e)
}

/// Keeps the first fault of a pass in `slot` (a callback's store read, a pool's run): an empty
/// slot takes `fault`; a full one keeps its first and `fault` is ignored by name. The one form
/// for "the first error wins" where the error is met inside a callback that cannot return it.
pub(crate) fn keep_first(slot: &mut Option<CliError>, fault: CliError) {
    match *slot {
        None => *slot = Some(fault),
        Some(_) => bstd::error::ignored(fault, Ignore::AfterFirstFault),
    }
}

/// Where the rule that refuses a crate on this path is.
const RULE: &str = "engine_names.rs";

#[derive(Clone, Copy)]
struct NamePlan {
    depth: u16,
    has_readers: bool,
    /// True if this crate is a proc-macro crate or transitively depends on one.
    uses_proc_macro: bool,
    /// Bottom-up longest remaining dependency chain length (`1 + max_{v in dependents[u]} chain_height[v]`).
    chain_height: u16,
    /// Bottom-up Graham/Hu critical-path priority: `est_weight[u] + max_{v in dependents[u]} prio[v]`.
    prio: u32,
}

/// Precomputed crate dependency DAG for `Stage::Names`: longest-path wave depths, bottom-up
/// critical-path priorities, transitive proc-macro usage, forward/reverse CSR adjacency, and
/// topological order.
pub(crate) struct NamesDag {
    entries: Vec<NamePlan, Global>,
    /// Direct dependencies of crate `at` (deduplicated, sorted by crate index).
    deps: NameEdges,
    /// Direct dependents of crate `g` (deduplicated, sorted by crate index).
    dependents: NameEdges,
    /// Crate indices in topological order (`deps` before `dependents`).
    topo: Vec<u32, Global>,
}

struct NameEdges {
    offsets: Vec<usize, Global>,
    items: Vec<u32, Global>,
}

impl NameEdges {
    fn get(&self, at: usize) -> Option<&[u32]> {
        let pair = self.offsets.get(at..at.checked_add(2)?)?;
        self.items.get(pair[0]..pair[1])
    }
}

impl NamesDag {
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn deps_of(&self, at: usize) -> &[u32] {
        self.deps.get(at).unwrap_or(&[])
    }

    pub(crate) fn dependents_of(&self, g: usize) -> &[u32] {
        self.dependents.get(g).unwrap_or(&[])
    }

    pub(crate) fn topo(&self) -> &[u32] {
        self.topo.as_slice()
    }

    pub(crate) fn prio(&self, at: usize) -> u32 {
        self.entries.get(at).map_or(0, |entry| entry.prio)
    }

    #[cfg(test)]
    pub(crate) fn chain_height(&self, at: usize) -> u16 {
        self.entries.get(at).map_or(0, |entry| entry.chain_height)
    }

    pub(crate) fn uses_proc_macro(&self, at: usize) -> bool {
        self.entries.get(at).map_or(false, |entry| entry.uses_proc_macro)
    }
}

/// Builds the crate DAG in `O(V + E)`: forward/reverse CSR adjacency, Kahn topological order,
/// longest-path wave depths, transitive proc-macro usage, and bottom-up critical-path priorities.
/// Returns `Err(stuck_crate)` if the graph contains a cycle (rule 18).
pub(crate) fn build_names_dag<'a, I>(
    count: usize,
    allowed: impl Fn(usize) -> bool,
    edges_of_crate: impl Fn(usize) -> I,
    is_proc_macro: impl Fn(usize) -> bool,
    frame: &'a Frame,
) -> Result<NamesDag, usize>
where
    I: IntoIterator<Item = usize>,
{
    let mut deps = NameEdges {
        offsets: Vec::with_capacity_in(count.saturating_add(1), Global),
        items: Vec::with_capacity_in(count.saturating_mul(4), Global),
    };
    let erased = blaze_own::Erased::new(frame);
    let local = erased.handle();
    let mut in_deg = blaze_scope::GuardedVec::from_iter_in(core::iter::repeat(0u32).take(count), local);
    let mut rev_deg = blaze_scope::GuardedVec::from_iter_in(core::iter::repeat(0u32).take(count), local);
    let mut row_buf = with alloc = local { crate::guarded::Scratch::<u32>::new() };
    let mut total_edges = 0usize;
    for at in 0..count {
        deps.offsets.push(deps.items.len());
        if !allowed(at) {
            continue;
        }
        row_buf.clear();
        for g in edges_of_crate(at) {
            if g < count {
                if let Ok(g_u32) = u32::try_from(g) {
                    with alloc = local { row_buf.push(g_u32); }
                }
            }
        }
        row_buf.sort_unstable();
        row_buf.dedup();
        deps.items.extend_from_slice(&row_buf);
        if let Some(slot) = in_deg.get_mut(at) {
            *slot = u32::try_from(row_buf.len()).unwrap_or(u32::MAX);
        }
        for &g_u32 in row_buf.iter() {
            if let Ok(g) = usize::try_from(g_u32) {
                if let Some(slot) = rev_deg.get_mut(g) {
                    *slot = slot.saturating_add(1);
                }
            }
        }
        total_edges = total_edges.saturating_add(row_buf.len());
    }
    deps.offsets.push(deps.items.len());

    // Build reverse CSR `dependents` in two linear passes (strictly sorted per row, zero per-row Vecs).
    let mut offsets = Vec::with_capacity_in(count.saturating_add(1), Global);
    let mut acc = 0usize;
    offsets.push(0);
    for &deg in rev_deg.iter() {
        acc = acc.saturating_add(usize::try_from(deg).unwrap_or(0));
        offsets.push(acc);
    }
    let mut cursor = blaze_scope::GuardedVec::from_iter_in(offsets.iter().take(count).copied(), local);
    let mut flat = Vec::from_elem_in(0, total_edges, Global);
    for at in 0..count {
        let Ok(at_u32) = u32::try_from(at) else { continue };
        for &g_u32 in deps.get(at).unwrap_or(&[]) {
            if let Ok(g) = usize::try_from(g_u32) {
                if let Some(pos) = cursor.get_mut(g) {
                    if let Some(dst) = flat.get_mut(*pos) {
                        *dst = at_u32;
                        *pos = pos.saturating_add(1);
                    }
                }
            }
        }
    }
    let dependents = NameEdges { offsets, items: flat };

    // Kahn topological sort + longest-path depth relaxation + transitive proc-macro usage in O(V + E).
    let mut rem = in_deg;
    let mut topo = Vec::with_capacity_in(count, Global);
    let mut entries = Vec::from_elem_in(
        NamePlan { depth: 0, has_readers: false, uses_proc_macro: false, chain_height: 1, prio: 0 },
        count,
        Global,
    );
    for g in 0..count {
        if let Some(entry) = entries.get_mut(g) {
            if !dependents.get(g).unwrap_or(&[]).is_empty() {
                entry.has_readers = true;
            }
            if is_proc_macro(g) {
                entry.uses_proc_macro = true;
            }
        }
        if rem.get(g).copied().unwrap_or(0) == 0 {
            if let Ok(g_u32) = u32::try_from(g) {
                topo.push(g_u32);
            }
        }
    }
    let mut head = 0usize;
    while let Some(&u_u32) = topo.get(head) {
        head = head.saturating_add(1);
        let Ok(u) = usize::try_from(u_u32) else { continue };
        let (next_depth, u_uses_proc_macro) = entries
            .get(u)
            .map_or((1, false), |e| (e.depth.saturating_add(1), e.uses_proc_macro));
        for &v_u32 in dependents.get(u).unwrap_or(&[]) {
            let Ok(v) = usize::try_from(v_u32) else { continue };
            if let Some(ev) = entries.get_mut(v) {
                ev.depth = ev.depth.max(next_depth);
                ev.uses_proc_macro |= u_uses_proc_macro;
            }
            if let Some(left) = rem.get_mut(v) {
                *left = left.saturating_sub(1);
                if *left == 0 {
                    topo.push(v_u32);
                }
            }
        }
    }
    if topo.len() < count {
        let stuck = rem.iter().position(|&left| left > 0).unwrap_or(0);
        return Err(stuck);
    }

    // Bottom-up Graham/Hu critical-path priority: est_weight[u] + max_{v in dependents[u]} prio[v],
    // plus exact remaining chain height (`1 + max_{v in dependents[u]} chain_height[v]`).
    // Direct fanout boosts high-fanout hubs (core, alloc, std, syn, serde, tokio) over leaves.
    for &u_u32 in topo.iter().rev() {
        let Ok(u) = usize::try_from(u_u32) else { continue };
        let rev_row = dependents.get(u).unwrap_or(&[]);
        let fanout = u32::try_from(rev_row.len()).unwrap_or(u32::MAX);
        let est_weight = 1u32.saturating_add(fanout);
        let mut max_child = 0u32;
        let mut max_chain = 0u16;
        for &v_u32 in rev_row {
            if let Ok(v) = usize::try_from(v_u32) {
                if let Some(ev) = entries.get(v) {
                    max_child = max_child.max(ev.prio);
                    max_chain = max_chain.max(ev.chain_height);
                }
            }
        }
        if let Some(eu) = entries.get_mut(u) {
            eu.chain_height = 1u16.saturating_add(max_chain);
            eu.prio = est_weight.saturating_add(max_child);
        }
    }
    Ok(NamesDag { entries, deps, dependents, topo })
}

enum Admission {
    Filed,
    Done,
}

/// A missing entry is pending. Both drivers keep this table through the request,
/// including entries whose resolution failed and therefore has no stored record.
struct Admissions(BTreeMap<Name, Admission, Global>);

impl Admissions {
    fn admit(&mut self, task: Name) -> Result<(), EngineCheckError> {
        use blaze_own::btree::Entry;
        match self.0.entry(task) {
            Entry::Vacant(pending) => {
                pending.insert(Admission::Filed);
                Ok(())
            }
            Entry::Occupied(_) => Err(EngineCheckError::Twice { task }),
        }
    }

    fn finish(&mut self, task: Name) -> Result<(), EngineCheckError> {
        match self.0.get_mut(&task) {
            Some(state @ Admission::Filed) => {
                *state = Admission::Done;
                Ok(())
            }
            Some(Admission::Done) => Err(EngineCheckError::Twice { task }),
            None => Err(EngineCheckError::Engine(blaze_engine::EngineError::Unplanned { name: task })),
        }
    }
}

/// A lazy scope reader outlives individual waves. It borrows only this append-only
/// index, never the coordinator's mutable results or the names construction world.
pub(crate) trait LiveNames: Sync {
    fn sections(&self, input: Input) -> Option<&crate::names::sections::Sections<'_>>;
}

struct LiveScope<'f> {
    key: Key,
    global: Option<GlobalScope>,
    bytes: &'f [u8],
    head_len: usize,
    sections: crate::names::sections::Sections<'f>,
}

struct LiveScopes<'f> {
    slots: &'f [(Name, bstd::sync::PublishOnce<LiveScope<'f>>)],
}

impl<'f> LiveScopes<'f> {
    fn slot(&self, name: Name) -> Option<&'f bstd::sync::PublishOnce<LiveScope<'f>>> {
        let at = self.slots.binary_search_by_key(&name, |row| row.0).ok()?;
        self.slots.get(at).map(|slot| &slot.1)
    }

    fn get(&self, name: Name) -> Option<&'f LiveScope<'f>> {
        self.slot(name)?.get()
    }

    /// Join the worker's already-prepared header and payload once in request
    /// memory. An aligned, stable slice also serves consumers of whole records.
    fn publish(&self, name: Name, key: Key, head: &[u8], payload: &[u8], global: Option<GlobalScope>, frame: &'f Frame) -> Result<&'f [u8], CliError> {
        let slot = self.slot(name).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::WorldCrates, key: name })?;
        let align = blaze_drive::record::PAYLOAD_ALIGN;
        let size = head.len().checked_add(payload.len()).and_then(|len| len.checked_add(align - 1))
            .filter(|&len| isize::try_from(len).is_ok())
            .ok_or_else(|| CliError::Text { what: "a live CrateScope record exceeded the address space" })?;
        let mut buffer = Vec::<u8, _>::try_with_capacity_in(size, frame)
            .map_err(|_| CliError::Text { what: "the live CrateScope record exceeded its frame" })?;
        let pad = buffer.as_ptr().align_offset(align);
        buffer.resize(pad, 0u8);
        buffer.extend_from_slice(head);
        buffer.extend_from_slice(payload);
        let invalid = || CliError::Text { what: "invalid bounds in the live CrateScope record" };
        let bytes: &'f [u8] = buffer.into_bump_slice().get(pad..).ok_or_else(invalid)?;
        let head_len = head.len();
        let sections = crate::names::sections::sections(bytes.get(head_len..).ok_or_else(invalid)?)
            .map_err(|_| CliError::Text { what: "the newly resolved CrateScope payload has invalid sections" })?;
        slot.set(LiveScope { key, global, bytes, head_len, sections }).map_err(|_| EngineCheckError::Twice { task: name })?;
        bytes.get(..head_len).ok_or_else(invalid)
    }
}

impl LiveNames for LiveScopes<'_> {
    fn sections(&self, input: Input) -> Option<&crate::names::sections::Sections<'_>> {
        self.get(input.name).filter(|scope| scope.key == input.at).map(|scope| &scope.sections)
    }
}

#[derive(Clone, Copy)]
struct GlobalScope {
    key: Key,
    hit: bool,
}

#[derive(Default)]
struct Probe {
    global: Option<GlobalScope>,
    resolved: Option<blaze_own::Box<Resolved, SharedAlloc<'static>>>,
}

/// Crate keys cover the sealed pack or lock checksum, feature set, cfg and
/// dependency keys. Include each settled input as well: an unchanged crate
/// may acquire different generated files or different exports from a dependency.
#[expect(clippy::too_many_arguments, reason = "all semantic inputs of a closed Names job")]
fn probe_scope(
    cx: &Cx,
    store: &mut dyn crate::store::Store<'_>,
    handles: &Handles<'_, '_>,
    task: &EngineTask,
    krate: &blaze_world::Crate<'_>,
    env: blaze_scope::crate_env::EnvFacts<'_>,
    target: u128,
    deps: &[Dependency<'_>],
    script: Option<(Input, bool)>,
    module: Option<(Input, bool)>,
) -> Result<Probe, CliError> {
    use blaze_build::compiled_world::{GlobalShardKey, target_triple_hash};
    if !matches!(env.seen, blaze_scope::crate_env::SeenRoot::Package) || krate.member {
        return Ok(Probe::default());
    }
    let mut source = blaze_ids::Hasher::new("blaze-cli closed crate Names inputs");
    source.id(&task.key.0).id(&task.planned.source).id(&krate.input.key.0)
        .update(&[handles.unsafe_policy.tag(), u8::from(script.is_some()), u8::from(module.is_some())])
        .part(env.crate_name.as_bytes()).opt_part(env.bin)
        .opt_part(env.package.map(|(name, _)| name)).opt_part(env.package.map(|(_, version)| version))
        .part(env.bin_exes.joined().as_bytes())
        .update(&[u8::from(env.build_script), u8::from(env.test_or_bench), u8::from(env.meta.is_some())]);
    if let Some(meta) = env.meta {
        for value in meta.values() {
            source.part(value.as_bytes());
        }
    }
    for (input, absent) in deps.iter().map(|dep| (dep.input, dep.absent)).chain(script).chain(module) {
        if absent || input.out == work::failed_out() {
            return Ok(Probe::default());
        }
        source.update(&[input.name.kind.wire_byte()]).id(&input.name.subject).id(&input.at.0).id(&input.out);
    }
    let key = Key(GlobalShardKey {
        source_content_hash: source.finish(),
        target_triple_hash: match krate.side {
            blaze_world::Side::Target => target,
            blaze_world::Side::Macro => target_triple_hash("wasm32-wasip1"),
        },
        cfg_hash: krate.input.key.0.fingerprint().0,
        semantic_producer_id: handles.producers.get::<blaze_ids::producer::Names>().id().fingerprint().0,
    }.store_id());
    let kept = handles.env.heap.shared();
    let resolved = crate::engine_check::global_names::probe(cx, store, key, task, kept)?
        .map(|scope| blaze_own::Box::new_in(scope, kept));
    Ok(Probe { global: Some(GlobalScope { key, hit: resolved.is_some() }), resolved })
}

/// The summary is addressed by the full Names generation. The format fixes both
/// counts at one and binds the two content addresses to that generation.
fn api_summary_key(generation: Key) -> Key {
    Key(ContentId::of("blaze-cli Names API summary 1", &generation.0.0))
}

fn api_summary_bytes(generation: Key, summary: CrateApiSummary) -> [u8; 112] {
    let mut bytes = [0u8; 112];
    bytes[..8].copy_from_slice(b"BZNAS001");
    bytes[8..12].copy_from_slice(&summary.api_item_count.to_le_bytes());
    bytes[12..16].copy_from_slice(&summary.priv_item_count.to_le_bytes());
    bytes[16..48].copy_from_slice(&summary.api_digest.0);
    bytes[48..80].copy_from_slice(&summary.priv_digest.0);
    let checksum = blaze_ids::Hasher::new("blaze-cli Names API summary bytes 1")
        .id(&generation.0).update(&bytes[..80]).finish();
    bytes[80..].copy_from_slice(&checksum.0);
    bytes
}

fn read_api_summary(generation: Key, bytes: &[u8]) -> Result<CrateApiSummary, CliError> {
    let invalid = || CliError::Text { what: "invalid or mismatched Names API summary for this generation" };
    let bytes: &[u8; 112] = bytes.try_into().map_err(|_| invalid())?;
    let summary = CrateApiSummary {
        api_digest: ContentId(bytes[16..48].try_into().map_err(|_| invalid())?),
        priv_digest: ContentId(bytes[48..80].try_into().map_err(|_| invalid())?),
        api_item_count: 1,
        priv_item_count: 1,
    };
    if summary.api_digest == summary.priv_digest || *bytes != api_summary_bytes(generation, summary) {
        return Err(invalid());
    }
    Ok(summary)
}

struct NamesSidecars<'f> {
    /// A dependent can run before the producer's records are flushed.
    pending: BTreeMap<Key, CrateShardSplit<Global>, Global>,
    /// Records written or reused in this request, pinned beside the answer.
    keys: Vec<Key, &'f Frame>,
}

impl NamesSidecars<'_> {
    /// A freshly sealed generation already has a stable aligned BZCS in the live
    /// store. Keep the normal reader's cache, copy accounting and test probes.
    fn mapped_exports<'j>(
        &self, input: Input, bytes: &'j [u8], krate: &'j str,
        early_digest: Option<ContentId>, view: &blaze_engine::View<'_, '_>,
    ) -> (LazyExports<'j>, bool) {
        if let Some(split) = self.pending.get(&input.at) {
            let mut lazy = LazyExports::new(bytes, krate, early_digest);
            lazy.api_digest = Some(split.summary.api_digest);
            return (lazy, true);
        }
        let digest = view.cell(&CellId { of: input.name, cell: EXPORTS });
        let defined = digest != blaze_drive::key::ABSENT && usable_exports(bytes);
        (LazyExports::new(bytes, krate, early_digest.or_else(|| defined.then_some(digest))), defined)
    }

    fn upstream<'j>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'_>,
        input: Input,
        krate: &'j str,
        frame: &'j Frame,
        read: &mut EngineRecords<'_>,
        view: &blaze_engine::View<'_, '_>,
    ) -> Result<Option<(&'j LazyExports<'j>, bool)>, CliError> {
        if self.pending.contains_key(&input.at) { return Ok(None) }
        let key = api_summary_key(input.at);
        let Some(record) = store.get(cx, key)? else { return Ok(None) };
        let summary = read_api_summary(input.at, record.bytes)?;
        // Another checkout may have published the same generation since this
        // answer was written. Never register a reader of an undefined cell.
        let digest = view.cell(&CellId { of: input.name, cell: API_SHARD });
        let defined = digest != blaze_drive::key::ABSENT;
        if defined && digest != summary.api_digest {
            return Err(CliError::Text { what: "the Names API cell disagrees with its generation summary" });
        }
        let api = store.get(cx, Key(summary.api_digest))?
            .ok_or_else(|| CliError::Text { what: "a persisted Names summary references a missing API shard" })?;
        let mounted = global::mount_upstream_api(summary, |id| {
            (id == summary.api_digest).then_some(api.bytes)
        }, frame)?;
        self.keys.extend([key, Key(summary.api_digest), Key(summary.priv_digest)]);
        read.add_by_need(crate::front_load::ByNeedCounts {
            asks: 2, opened: 2, bytes: (record.bytes.len() + api.bytes.len()).widen_to::<u64>(),
        });
        let mut lazy = LazyExports::new(mounted.exports, krate, None);
        lazy.api_digest = Some(mounted.summary.api_digest);
        Ok(Some((frame.alloc(lazy), defined)))
    }
}

fn prepares_error(error: blaze_mem::MemError) -> CliError {
    CliError::Pool(bstd::task::TaskError {
        scope: "Names",
        task: "reserve the shared macro and outline cache",
        why: bstd::task::TaskWhy::Failed(error.to_string()),
    })
}

/// The stage over one command's names world.
pub(crate) struct NamesStage<'f> {
    pub(crate) names: Option<Names<'f>>,
    crate_names: Vec<Name, &'f Frame>,
    dispatch_ranks: Vec<u64, Global>,
    plan: core::cell::OnceCell<NamesDag>,
    admissions: Admissions,
    live: &'f LiveScopes<'f>,
    closed: &'f [bool],
    global_pending: Vec<crate::engine_check::global_names::Fresh, Global>,
    target: Option<u128>,
    failed_out: ContentId,
    /// Each crate entered so far, by name: its key and out, `None` when it failed.
    made: Vec<(Name, Option<(Key, ContentId)>), &'f Frame>,
    /// Each crate's result, in the order entered.
    pub(crate) results: blaze_build_script::guarded::GuardedVec<'f, Published<'f>>,
    /// What the phases' frames held, for the profile's memory lines (engine_memory.rs).
    pub(crate) memory: crate::engine_memory::NamesMemory,
    /// Wave-0 pre-pass and Kahn forward-wake parallelism stats (`names_parallel_preparse_ms`,
    /// `names_max_in_flight`, `names_avg_parallelism`).
    pub(crate) parallel_stats: engine_outlines::NamesParallelStats,
    /// `--names-oracle` ([`NamesOracle`]): each crate's comparison, sorted by crate name (rule
    /// 25: the lines listed are the same whichever order the crates finished in).
    oracle: Vec<OracleCrate, &'f Frame>,
    /// The crates filed with no comparison: failed or refused before their check reported.
    oracle_missed: Vec<Name, &'f Frame>,
    /// What each crate whose names answered this command said of the files found (D161), sorted
    /// by its task's name: read once by engine_check.rs `serve_found`, after the last names phase.
    found: Vec<FoundBy, Global>,
    /// Pending `BSD1` semantic dependency-prefix CAS puts for entered member `CrateScope` tasks,
    /// flushed in [`NamesStage::put_semantic_deps`] rather than `made.extras.records` so
    /// `CrateScope`'s `index_beside` matches `engine_answer_rows::scope_owned_keys_into` (rule 21).
    semantic_deps_pending: std::vec::Vec<(Key, std::vec::Vec<u8>)>,
    sidecars: NamesSidecars<'f>,
}

/// The phase-independent handles a names phase reads.
pub(crate) struct Handles<'h, 'f> {
    pub(crate) root: &'h Dir<ReadWrite>,
    pub(crate) lock: Option<&'f blaze_manifest::lock::Lock<'static>>,
    pub(crate) members: Option<&'h [crate::graph::CheckoutDir]>,
    pub(crate) env: &'h FetchEnv<'h>,
    pub(crate) producers: blaze_ids::producer::Producers,
    pub(crate) probes: crate::scripts::CommandProbes<'h>,
    pub(crate) side: Option<&'h crate::proc_runner::MacroSide<'h, 'h, 'f>>,
    pub(crate) reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    pub(crate) elided_macros: &'h [ContentId],
    pub(crate) outlined: &'h [Outlined<'h>],
    pub(crate) workers: core::num::NonZeroU32,
    /// Where each crate's resolution says it runs (engine_status.rs).
    pub(crate) board: &'h crate::engine_status::Board<'h>,
    /// Whether each crate's names are decided twice and compared (D158 step 1, [`NamesOracle`]).
    pub(crate) oracle: NamesOracle,
    /// The stamps the request's walk probed its files by (sweep.rs `FromMeta`): a file a crate's
    /// names find is probed by them too ([`Job::run`], engine_check.rs `outline_found`).
    pub(crate) stamps: crate::sweep::FromMeta,
    /// A test's plants for those outlines, read on the command's thread.
    pub(crate) plants: crate::engine_check::OutlinePlants,
    /// The found files the walk took from the last answer's places, sorted by name
    /// (engine_check.rs `PLACE_FOUND`): a crate's names say which of them they read now.
    pub(crate) found: &'h [(Name, blaze_engine::pages::FilePlace)],
    /// Policy governing `unsafe`, FFI/ABI escapes, and `asm!` in non-blessed crates (Stage 1).
    pub(crate) unsafe_policy: crate::names::UnsafePolicy,
}

/// What a crate's names worker is handed to serve the files its crate finds (D161,
/// [`Job::run`]): [`Handles`]' stamps, plants and found files.
#[derive(Clone, Copy)]
struct Serve<'j> {
    stamps: crate::sweep::FromMeta,
    plants: crate::engine_check::OutlinePlants,
    found: &'j [(Name, blaze_engine::pages::FilePlace)],
}

impl<'h> Handles<'h, '_> {
    fn serve(&self) -> Serve<'h> {
        Serve { stamps: self.stamps, plants: self.plants, found: self.found }
    }
}

/// What one crate's names said of the files found (D161), filed with its result
/// ([`NamesStage::found`]): each found file of the walk's it read (by name, sorted), and each
/// file it read that no outline held, outlined on its worker with the slot's probe. Kept for
/// every crate whose names ran and answered: a crate with none says it read none.
pub(crate) struct FoundBy {
    /// The crate's `CrateScope` task.
    pub(crate) unit: Name,
    pub(crate) read: SVec<'static, Name>,
    pub(crate) outlined: SVec<'static, Outlined<'static>>,
    /// Each of `outlined`'s slot, its probe and whether a module names it (its place's
    /// [`crate::engine_check::PLACE_MODULE`]), in the same order: the leaf rows the next
    /// request's sweep proves them unchanged by (sweep.rs `opened`).
    pub(crate) probes: SVec<'static, (SVec<'static, u8>, crate::sweep::Probed, bool)>,
}

/// D158 step 1: D116's equality check run by the command. Each `CrateScope` task decides every
/// cell its whole solve decided a second time, on demand (blaze-scope cells/decide.rs `check`),
/// and compares every name its written scopes answer with the module-grain records' lookup
/// (cells/agree.rs `links_agree`); the crate's answer is the whole solve's either way. Given by
/// the command's edge (`--names-oracle`, main.rs), never by the environment (rule 75).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NamesOracle {
    /// The command's default: decided once.
    Off,
    /// `--names-oracle`.
    On,
    /// `--names-oracle --block-scopes=bodies` (D189 step 4, proof 3): `On`, and each crate is
    /// solved again under both block-scope strategies with its impl tables compared (blaze-scope
    /// crate_scope.rs `block_scopes_differential`; names/scope.rs).
    Blocks,
    /// The oracle's control (rule 23, names_oracle_tests.rs): the on-demand decision planted
    /// wrong (blaze-scope task/fill.rs `DecidePlant::CachesOpenCycle`); the whole solve, and so
    /// the answer, as `On`'s.
    #[cfg(test)]
    Planted,
}

impl NamesOracle {
    pub(crate) fn on(self) -> bool {
        self != NamesOracle::Off
    }

    /// Whether D189's block-scopes differential runs per crate.
    pub(crate) fn blocks(self) -> bool {
        self == NamesOracle::Blocks
    }

    /// The plant a crate's resolution hands its on-demand decision.
    pub(crate) fn plant(self) -> blaze_scope::task::DecidePlant {
        match self {
            NamesOracle::Off | NamesOracle::On | NamesOracle::Blocks => blaze_scope::task::DecidePlant::None,
            #[cfg(test)]
            NamesOracle::Planted => blaze_scope::task::DecidePlant::CachesOpenCycle,
        }
    }
}

/// The most disagreement lines one run lists, by crate name, each crate's kept lines together
/// (at most 8 cells and its names-records line); the rest are counted (rule 18). Sized to list
/// every disagreeing crate of a run with its first cells (each line is formatted in the
/// request's frame, about 1 KiB): at 20, tempo's 23 crates (21 Nov 05:33) printed 20 lines and
/// hid 3 crates' evidence.
pub(crate) const ORACLE_LISTED: usize = 512;

/// One crate's comparison (names/scope.rs `FilePar::decided`), owned on the request's heap.
pub(crate) struct OracleCrate {
    pub(crate) krate: blaze_own::String<SharedAlloc<'static>>,
    /// Cells the whole solve decided, each decided again on demand.
    pub(crate) cells: u64,
    /// Cells whose two decisions differ, summed over decide.rs's forward, backward and text
    /// passes (one cell can count in more than one pass).
    pub(crate) differences: u64,
    /// Decisions on demand that waited on a call not grown (`Decided::Wait`).
    pub(crate) waits: u64,
    /// Reads the forward pass logged: the work its asks did.
    pub(crate) hops: u64,
    /// The crate's modules (walked and made).
    pub(crate) modules: u64,
    pub(crate) links: OracleLinks,
    /// Each disagreement kept (decide.rs keeps a crate's first 8 cells; agree.rs stops at its
    /// first), as a line naming the crate, module, namespace, name and both answers.
    pub(crate) lines: std::vec::Vec<blaze_own::String<SharedAlloc<'static>>, SharedAlloc<'static>>,
    /// `--block-scopes=bodies` (D189): the crate's block-scopes differential, summed; `None`
    /// without the flag.
    pub(crate) blocks: Option<blaze_scope::body_scope::BlocksTally>,
    /// Its verdict line when the crate differs or its differential did not run.
    pub(crate) blocks_line: Option<blaze_own::String<SharedAlloc<'static>>>,
}

impl OracleCrate {
    /// Cells that differ plus a names-records disagreement.
    pub(crate) fn disagreements(&self) -> u64 {
        self.differences + u64::from(matches!(self.links, OracleLinks::Differ))
    }
}

/// What agree.rs's comparison of the written scopes with the module-grain records said.
#[derive(Clone, Copy, Debug)]
pub(crate) enum OracleLinks {
    /// The comparison did not report (the crate's check gave no `links`).
    NotRun,
    /// Every name compared agreed: `names` lookups of `modules` modules; `capped` glob-reached
    /// names not asked (agree.rs `MAX_GLOB_SOURCES`, `MAX_GLOB_NAMES`).
    Agreed { modules: u64, names: u64, capped: u64 },
    /// The first disagreement (agree.rs stops at it), in the crate's lines.
    Differ,
}

/// The run's sums over every crate compared.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct OracleTotals {
    /// Crates compared.
    pub(crate) crates: u64,
    /// Crates entered whose check did not report: failed, refused, or their check stopped.
    pub(crate) not_compared: u64,
    pub(crate) cells: u64,
    pub(crate) differences: u64,
    pub(crate) waits: u64,
    pub(crate) hops: u64,
    pub(crate) modules: u64,
    /// agree.rs: names compared, glob-reached names not asked, crates that disagreed.
    pub(crate) link_names: u64,
    pub(crate) link_capped: u64,
    pub(crate) link_differ: u64,
    /// `--block-scopes=bodies` (D189): the differential's sums; `None` without the flag.
    pub(crate) blocks: Option<blaze_scope::body_scope::BlocksTally>,
}

impl OracleTotals {
    pub(crate) fn disagreements(&self) -> u64 {
        self.differences + self.link_differ
    }

    /// The typed reason an oracle run fails (rule 61: never a pass for a check that did not
    /// run). A crate not compared (failed or refused before its check) is counted and named,
    /// and fails the run only when no crate at all was compared.
    pub(crate) fn finding(&self) -> Option<OracleFinding> {
        if self.disagreements() > 0 {
            Some(OracleFinding::Disagreed { cells: self.differences, links: self.link_differ })
        } else if let Some(b) = self.blocks.filter(|b| !b.agrees()) {
            Some(OracleFinding::Blocks { differ: b.differ, failed: b.failed })
        } else if self.crates == 0 {
            Some(OracleFinding::NoneCompared)
        } else {
            None
        }
    }
}

/// Why `--names-oracle` exits nonzero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OracleFinding {
    /// The two decisions differ: `cells` cell differences, `links` crates whose names records
    /// answered a name otherwise.
    Disagreed { cells: u64, links: u64 },
    /// No `CrateScope` task reported its check.
    NoneCompared,
    /// `--block-scopes=bodies` (D189): `differ` crates' impl tables differ under the two
    /// block-scope strategies (or a held body was refused); `failed` crates' differential did
    /// not run.
    Blocks { differ: u64, failed: u64 },
}

impl core::fmt::Display for OracleFinding {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            OracleFinding::Disagreed { cells, links } => write!(f, "names oracle: the whole solve and the on-demand decision disagree ({cells} cell difference(s), {links} crate(s) whose names records answer otherwise; D116, D158)"),
            OracleFinding::NoneCompared => write!(f, "names oracle: no crate was compared (no `CrateScope` task reported its check; D158)"),
            OracleFinding::Blocks { differ, failed } => write!(f, "names oracle: the block-scopes differential: {differ} crate(s) differ and {failed} did not run (D189)"),
        }
    }
}

impl<'f> NamesStage<'f> {
    pub(crate) fn new(names: Names<'f>, frame: &'f Frame) -> NamesStage<'f> {
        // From the crate list: no world is made to plan (names.rs `made_or_make`).
        let list = names.list();
        let mut crate_names = Vec::with_capacity_in(blaze_world::crate_list::CrateGraph::len(list), frame);
        crate_names.extend((0..blaze_world::crate_list::CrateGraph::len(list)).map(|r| blaze_drive::key::crate_scope_name(&list.key(r))));
        let slots = frame.alloc_slice_fill_with(crate_names.len(), |at| (crate_names[at], bstd::sync::PublishOnce::new()));
        slots.sort_unstable_by_key(|row| row.0);
        let live = frame.alloc(LiveScopes { slots });
        let closed = frame.alloc_slice_fill_with(crate_names.len(), |_| false);
        for unit in crate::engine_seeds::crates_unasked(list) {
            if unit.closed {
                if let Some(at) = list.find(unit.key) {
                    if let Some(slot) = closed.get_mut(at) {
                        *slot = unit.toolchain || list.public(at);
                    }
                }
            }
        }
        NamesStage { names: Some(names), crate_names, dispatch_ranks: Vec::new_in(Global), plan: core::cell::OnceCell::new(), admissions: Admissions(BTreeMap::new_in(Global)), live, closed, global_pending: Vec::new_in(Global), target: None, failed_out: work::failed_out(), made: Vec::new_in(frame), results: blaze_build_script::guarded::GuardedVec::new_in(frame.arena().alloc()), memory: crate::engine_memory::NamesMemory::new(), parallel_stats: engine_outlines::NamesParallelStats::default(), oracle: Vec::new_in(frame), oracle_missed: Vec::new_in(frame), found: Vec::new_in(Global), semantic_deps_pending: std::vec::Vec::new(), sidecars: NamesSidecars { pending: BTreeMap::new_in(Global), keys: Vec::new_in(frame) } }
    }

    pub(crate) fn set_target(&mut self, triple: &str) {
        self.target = Some(blaze_build::compiled_world::target_triple_hash(triple));
    }

    /// Only worker selection uses the cross-stage rank. Filing keeps the engine's stable order.
    pub(crate) fn set_dispatch_ranks(&mut self, rank: impl Fn(Name) -> Option<u64>) {
        self.dispatch_ranks.clear();
        self.dispatch_ranks.extend(self.crate_names.iter().map(|&name| rank(name).unwrap_or(0)));
    }

    pub(crate) fn release_construction(&mut self) {
        drop(self.plan.take());
        self.dispatch_ranks = Vec::new_in(Global);
        self.admissions.0 = BTreeMap::new_in(Global);
        self.found = Vec::new_in(Global);
        if let Some(names) = self.names.as_mut() {
            names.release_construction();
        }
    }

    #[cfg(test)]
    pub(crate) fn construction_live(&self) -> bool {
        self.plan.get().is_some()
            || !self.admissions.0.is_empty()
            || self.found.capacity() != 0
            || self.names.as_ref().is_some_and(|names| names.made().is_some())
    }

    /// What each crate whose names answered this command said of the files found (D161,
    /// [`FoundBy`]), sorted by its task's name.
    pub(crate) fn found(&self) -> &[FoundBy] {
        &self.found
    }

    /// Drops the per-crate found-file outlines and probes once `serve_found` has applied them.
    pub(crate) fn clear_found(&mut self) {
        self.found.clear();
    }

    /// The oracle's sums over every crate filed.
    pub(crate) fn oracle_totals(&self) -> OracleTotals {
        let mut t = OracleTotals { crates: self.oracle.len().widen_to::<u64>(), not_compared: self.oracle_missed.len().widen_to::<u64>(), ..OracleTotals::default() };
        for one in self.oracle.iter() {
            t.cells += one.cells;
            t.differences += one.differences;
            t.waits += one.waits;
            t.hops += one.hops;
            t.modules += one.modules;
            match one.links {
                OracleLinks::NotRun => {}
                OracleLinks::Agreed { names, capped, .. } => {
                    t.link_names += names;
                    t.link_capped += capped;
                }
                OracleLinks::Differ => t.link_differ += 1,
            }
            if let Some(b) = one.blocks {
                t.blocks.get_or_insert_default().add(b);
            }
        }
        t
    }

    /// The block-scopes differential's first [`ORACLE_LISTED`] verdict lines (D189), by crate
    /// name, apart from the cells' lines, and how many more were not listed.
    pub(crate) fn blocks_listed(&self) -> (impl Iterator<Item = &str>, u64) {
        let kept = self.oracle.iter().filter(|one| one.blocks_line.is_some()).count();
        (self.oracle.iter().filter_map(|one| one.blocks_line.as_ref().map(|line| line.as_str())).take(ORACLE_LISTED), kept.saturating_sub(ORACLE_LISTED).widen_to::<u64>())
    }

    /// The run's first [`ORACLE_LISTED`] disagreements, by crate name, and how many more were
    /// counted than listed (past [`ORACLE_LISTED`], or past what one crate's check keeps).
    pub(crate) fn oracle_listed(&self) -> (impl Iterator<Item = &str>, u64) {
        let kept: u64 = self.oracle.iter().map(|one| one.lines.len().widen_to::<u64>()).sum();
        let listed = kept.min(ORACLE_LISTED.widen_to::<u64>());
        let total = self.oracle_totals().disagreements();
        (self.oracle.iter().flat_map(|one| one.lines.iter().map(|line| line.as_str())).take(ORACLE_LISTED), total.saturating_sub(listed))
    }

    /// The crates filed with no comparison, by name.
    pub(crate) fn oracle_missed(&self) -> impl Iterator<Item = &str> {
        let names = self.names.as_ref();
        self.oracle_missed.iter().map(move |name| {
            names.and_then(|names| names.crate_at(name.subject).map(|at| names.crate_label(at).0)).unwrap_or("?")
        })
    }

    /// The profile's oracle lines: the totals, D116's counts, then one line a crate.
    pub(crate) fn oracle_profile(&self, text: &mut impl core::fmt::Write) {
        use core::fmt::Write as _;
        let t = self.oracle_totals();
        // A full frame cuts the profile short where it stood (as engine_check.rs `profile_text`).
        let _ = writeln!(text, "names oracle (D158 step 1, D116): {} crate(s) compared, {} not compared; {} cell(s) compared, {} difference(s); {} name(s) compared against the names records ({} glob-reached not asked), {} crate(s) disagreeing", t.crates, t.not_compared, t.cells, t.differences, t.link_names, t.link_capped, t.link_differ);
        let _ = writeln!(text, "names oracle counts: {} wait(s) on calls not grown, {} hop(s) for {} cell(s) ({} per hundred cells), {} module(s); contradictions, reruns, cycle groups and modules loaded per ask are not counted by decide.rs", t.waits, t.hops, t.cells, (t.hops * 100).checked_div(t.cells).unwrap_or(0), t.modules);
        // `--block-scopes=bodies` (D189): the summed tally, its own line (BlocksTally's Display,
        // with "modules made for body solves: N; bodies: M").
        if let Some(blocks) = t.blocks {
            let _ = writeln!(text, "names oracle {blocks}");
        }
        for one in self.oracle.iter() {
            let _ = write!(text, "names oracle crate `{}`: {} cell(s), {} difference(s), {} wait(s), {} hop(s), {} module(s); names records: ", one.krate, one.cells, one.differences, one.waits, one.hops, one.modules);
            let _ = match one.links {
                OracleLinks::NotRun => writeln!(text, "not run"),
                OracleLinks::Agreed { modules, names, capped } => writeln!(text, "{names} agreed over {modules} module(s), {capped} capped"),
                OracleLinks::Differ => writeln!(text, "disagreed"),
            };
            if let Some(blocks) = one.blocks {
                let _ = writeln!(text, "names oracle crate `{}`: {blocks}", one.krate);
            }
            if let Some(line) = one.blocks_line.as_ref() {
                let _ = writeln!(text, "names oracle crate `{}`: {}", one.krate, line.as_str());
            }
        }
        for krate in self.oracle_missed() {
            let _ = writeln!(text, "names oracle crate `{krate}`: not compared");
        }
    }

    pub(crate) fn dag(&self) -> Option<&NamesDag> {
        self.plan.get()
    }

    pub(crate) fn crate_name(&self, at: usize) -> Option<Name> {
        self.crate_names.get(at).copied()
    }

    pub(crate) fn prio(&self, name: Name) -> u32 {
        self.names
            .as_ref()
            .and_then(|names| names.crate_at(name.subject))
            .and_then(|at| self.plan.get().map(|dag| dag.prio(at)))
            .unwrap_or(0)
    }

    pub(crate) fn feeds_names(&self, name: Name) -> bool {
        self.names
            .as_ref()
            .and_then(|names| names.crate_at(name.subject))
            .and_then(|at| self.plan.get()?.entries.get(at))
            .map_or(false, |entry| entry.has_readers)
    }

    /// A standing dependency can still change when one of its own producers publishes.
    /// Follow the same crate and sysroot edges that a resolution will read.
    pub(crate) fn producers_ready(&self, name: Name, pending: &mut dyn FnMut(Name) -> bool, walk: &mut ProducerWalk<'_>) -> bool {
        let Some(names) = self.names.as_ref() else { return true };
        let Some(at) = names.crate_at(name.subject) else { return true };
        let list = names.list();
        // Each crate's inputs are visited once per frontier, even when every crate of
        // a Names wave shares the same sysroot. `plan` already checked the edges for cycles.
        walk.ready.resize(blaze_world::crate_list::CrateGraph::len(list), (0, false));
        walk.post.clear();
        walk.post.push((at, false));
        while let Some((index, expanded)) = walk.post.pop() {
            let Some(&(generation, _)) = walk.ready.get(index) else { return false };
            if generation == walk.generation { continue; }
            let edges = || edges_listed(list, index);
            let settled = if expanded {
                edges().all(|g| walk.ready.get(g) == Some(&(walk.generation, true)))
            } else if names.script_of(index).map_or(false, &mut *pending)
                || macro_module_of(list, index).map_or(false, &mut *pending)
                || edges().any(|g| self.crate_names.get(g).map_or(true, |&name| pending(name)))
            {
                false
            } else {
                walk.post.push((index, true));
                walk.post.extend(edges().filter(|&g| walk.ready.get(g).map_or(true, |entry| entry.0 != walk.generation)).map(|g| (g, false)));
                continue;
            };
            let Some(slot) = walk.ready.get_mut(index) else { return false };
            *slot = (walk.generation, settled);
        }
        walk.ready.get(at) == Some(&(walk.generation, true))
    }

    /// One `CrateScope` task a crate of the world (or the active scoped closure), at its depth
    /// (sorted by name).
    pub(crate) fn plan<'h>(&self, scoped: Option<&crate::engine_check::ScopedUnits>, alloc: SharedAlloc<'h>, _frame: &Frame) -> Result<SVec<'h, Planned>, CliError> {
        let names = self.names.as_ref().ok_or_else(|| CliError::Text { what: "the names world, made by the planner, is gone (engine_names.rs `plan`)" })?;
        // Planned from the crate list: no world is made to plan (names.rs `made_or_make`).
        let list = names.list();
        let count = blaze_world::crate_list::CrateGraph::len(list);
        let scratch = Frame::new(Tag::Nameres)
            .map_err(|_| CliError::Text { what: "the names planner's scratch frame could not be reserved" })?;
        let dag = build_names_dag(
            count,
            |at| scoped.map_or(true, |s| s.allows(at)),
            |at| edges_listed(list, at),
            |at| blaze_world::crate_list::CrateGraph::proc_macro(list, at),
            &scratch,
        )
        .map_err(|stuck| EngineCheckError::Cycle { krate: blaze_drive::key::crate_scope_name(&list.key(stuck)) })?;
        let mut planned = SVec::new_in(alloc);
        for (name, source) in crate::names::parts(names).iter() {
            let at = names.crate_at(name.subject).ok_or(EngineCheckError::MissingEntry { task: *name, table: Table::WorldCrates, key: *name })?;
            if scoped.map_or(false, |s| !s.allows(at)) {
                continue;
            }
            let depth = dag.entries.get(at).map_or(0, |entry| entry.depth);
            planned.push(Planned { name: *name, phase: Phase::new(Stage::Names, depth), source: *source, file: *name });
        }
        planned.sort_unstable_by_key(|one| one.name);
        self.plan.set(dag).map_err(|_| CliError::Text { what: "the Names consumer index was planned twice (engine_names.rs)" })?;
        Ok(planned)
    }

    /// One names phase: every task entered once, its result in `buffer`, each resolution's
    /// time on its worker in `times`.
    #[expect(clippy::too_many_arguments, reason = "the phase loop's handles, each named")]
    pub(crate) fn run_phase<'a, 'r>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        read: &mut EngineRecords<'r>,
        view: blaze_engine::View<'_, '_>,
        handles: &Handles<'_, 'f>,
        tasks: &[EngineTask],
        buffer: &mut Buffer<'a>,
        times: &mut crate::engine_times::Times,
        alloc: SharedAlloc<'a>,
        frame: &'f Frame,
    ) -> Result<(), CliError> {
        let cx = cx.span("engine: one names phase");
        let own = Frame::with_reserve(crate::names::SCOPE_JOBS, Tag::Nameres)
            .map_err(|_| CliError::Text { what: "a names phase's frame could not be reserved" })?;
        let erased = blaze_own::Erased::new(&own);
        let wave = erased.handle();
        let dag = self.plan.get();
        let names = self.names.as_ref().ok_or_else(|| CliError::Text { what: "the names world is gone (engine_names.rs `run_phase`)" })?;
        // A names task runs: the world is made now if no task made it yet (one a request, under
        // the span "names: make the world (needed by a names task)"); a world that cannot be
        // made stops the request by a typed error (rule 3).
        let made = match names.made_or_make(&cx, handles.root, store, handles.env, crate::names::NeededBy::NamesTask)? {
            Ok(made) => made,
            Err(why) => return Err(EngineCheckError::NamesWorld(why).into()),
        };
        let mut runner_cache: Option<Result<Option<&'static crate::proc_runner::ProcRunner<'static>>, &'f str>> = None;
        let world = made.world();
        let crates = world.crates.as_slice();
        let all = world.sysroot;
        let packs = made.packs(&handles.env.fs);
        let corrected = world.texts.corrected();
        let outlined = handles.outlined;
        let root = handles.root;
        let clock = &handles.env.clock;
        let home_root = handles.env.home_root();
        let board = handles.board;
        let workers = handles.workers;
        let kept = handles.env.heap.shared();
        let preparsed = engine_outlines::PreparsedOutlines::new(kept);
        let mut target_crates = blaze_scope::GuardedVec::new_in(kept.local());
        target_crates.reserve(tasks.len());
        for task in tasks.iter() {
            if let Some(at) = names.crate_at(task.planned.name.subject) {
                if !*self.closed.get(at).ok_or(CliError::Text { what: "invalid Names target crate index" })? {
                    target_crates.push(at);
                }
            }
        }
        let preparse_outcome = engine_outlines::preparse_world_outlines(
            &cx,
            crates,
            &target_crates,
            packs,
            corrected,
            root,
            outlined,
            workers,
            clock,
            &preparsed,
            kept,
        )?;
        let lpt_heights = dag.map(|d| engine_outlines::reweight_critical_heights(d, &preparse_outcome.crate_source_bytes));
        let shared_prepares = crate::names::SharedPrepares::with_outlines(kept, preparsed.share()).map_err(prepares_error)?;
        let oracle = handles.oracle;
        let serve = handles.serve();
        let unsafe_policy = handles.unsafe_policy;
        let failed_out = self.failed_out;
        let mut exports = ReadExports { read, route: crate::engine_memory::route_now() };
        let phase_snap = store.snapshot()?;
        let mut stack = with alloc = wave { crate::guarded::Scratch::new() };
        let mut scratch = blaze_scope::GuardedVec::new_in(wave);
        let mut answered = blaze_scope::GuardedVec::new_in(wave);
        answered.reserve(tasks.len());
        // Build a Kahn priority scheduler over this phase's tasks ordered by Graham/Hu
        // Critical-Path + LPT source bytes (Rule 100: heaviest/deepest crates dispatch first).
        // `run_phase` receives one already-unblocked wave whose upstream exports live in `self.made`
        // (multi-wave forward-wake runs through `Pipeline` + `NamesQueue`); any unmet upstream dep
        // fails loudly via `lookup` (Rule 3).
        let mut kahn = engine_outlines::KahnScheduler::new(
            tasks.len(),
            |_| core::iter::empty::<usize>(),
            |ti| {
                let Some(at) = tasks.get(ti).and_then(|task| names.crate_at(task.planned.name.subject)) else {
                    return 1;
                };
                lpt_heights
                    .as_ref()
                    .and_then(|h| h.get(at).copied())
                    .filter(|&w| w > 0)
                    .or_else(|| dag.map(|d| u64::from(d.prio(at))))
                    .unwrap_or(1)
            },
        )
        .map_err(|stuck| match tasks.get(stuck) {
            Some(task) => CliError::from(EngineCheckError::Cycle { krate: task.planned.name }),
            None => CliError::Text { what: "invalid Names cycle index" },
        })?;
        {
            let slots = blaze_scope::GuardedVec::from_iter_in((0..crates.len()).map(|_| OnceLock::new()), wave);
            let inputs = WaveInputs { crates, all, names: &self.crate_names, made: &self.made, failed_out, slots: &slots };
            let inputs = &inputs;
            let waiter = blaze_core::wait::Parker::new();
            let completed = bstd::sync::Seq::new();
            let in_flight = |submitted: usize| -> Result<usize, CliError> {
                let done = usize::try_from(completed.now()).map_err(|_| CliError::Text { what: "Names completion count exceeds usize" })?;
                submitted.checked_sub(done).ok_or(CliError::Text { what: "more Names jobs completed than were submitted" })
            };
            let scope = cx.scope();
            // The admission count enforces a one-worker request. A threaded scope
            // narrowed to one would run even submitted work on its coordinator.
            scope.narrow_workers(handles.workers.max(core::num::NonZeroU32::MIN.saturating_add(1)), Class::Foreground);
            let width = usize::try_from(handles.workers.get().min(scope.workers()))
                .map_err(|_| CliError::Text { what: "Names worker count exceeds usize" })?;
            let mut running = blaze_scope::GuardedVec::new_in(wave);
            running.reserve(tasks.len());
            let checkout = crate::source_tree::CheckoutBinding::capture();
            // Store reads require the coordinator's exclusive handle. Queue each crate in
            // Graham/Hu Critical-Path + LPT priority order as soon as its last mapping is ready.
            let dispatch = (|| -> Result<(), CliError> {
                while let Some(i) = kahn.pop_ready() {
                    if board.stopping().is_some() { break; }
                    let task = tasks.get(i).ok_or(CliError::Text { what: "invalid ready Names task index" })?;
                    let name = task.planned.name;
                    self.admissions.admit(name)?;
                    let Some(at) = names.crate_at(name.subject) else {
                        kahn.complete(i, 0, 0);
                        answered.push((i, Completion { done: crate::engine_tasks::failed(task, alloc), result: Err(refusal(name, "a `CrateScope` task of a crate the world does not hold")), scope_bytes: crate::names::metered::ScopeBytes::default() }));
                        continue;
                    };
                    #[cfg(test)]
                    let end_tick = crate::engine_scripts::runner_clock().map(|clock| {
                        clock.names_entered(name, crates[at].input.name);
                        clock.names_admitted(name, crates[at].input.name)
                    });
                    let runner = if dag.map_or(true, |dag| dag.uses_proc_macro(at)) {
                        *runner_cache.get_or_insert_with(|| Self::runner(&cx, names, made, handles, frame))
                    } else {
                        Ok(None)
                    };
                    let script = names.script_of(at).map(|script| lookup(&self.made, name, script, failed_out)).transpose()?;
                    let macro_module = macro_module_input(&self.made, names.list(), at, name, failed_out)?;
                    let gate = match (runner, world.refusal(at), script, macro_module) {
                        (Err(words), _, _, _) => Err(Blocked::Runner(words)),
                        (_, Some(why), _, _) => Err(Blocked::Shelf(why)),
                        (_, _, Some((input, true)), _) => Err(Blocked::Script(input.name)),
                        (_, _, _, Some((input, true))) => Err(Blocked::MacroModule(input.name)),
                        (Ok(procs), None, _, _) => match procs.and_then(|p| p.exports_of(at).err()) {
                            Some(error) => {
                                let krate = crates.get(at).map_or("", |c| c.input.name);
                                Err(Blocked::ProcModule(blaze_own::text::format(&own, core::format_args!("crate `{krate}`: {error}")).into_bump_str()))
                            }
                            None => Ok(procs),
                        },
                    };
                    let script_bytes = match (gate.is_ok(), script) {
                        (true, Some((input, _))) => {
                            let read = work::crate_payload(&cx, store, &input, blaze_world::crate_list::CrateGraph::name(names.list(), at), &own)?;
                            Some((input, own.alloc(read).payload()))
                        }
                        (false, _) | (true, None) => None,
                    };
                    // The first visit maps this branch for the entire wave. A worker starts
                    // only after every slot reachable from its crate has been published.
                    let current = crates.get(at).ok_or(CliError::Text { what: "invalid Names crate index" })?;
                    if gate.is_ok() { with alloc = wave { stack.extend_from_iter(edges_of(current, all, at)); } }
                    while let Some(g) = stack.pop() {
                        let invalid = || CliError::Text { what: "invalid Names dependency index" };
                        let slot = slots.get(g).ok_or_else(invalid)?;
                        if slot.get().is_some() { continue; }
                        let (input, _) = lookup(inputs.made, name, *inputs.names.get(g).ok_or_else(invalid)?, failed_out)?;
                        let dependency = crates.get(g).ok_or_else(invalid)?;
                        let krate_g = dependency.input.name;
                        let bytes = if input.out == failed_out {
                            Mapped::Failed
                        } else if let Some((lazy, defined)) = self.sidecars.upstream(
                            &cx, store, input, krate_g, &own, exports.read, &view,
                        )? {
                            Mapped::Lazy(lazy, defined)
                        } else {
                            let got = match exports.exports_committed(&cx, store, &input, krate_g, wave) {
                                Ok(Some(bytes)) => Ok(bytes),
                                Ok(None) => match phase_snap.as_ref() {
                                    Some(snap) => exports.exports_from_snapshot(snap.as_ref(), &input, krate_g, wave).map(|(bytes, _, _)| bytes),
                                    None => exports.exports(&cx, store, &input, krate_g, &own, wave),
                                },
                                Err(error) => Err(error),
                            };
                            match got {
                                Ok(bytes) => {
                                    let (lazy, defined) = self.sidecars.mapped_exports(input, bytes, krate_g, None, &view);
                                    Mapped::Lazy(own.alloc(lazy), defined)
                                }
                                Err(ReadError::Load(crate::front_load::LoadError::Store(error))) => return Err(error),
                                Err(error) => Mapped::Unreadable(blaze_own::text::format(&own, core::format_args!("{error}")).into_bump_str()),
                            }
                        };
                        slot.set(bytes).map_err(|_| EngineCheckError::Twice { task: input.name })?;
                        with alloc = wave { stack.extend_from_iter(edges_of(dependency, all, g)); }
                    }
                    let label = crate::engine_status::Label::of(current.input.name);
                    let env = world.texts.crate_env(at).map(EnvLent::new);
                    let probe = if let Some(target) = self.target.filter(|_| self.closed.get(at) == Some(&true) && !oracle.on() && matches!(&gate, Ok(None))) {
                        let deps = inputs.dependencies(at, name, wave)?;
                        probe_scope(&cx, store, handles, task, current, names.list().env_facts(at), target, &deps, script, macro_module)?
                    } else {
                        Probe::default()
                    };
                    let submitted = running.len();
                    if in_flight(submitted)? == width {
                        crate::engine_scripts::wait_finished(&cx, clock, &waiter, || completed.now() > (submitted - width).widen_to::<u64>(), "a Names worker slot", width)?;
                    }
                    let notice = crate::engine_scripts::Notice::Wave { completed: &completed, waiter: &waiter };
                    self.parallel_stats.note_in_flight(u32::try_from(in_flight(submitted)? + 1).unwrap_or(u32::MAX));
                    let job_prepares = Some(shared_prepares.share());
                    let prev_scope_key = self
                        .made
                        .binary_search_by_key(&name, |(n, _)| *n)
                        .ok()
                        .and_then(|idx| self.made[idx].1)
                        .filter(|&(_, out)| out != failed_out)
                        .map(|(k, _)| k);
                    let prev_snap = prev_scope_key.and_then(|_| phase_snap.as_ref().map(Share::share));
                    let worker_checkout = checkout.clone();
                    let worker = scope.may_overlap("crate scope", crate::names::SCOPE_FRAME, move |cx: &Cx| {
                        let _notice = notice;
                        let _checkout = worker_checkout.enter();
                        let began = clock.now();
                        let shown = board.show(Stage::Names, label, 0, board.now(clock));
                        let result = work::unwinding(|| {
                            let scratch = blaze_own::Erased::new(cx.frame());
                            let mut deps = inputs.dependencies(at, name, scratch.handle())?;
                            let fail = |why, words| WorkerAnswer {
                                done: crate::engine_tasks::failed_with(task, failure_reads(&deps, None, script, macro_module, alloc), alloc),
                                result: Err((TaskFailure { name, why }, words)),
                                scope_bytes: crate::names::metered::ScopeBytes::default(),
                            };
                            let procs = match gate {
                                Err(Blocked::Runner(message)) => {
                                    let why = Why::Refused { what: "the proc-macro runner could not be made", rule: crate::names::RULE };
                                    return Ok(fail(why, Some(blaze_own::String::from_str_in(message, alloc))));
                                }
                                Err(Blocked::Shelf(reason)) => {
                                    let why = Why::Refused { what: "a crate the toolchain shelf cannot build", rule: crate::names::RULE };
                                    return Ok(fail(why, Some(blaze_own::text::format(alloc, core::format_args!("crate `{}`: {reason}", current.input.name)))));
                                }
                                Err(Blocked::Script(on)) | Err(Blocked::MacroModule(on)) => return Ok(fail(Why::Waited { on }, None)),
                                Err(Blocked::ProcModule(message)) => {
                                    let why = Why::Refused { what: "a proc-macro crate's compiled module is unavailable", rule: crate::names::RULE };
                                    return Ok(fail(why, Some(blaze_own::String::from_str_in(message, alloc))));
                                }
                                Ok(procs) => procs,
                            };
                            for dep in &mut deps {
                                let g = dep.index;
                                let dependency = crates.get(g).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::WorldCrates, key: dep.input.name })?;
                                match inputs.slots.get(g).and_then(|slot| slot.get()).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::MappedExports, key: dep.input.name })? {
                                    Mapped::Lazy(lazy, has_exports) => {
                                        dep.exports = Some(ExportRef::Lazy(lazy));
                                        dep.has_exports = *has_exports && !dependency.proc_macro;
                                    }
                                    Mapped::Failed => {}
                                    Mapped::Unreadable(why) => {
                                        let words = blaze_own::text::format(alloc, core::format_args!("crate `{}`: the record of its dependency `{}`: {why}", current.input.name, dependency.input.name));
                                        let failed = TaskFailure { name, why: Why::Refused { what: "a dependency's record", rule: crate::names::RULE } };
                                        return Ok(WorkerAnswer { done: crate::engine_tasks::failed_with(task, failure_reads(&deps, None, script, macro_module, alloc), alloc), result: Err((failed, Some(words))), scope_bytes: crate::names::metered::ScopeBytes::default() });
                                    }
                                }
                            }
                            let job = Job { at, crates, all, deps: &deps, uncommitted_snap: None, prev_scope_key, prev_snap, script: script_bytes, macro_module, home_root, env, packs, corrected, procs, kept, shared_prepares: job_prepares, workers, oracle, clock, board, serve, unsafe_policy };
                            job.run(cx, root, task, outlined, alloc, probe)
                        });
                        shown.end(board.now(clock));
                        Ok::<_, Infallible>((result, crate::engine_times::ns(began.since_start()), crate::engine_times::ns(clock.now().since_start()), cx.frame().committed().widen_to::<u64>()))
                    });
                    let handle = blaze_own::LinearGuard::new(worker, |worker| drop(worker.join(&cx)));
                    running.push((i, handle, at, script, macro_module, {
                        #[cfg(test)] { end_tick }
                        #[cfg(not(test))] { () }
                    }));
                }
                Ok(())
            })();
            let waited = in_flight(running.len()).and_then(|pending| {
                crate::engine_scripts::wait_finished(&cx, clock, &waiter, || completed.now() >= running.len().widen_to::<u64>(), "the Names wave's workers to end", pending)?;
                in_flight(running.len()).map(|_| ())
            });
            #[cfg(test)]
            if schedule_test::reverse_delivery() { running.reverse(); }
            #[cfg(test)]
            if running.iter().any(|(_, _, _, _, _, end)| end.is_some_and(|tick| tick > 0)) {
                running.sort_unstable_by_key(|(i, _, _, _, _, end)| (*end, tasks[*i].planned.name));
            }
            let mut stopped = None;
            let mut error = None;
            for (i, handle, at, script, macro_module, _end_tick) in running {
                let task = &tasks[i];
                let name = task.planned.name;
                match blaze_own::LinearGuard::dismiss(handle).join(&cx) {
                    Ok((result, start, end, committed)) => {
                        times.interval(name, start, end);
                        kahn.complete(i, start, end);
                        self.parallel_stats.record_task(start, end);
                        #[cfg(test)]
                        if let (Some(clock), Some(tick)) = (crate::engine_scripts::runner_clock(), _end_tick) {
                            clock.names_finished(name, tick);
                        }
                        scratch.push((committed, name));
                        match result {
                            Ok(Ok(result)) => match result.into_completion(frame) {
                                Ok(answer) => {
                                    self.memory.scope_bytes(answer.scope_bytes);
                                    answered.push((i, answer));
                                }
                                Err(why) => keep_first(&mut error, why),
                            },
                            Ok(Err(why)) => keep_first(&mut error, why.into()),
                            Err(work::Panicked) => {
                                let deps = match inputs.dependencies(at, name, wave) {
                                    Ok(deps) => deps,
                                    Err(why) => {
                                        keep_first(&mut error, why.into());
                                        continue;
                                    }
                                };
                                let reads = failure_reads(&deps, None, script, macro_module, alloc);
                                answered.push((i, Completion {
                                    done: crate::engine_tasks::failed_with(task, reads, alloc),
                                    result: Err(Failure { failure: TaskFailure { name, why: Why::Panicked { used: committed, limit: crate::names::SCOPE_FRAME.widen_to::<u64>() } }, words: None }),
                                    scope_bytes: crate::names::metered::ScopeBytes::default(),
                                }));
                            }
                        }
                    }
                    Err(why) => { stopped.get_or_insert(why); }
                }
            }
            // The first stop in this order is returned and the later ones ignored by name (each
            // `?` here dropped the ones after it).
            let joined = scope.join(&cx).map_err(CliError::Pool);
            let failed = match error {
                Some(why) => Err(why),
                None => Ok(()),
            };
            let stopped_res = match stopped {
                Some(why) => Err(CliError::Pool(why)),
                None => Ok(()),
            };
            first_stop5(joined, dispatch, waited, stopped_res, failed)?;
        }
        let kahn_stats = kahn.stats(preparsed.stats());
        self.parallel_stats.add_preparse(preparsed.stats());
        self.parallel_stats.note_in_flight(kahn_stats.names_max_in_flight);
        order_completions(&mut answered);
        for (i, answer) in answered {
            let task = tasks.get(i).ok_or(CliError::Text { what: "invalid completed Names task index" })?;
            self.file(task, answer, buffer)?;
        }
        let depth = tasks.first().map_or(0, |task| task.planned.phase.wave);
        self.memory.wave(depth, own.committed().widen_to::<u64>(), &mut scratch, handles.workers.get());
        Ok(())
    }

    fn runner(cx: &Cx, names: &Names<'f>, made: &crate::names::NamesWorld<'_>, handles: &Handles<'_, 'f>, frame: &'f Frame) -> Result<Option<&'static crate::proc_runner::ProcRunner<'static>>, &'f str> {
        if !made.world().crates.iter().any(|c| c.input.implicit.proc_macro) {
            return Ok(None);
        }
        match (names.procs(), handles.side) {
            (None, Some(side)) => match crate::proc_runner::make(cx, made, *names.list(), side) {
                Ok(runner) => {
                    names.set_procs(runner);
                    Ok(Some(runner))
                }
                Err(error) => {
                    let words = blaze_own::text::format(frame, core::format_args!("names not resolved: the proc-macro runner: {error}"));
                    Err(work::held_str(words.as_str(), frame))
                }
            },
            (runner, _) => Ok(runner),
        }
    }

    fn file<'a>(&mut self, task: &EngineTask, answer: Completion<'a, 'f>, buffer: &mut Buffer<'a>) -> Result<(), CliError> {
        let name = task.planned.name;
        self.admissions.finish(name)?;
        let (made, key, header) = match answer.result {
            Ok(Finished { record, resolved, ok, unresolved, key, head, oracle, found, cell_masks, semantic_deps, split, global, .. }) => {
                let global = global.filter(|_| {
                    let (files, absent, data) = resolved.checkout_reads();
                    ok && unresolved == 0 && files.is_empty() && absent.is_empty() && data.is_empty()
                        && record.findings.is_empty() && record.sidecars.is_empty() && record.out != self.failed_out
                        && semantic_deps.is_none() && oracle.is_none()
                });
                if !cell_masks.is_empty() {
                    buffer.cell_masks.extend_from_slice(&cell_masks);
                }
                if let Some(entry) = semantic_deps {
                    self.semantic_deps_pending.push(entry);
                }
                if let Some(split) = split {
                    if self.sidecars.pending.insert(key, split).is_some() {
                        return Err(EngineCheckError::Twice { task: name }.into());
                    }
                }
                let at = self.found.partition_point(|one| one.unit < found.unit);
                if self.found.get(at).map_or(false, |one| one.unit == found.unit) {
                    return Err(EngineCheckError::Twice { task: name }.into());
                }
                self.found.insert_shift(at, found);
                match oracle {
                    Some(one) => {
                        let at = self.oracle.partition_point(|filed| filed.krate.as_str() < one.krate.as_str());
                        self.oracle.insert_shift(at, one);
                    }
                    None => self.oracle_missed.push(name),
                }
                let names = self.names.as_mut().ok_or(EngineCheckError::MissingEntry { task: name, table: Table::NamesWorld, key: name })?;
                names.keep_resolution(name, resolved, ok, unresolved).map_err(|_| EngineCheckError::Twice { task: name })?;
                let payload = record.payload_bytes()?;
                let (header, payload) = if let Some(scope) = global.filter(|scope| !scope.hit) {
                    let fresh = crate::engine_check::global_names::Fresh::seal(scope.key, &head, payload, &record.extras)?;
                    self.global_pending.push(fresh);
                    let mounted = self.global_pending.last().ok_or(EngineCheckError::MissingRecord { name })?.mount()?;
                    mounted.split_at(head.len())
                } else {
                    (&head[..], payload)
                };
                let header = self.live.publish(name, key, header, payload, global, *self.crate_names.allocator())?;
                (Ok(record), Some(key), Some(header))
            }
            Err(failure) => {
                self.oracle_missed.push(name);
                (Err(failure), None, None)
            }
        };
        self.mark(name, key.zip(made.as_ref().ok().map(|record| record.out)));
        #[cfg(test)]
        schedule_test::merged(task, &made, &answer.done, key, header);
        #[cfg(not(test))]
        let _ = header;
        buffer.done.push(answer.done);
        self.results.push(Published { name, source: task.planned.source, wave: task.planned.phase.wave, made });
        Ok(())
    }
    /// The worker's record key and header, including filed resolution failures.
    pub(crate) fn publication(&self, name: Name) -> Result<(Key, &[u8]), EngineCheckError> {
        let scope = self.live.get(name).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::WaveHeads, key: name })?;
        let header = scope.bytes.get(..scope.head_len).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::WaveHeads, key: name })?;
        Ok((scope.key, header))
    }

    pub(crate) fn live_names(&self) -> &'f dyn LiveNames {
        self.live
    }

    pub(crate) fn live_record(&self, name: Name) -> Option<&'f [u8]> {
        self.live.get(name).map(|scope| scope.bytes)
    }

    pub(crate) fn live_records(&self) -> impl Iterator<Item = (Name, Key, &'f [u8])> + '_ {
        self.live.slots.iter().filter_map(|(name, slot)| slot.get().map(|scope| (*name, scope.key, scope.bytes)))
    }

    pub(crate) fn global_keys(&self) -> impl Iterator<Item = Key> + '_ {
        self.live.slots.iter().filter_map(|(_, slot)| Some(slot.get()?.global?.key))
    }

    pub(crate) fn take_global_records(&mut self) -> Vec<crate::engine_check::global_names::Fresh, Global> {
        core::mem::replace(&mut self.global_pending, Vec::new_in(Global))
    }

    pub(crate) fn put_semantic_deps(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'_>,
        ledger: &mut crate::engine_store::Ledger,
        stage: blaze_engine::Stage,
    ) -> Result<u32, CliError> {
        let mut count = 0u32;
        let mut put_sidecar = |key: Key, bytes: &[u8]| -> Result<(), CliError> {
            let put = store.put_record(
                cx,
                key,
                blaze_keyed::kind::ReservedTag::Drive.tag(),
                &[bytes],
                bytes,
            )?;
            ledger.put_sidecar(stage, key, bytes, put);
            self.sidecars.keys.push(key);
            count = count.saturating_add(1);
            Ok(())
        };
        for (key, bytes) in self.semantic_deps_pending.iter() {
            put_sidecar(*key, bytes)?;
        }
        for (&generation, split) in self.sidecars.pending.iter() {
            put_sidecar(Key(split.summary.api_digest), split.api.as_bytes())?;
            put_sidecar(Key(split.summary.priv_digest), split.priv_impl.as_bytes())?;
            // Publish the generation binding only after both referenced images.
            put_sidecar(api_summary_key(generation), &api_summary_bytes(generation, split.summary))?;
        }
        self.semantic_deps_pending.clear();
        self.sidecars.pending.clear();
        Ok(count)
    }

    /// Semantic dependency records, generation summaries and both shard frames.
    pub(crate) fn semantic_deps_keys(&self) -> &[Key] {
        self.sidecars.keys.as_slice()
    }

    /// `name` entered: its key and out, `None` when it failed. The `Scripts` stage marks each
    /// run here too, so a crate's task finds its script's record as it finds its dependencies'.
    pub(crate) fn mark(&mut self, name: Name, made: Option<(Key, ContentId)>) {
        match self.made.binary_search_by_key(&name, |(name, _)| *name) {
            Ok(at) => self.made[at].1 = made,
            Err(at) => self.made.insert_shift(at, (name, made)),
        }
    }
}

/// Where a crate's names input is taken from ([`NamesInputs`]): the command's own entries
/// alone (the phase path plans every `Names` and `Scripts` task, so an entry is made or marked
/// for each), or, beside them, the rows the request STANDS on (the ready driver's: it plans no
/// `Names` task, and `admit` entered none, so every crate's names row and script row is the
/// stored answer's, unrun and unmoved: engine_ready_edit.rs `admit`, `READY_KINDS`).
#[derive(Clone, Copy)]
pub(crate) enum NamesFrom<'h> {
    /// Entered or marked this command: no entry is no input.
    Ran,
    /// A name with no entry this command stands: its row and record key read from the stored
    /// answer by need (its page read once a request, blaze-engine headers.rs `Headers::header`).
    Stood(Stood<'h>),
}

/// The stored answer the ready driver stands on, and the slot its one typed refusal is kept in:
/// a standing row that is neither failed nor a `Given` and names no record (a damaged answer;
/// the phase path's `MissingRecord`). The caller reads [`Stood::missing`] after the setup and
/// refuses the request by it (rule 3), as it reads the pages' own refusal (`StoredPages::refusal`).
#[derive(Clone, Copy)]
pub(crate) struct Stood<'h> {
    pub(crate) pages: &'h dyn blaze_engine::StoredPages,
    pub(crate) missing: &'h bstd::sync::PublishOnce<Name>,
}

impl Stood<'_> {
    /// THE ONE RULE of a standing names row (every reader on the ready driver asks it here:
    /// [`NamesInputs`], engine_seeds.rs `RequestTable`'s crates by need): `name`'s row read by
    /// need, `Ok(input)` (its record key and out); `Err(true)`: the row failed (a failed row, the
    /// failed out, or a `Given`), as the phase path's marks give it; `Err(false)`: no row. A row
    /// naming no record is kept in [`Stood::missing`], the caller's typed refusal.
    pub(crate) fn input(&self, name: Name) -> Result<Input, bool> {
        // A page that does not read is kept as the pages' refusal (engine_answer.rs `page_at`),
        // which the caller raises after the setup.
        let Ok(Some(header)) = blaze_engine::StoredPages::header(self.pages, name) else { return Err(false) };
        if header.facts.failed || header.facts.out == work::failed_out() || name.kind == Kind::Given {
            return Err(true);
        }
        match header.record {
            Some(at) => Ok(Input { name, at, out: header.facts.out }),
            None => {
                let _ = self.missing.set(name);
                Err(false)
            }
        }
    }
}

/// The names inputs seam's ONE rule ([`NamesInputs`] asks it here), apart from the stage, which
/// is not `Sync` (its plan is a `OnceCell`): what a reader shared by the body workers holds
/// (engine_seeds.rs `RequestTable`'s crates by need). `made`: the stage's entries this command,
/// sorted by name; `stood`: the stored answer the ready driver stands on, `None` on the phase path.
#[derive(Clone, Copy)]
pub(crate) struct NamesKeys<'h> {
    live: &'h dyn LiveNames,
    made: &'h [(Name, Option<(Key, ContentId)>)],
    failed_out: ContentId,
    stood: Option<Stood<'h>>,
}

impl<'h> NamesKeys<'h> {
    pub(crate) fn live_names(&self) -> &'h dyn LiveNames {
        self.live
    }

    /// `name`'s entry this command (`Some(None)`: entered and failed), or `None`: not entered.
    fn entered(&self, name: Name) -> Option<Option<Input>> {
        let at = self.made.binary_search_by_key(&name, |(name, _)| *name).ok()?;
        Some(self.made[at].1.filter(|(_, out)| *out != self.failed_out).map(|(at, out)| Input { name, at, out }))
    }

    /// `name`'s standing row, read by need ([`Stood::input`]); `Err(false)` on the phase path.
    fn standing(&self, name: Name) -> Result<Input, bool> {
        let Some(stood) = self.stood else { return Err(false) };
        stood.input(name)
    }

    /// `name`'s input this command: entered, or standing (as [`NamesInputs::input_of`]).
    pub(crate) fn input_of(&self, name: Name) -> Option<Input> {
        match self.entered(name) {
            Some(entered) => entered,
            None => self.standing(name).ok(),
        }
    }
}

/// THE NAMES INPUTS SEAM: what a crate's (or a build script's) names input is this command, the
/// one way every reader asks it (the Bodies setup, the check scope, the dependency heads). A
/// name entered this command answers from the stage's entries ([`NamesStage::mark`]); else, under
/// [`NamesFrom::Stood`], from its standing row: its record key and out, `None` when it failed (a
/// failed row, or the failed out), as the phase path's marks give it (engine_check.rs restores
/// each from the same row). A crate with no names row at all has no input under either: it is
/// refused by name, never taken as checked. Methods named as the stage's, so a reader holding
/// this seam asks it, never the stage (inherent methods are found before the `Deref`).
#[derive(Clone, Copy)]
pub(crate) struct NamesInputs<'h, 'n> {
    stage: &'h NamesStage<'n>,
    from: NamesFrom<'h>,
}

impl<'h, 'n> NamesInputs<'h, 'n> {
    /// The phase path's: the stage's entries alone.
    pub(crate) fn ran(stage: &'h NamesStage<'n>) -> NamesInputs<'h, 'n> {
        NamesInputs { stage, from: NamesFrom::Ran }
    }

    /// The ready driver's: the stage's entries, and every other name as its standing row.
    pub(crate) fn stood(stage: &'h NamesStage<'n>, stood: Stood<'h>) -> NamesInputs<'h, 'n> {
        NamesInputs { stage, from: NamesFrom::Stood(stood) }
    }

    /// `name`'s entry this command (`Some(None)`: entered and failed), or `None`: not entered.
    fn entered(&self, name: Name) -> Option<Option<Input>> {
        self.keys().entered(name)
    }

    /// `name`'s standing row, read by need ([`Stood::input`]); `Err(false)` on the phase path.
    fn standing(&self, name: Name) -> Result<Input, bool> {
        self.keys().standing(name)
    }

    /// This seam without the stage: what a `Sync` reader holds ([`NamesKeys`]).
    pub(crate) fn keys(&self) -> NamesKeys<'h> {
        let stood = match self.from {
            NamesFrom::Ran => None,
            NamesFrom::Stood(stood) => Some(stood),
        };
        NamesKeys { live: self.stage.live_names(), made: &self.stage.made, failed_out: self.stage.failed_out, stood }
    }

    /// `name`'s entry this command: `Some(Some(input))` entered, `Some(None)` entered and failed,
    /// `None` not entered (on the ready driver: its row is the stored answer's, unread).
    pub(crate) fn entry(&self, name: Name) -> Option<Option<Input>> {
        self.entered(name)
    }

    /// The stored answer this seam stands on, when it is the ready driver's.
    pub(crate) fn stood_on(&self) -> Option<Stood<'h>> {
        match self.from {
            NamesFrom::Ran => None,
            NamesFrom::Stood(stood) => Some(stood),
        }
    }

    /// Whether any `Names` or `Scripts` entry was marked into the stage this command.
    pub(crate) fn has_entries(&self) -> bool {
        !self.stage.made.is_empty()
    }

    /// `name`'s input this command: entered, or standing ([`NamesFrom`]).
    pub(crate) fn input_of(&self, name: Name) -> Option<Input> {
        match self.entered(name) {
            Some(entered) => entered,
            None => self.standing(name).ok(),
        }
    }

    /// Whether `name` has a names row this command that failed (entered and failed, or its
    /// standing row failed): what a body's refusal names.
    pub(crate) fn failed(&self, name: Name) -> bool {
        match self.entered(name) {
            Some(entered) => entered.is_none(),
            None => self.standing(name).err().unwrap_or(false),
        }
    }

    /// The stage itself for its world and plan (never an input: those are this seam's), for the
    /// seam's whole borrow.
    pub(crate) fn stage(self) -> &'h NamesStage<'n> {
        self.stage
    }
}

impl<'n> core::ops::Deref for NamesInputs<'_, 'n> {
    type Target = NamesStage<'n>;
    fn deref(&self) -> &NamesStage<'n> {
        self.stage
    }
}

/// The names stage's route to its dependencies' exports sections (names/scope.rs
/// [`crate::names::DepExports`]): the request's one reader of records (engine_records.rs
/// `EngineRecords::exports`), by route [`InPlace`] in every command; the tests' control
/// ([`crate::engine_memory::with_copying_route`]) takes the counted copying route instead, so
/// the "copied" count of the in-place route is seen to be a count (rule 78).
struct ReadExports<'e, 'r> {
    read: &'e mut EngineRecords<'r>,
    route: crate::engine_memory::ExportsRoute,
}

impl<'e, 'r> ReadExports<'e, 'r> {
    fn exports_committed<'j>(&mut self, cx: &Cx, store: &mut dyn crate::store::Store<'r>, input: &Input, krate: &str, alloc: blaze_own::Alloc<'j>) -> Result<Option<&'j [u8]>, ReadError>
    where
        'r: 'j,
    {
        // The store lends live scopes too. Use one reader so both routes account
        // for their bytes and cache hits even before durable publication.
        let read = match self.route {
            crate::engine_memory::ExportsRoute::InPlace => self.read.exports_committed::<InPlace>(cx, store, input, alloc)?,
            #[cfg(test)]
            crate::engine_memory::ExportsRoute::Copying => self.read.exports_committed::<crate::engine_records::Copying>(cx, store, input, alloc)?,
        };
        let Some(read) = read else { return Ok(None) };
        #[cfg(test)]
        crate::names::sections::watch(krate, read.payload);
        #[cfg(not(test))]
        let _ = krate;
        Ok(Some(read.exports))
    }

    fn exports_from_snapshot<'j>(&mut self, snap: &'j crate::store::StoreSnapshot, input: &Input, krate: &str, alloc: blaze_own::Alloc<'j>) -> Result<(&'j [u8], usize, usize), ReadError> {
        let (read, offset, len) = match self.route {
            crate::engine_memory::ExportsRoute::InPlace => self.read.exports_from_snapshot::<InPlace>(snap, input, alloc)?,
            #[cfg(test)]
            crate::engine_memory::ExportsRoute::Copying => self.read.exports_from_snapshot::<crate::engine_records::Copying>(snap, input, alloc)?,
        };
        #[cfg(test)]
        crate::names::sections::watch(krate, read.payload);
        #[cfg(not(test))]
        let _ = krate;
        Ok((read.exports, offset, len))
    }
}

impl<'j, 'r: 'j> crate::names::DepExports<'j, 'r> for ReadExports<'_, 'r> {
    fn exports(&mut self, cx: &Cx, store: &mut dyn crate::store::Store<'r>, input: &Input, krate: &str, _frame: &'j Frame, alloc: blaze_own::Alloc<'j>) -> Result<&'j [u8], ReadError> {
        let read = match self.route {
            crate::engine_memory::ExportsRoute::InPlace => self.read.exports::<InPlace>(cx, store, input, alloc)?,
            #[cfg(test)]
            crate::engine_memory::ExportsRoute::Copying => self.read.exports::<crate::engine_records::Copying>(cx, store, input, alloc)?,
        };
        #[cfg(test)]
        crate::names::sections::watch(krate, read.payload);
        #[cfg(not(test))]
        let _ = krate;
        Ok(read.exports)
    }
}

/// The domain of the [`CELLS`] mark's digest: the cell table's bytes.
const CELLS_DOMAIN: &str = "blaze v2 engine names cell table 1";
/// The domain of the [`EXPORTS`] cell's digest: the exports section's bytes.
const EXPORTS_DOMAIN: &str = "blaze-cli engine names exports 1";
/// The BZAPI001 frame has its own digest domain, distinct from the raw EXPORTS cell.
const API_SHARD: Cell = Cell([6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

fn exports_digest(bytes: &[u8]) -> ContentId {
    ContentId::of(EXPORTS_DOMAIN, bytes)
}

fn usable_exports(bytes: &[u8]) -> bool {
    !bytes.is_empty() && !blaze_scope::crate_scope::is_error_record(bytes)
}

/// CAS content domain for D189 `HeldBodiesRecord` (`BZHB` v2) sidecars persisted beside `CrateScope`.
pub(crate) const HELD_BODIES_DOMAIN: &str = "blaze-cli engine-names held-bodies bzhb 2";
/// CAS content domain for D189 `TreeRecord` (`BZMT` v5) sidecars persisted beside `CrateScope`.
pub(crate) const TREE_RECORD_DOMAIN: &str = "blaze-cli engine-names tree-record bzmt 1";
/// CAS content domain for D189 `MacroEffect`-enriched `ItemsRecord` sidecars persisted beside `CrateScope`.
pub(crate) const EFFECT_ITEMS_DOMAIN: &str = "blaze-cli engine-names items-with-effects 1";
/// Cell-key domain for D189 sidecar cells defined on `CrateScope` (disjoint from `WHOLE`/`CELLS`/`EXPORTS`
/// and `blaze_scope::names_cells::KEY_DOMAIN`).
const D189_CELL_DOMAIN: &str = "blaze-cli engine-names d189 cell 1";

/// Engine cell for a D189 body-scope section (`BodySection::Tree` or `BodySection::HeldBodies`).
pub(crate) fn d189_body_cell(section: blaze_scope::held_bodies_record::BodySection) -> Cell {
    let tag = match section {
        blaze_scope::held_bodies_record::BodySection::Tree => 4u8,
        blaze_scope::held_bodies_record::BodySection::HeldBodies => 5u8,
    };
    let id = blaze_ids::Hasher::new(D189_CELL_DOMAIN).update(&[tag]).finish();
    let mut cell = [0u8; 16];
    cell.copy_from_slice(&id.0[..16]);
    Cell(cell)
}

/// Engine cell for the D189 `MacroEffect`-enriched `ItemsRecord` sidecar key.
pub(crate) fn d189_effect_items_cell() -> Cell {
    let id = blaze_ids::Hasher::new(D189_CELL_DOMAIN).update(&[6u8]).finish();
    let mut cell = [0u8; 16];
    cell.copy_from_slice(&id.0[..16]);
    Cell(cell)
}

/// Deterministic `Part` name on a `CrateScope` record carrying its CAS `HeldBodiesRecord` (`BZHB` v2) key.
pub(crate) fn held_bodies_part_name(crate_scope: Name) -> Name {
    Name::new(Kind::CrateScope, ContentId::of(HELD_BODIES_DOMAIN, &crate_scope.subject.0))
}

/// Deterministic `Part` name on a `CrateScope` record carrying its CAS `TreeRecord` (`BZMT` v5) key.
pub(crate) fn tree_record_part_name(crate_scope: Name) -> Name {
    Name::new(Kind::CrateScope, ContentId::of(TREE_RECORD_DOMAIN, &crate_scope.subject.0))
}

/// Deterministic `Part` name on a `CrateScope` record carrying its `MacroEffect`-enriched `ItemsRecord` CAS key.
pub(crate) fn effect_items_part_name(crate_scope: Name) -> Name {
    Name::new(Kind::CrateScope, ContentId::of(EFFECT_ITEMS_DOMAIN, &crate_scope.subject.0))
}

/// Minimal `Par` strategy that selects `BlockScopes::Bodies` (D189) for unit tests.
#[cfg(test)]
pub(crate) struct BodiesPar;

#[cfg(test)]
impl blaze_scope::task::Par for BodiesPar {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut blaze_scope::GuardedVec<'_, T>) {
        out.reserve(n);
        blaze_scope::task::Par::map(&blaze_scope::task::Serial, n, f, out);
    }

    fn block_scopes(&self) -> blaze_scope::surface::BlockScopes {
        blaze_scope::surface::BlockScopes::Bodies
    }
}

/// Persisted D189 artifacts built from a `BlockScopes::Bodies` solve: `HeldBodiesRecord` (`BZHB` v2),
/// `TreeRecord` (`BZMT` v5), and `MacroEffect`-enriched `ItemsRecord`, ready to be stored in CAS via
/// `made.extras.records` (`index_beside`) and referenced from `record.parts` + `done.defines`.
pub(crate) struct D189Sidecar {
    pub(crate) held_bodies_key: ContentId,
    pub(crate) held_bodies_digest: ContentId,
    pub(crate) held_bodies_bytes: std::vec::Vec<u8>,
    pub(crate) tree_record_key: ContentId,
    pub(crate) tree_record_digest: ContentId,
    pub(crate) tree_record_bytes: std::vec::Vec<u8>,
    pub(crate) effect_items_key: ContentId,
    pub(crate) effect_items_bytes: std::vec::Vec<u8>,
    pub(crate) held_count: u32,
}

/// Encodes D189 `HeldBodiesRecord` (`BZHB` v2), `TreeRecord` (`BZMT` v5), and `MacroEffect`-enriched
/// `ItemsRecord` (`items_record::encode_with_effects`) from a solved `CrateNames`.
pub(crate) fn encode_d189_sidecar<'a>(
    names: &blaze_scope::resolve::CrateNames<'_>,
    scratch: blaze_own::Alloc<'a>,
) -> Option<D189Sidecar> {
    use blaze_scope::held_bodies_record::{BodySection, body_section_digest};

    let effects = blaze_scope::macro_effect::compute_crate_effects(names, None, scratch);
    let heads = blaze_scope::items_record::buckets::OwnNames(names);
    let items_rec = blaze_scope::items_record::encode_with_effects(
        names,
        &heads,
        true,
        Some(effects.as_slice()),
        scratch,
    )
    .ok()?;
    let held_rec = blaze_scope::held_bodies_record::write(names, scratch).ok()?;
    let tree_slice = names.tree_record;
    if tree_slice.is_empty() {
        return None;
    }

    let held_bodies_key = ContentId::of(HELD_BODIES_DOMAIN, &held_rec);
    let held_bodies_digest = body_section_digest(BodySection::HeldBodies, &held_rec);
    let tree_record_key = ContentId::of(TREE_RECORD_DOMAIN, tree_slice);
    let tree_record_digest = body_section_digest(BodySection::Tree, tree_slice);
    let effect_items_key = ContentId::of(EFFECT_ITEMS_DOMAIN, &items_rec);

    let held_bodies_bytes = held_rec.to_vec();
    let tree_record_bytes = tree_slice.to_vec();
    let effect_items_bytes = items_rec.to_vec();

    Some(D189Sidecar {
        held_bodies_key,
        held_bodies_digest,
        held_bodies_bytes,
        tree_record_key,
        tree_record_digest,
        tree_record_bytes,
        effect_items_key,
        effect_items_bytes,
        held_count: u32::try_from(names.bodies.len()).unwrap_or(u32::MAX),
    })
}

/// What the crate `name`'s `CrateScope` task defines (end-state.md D157 + Pillar #4): its record's
/// [`WHOLE`] cell, its [`EXPORTS`] cell (what downstream `CrateScope` tasks read), and, for a crate
/// whose names read a file of the checkout (a `Surface` read: the crates an edit can move), the
/// [`CELLS`] mark, every row of its payload's cell table (preserving all keys needed by
/// `engine_bodies.rs`/`engine_heads.rs`), Pillar #4 `InterfaceCell::{ModNames, ModExports,
/// CrateMeta}` digests from `names_bytes`, and any D189 held-bodies/tree/effect-items cells.
/// Sorted by cell, each once (the engine's merge walk; rule 25).
fn cells_of<'a>(
    name: Name,
    record: &work::Record<SharedAlloc<'_>>,
    exports: &[u8],
    table: &[u8],
    names_bytes: &[u8],
    items_bytes: &[u8],
    d189: Option<&D189Sidecar>,
    api_digest: Option<ContentId>,
    alloc: SharedAlloc<'a>,
    bump: blaze_own::Bump<'_>,
) -> Result<(SVec<'a, (Cell, ContentId)>, ContentId), EngineCheckError> {
    const WHAT: &str = "the cells a `CrateScope` task defines (engine_names.rs `cells_of`)";
    // Each list sized once, to the cells it will hold, before its first push: the engine keeps
    // it for the rest of the command, so it is one block of its own length (rule 67's floor),
    // never a vector grown by doubling.
    let sized = |cells: usize| SVec::try_with_capacity_in(cells, alloc).map_err(|_| EngineCheckError::Grow { what: WHAT, had: 0 });
    let exports_id = exports_digest(exports);
    if !record.reads.iter().any(|(read, _)| read.kind == Kind::Surface) {
        let mut defines: SVec<'a, (Cell, ContentId)> = sized(2 + usize::from(api_digest.is_some()))?;
        EngineCheckError::push(&mut defines, (WHOLE, record.out), WHAT)?;
        EngineCheckError::push(&mut defines, (EXPORTS, exports_id), WHAT)?;
        if let Some(id) = api_digest {
            EngineCheckError::push(&mut defines, (API_SHARD, id), WHAT)?;
        }
        return Ok((defines, exports_id));
    }
    let row = blaze_scope::names_cells::TABLE_ROW;
    if table.len() % row != 0 {
        return Err(EngineCheckError::CellTable { task: name, what: "is not whole rows" });
    }
    // Pillar #4 + Goldilocks 3-grain: compute interface-grain cells (`ModNames`, `ModExports`,
    // `CrateMeta`, `ModImplRows`, tags 22..=25, strictly disjoint from `NameCell` tags 1..=21)
    // from `names_bytes`, `items_bytes`, and the precomputed `table` in bump scratch.
    let iface_bytes = if !names_bytes.is_empty() {
        let aligned = if names_bytes.as_ptr().align_offset(16) == 0 {
            names_bytes
        } else {
            blaze_scope::resolve::aligned(names_bytes, bump)
        };
        let verified = blaze_scope::names_record::Verified::check_header(aligned)
            .map_err(|_| EngineCheckError::CellTable { task: name, what: "has an invalid Names header" })?;
        let names_rec = blaze_scope::names_record::NamesRecord::open(verified);
        let items_rec = if items_bytes.is_empty() {
            None
        } else {
            let aligned_items = blaze_scope::resolve::aligned_ref(items_bytes, bump);
            Some(blaze_scope::items_record::ItemsRecord::open(aligned_items, bump.alloc())
                .map_err(|_| EngineCheckError::CellTable { task: name, what: "has an invalid Items record" })?)
        };
        Some(blaze_scope::names_cells::interface_table_with_cells(&names_rec, items_rec.as_ref(), table, bump.alloc())
            .map_err(|_| EngineCheckError::CellTable { task: name, what: "could not encode its interface cells" })?)
    } else {
        None
    };
    let iface_rows = iface_bytes.as_ref().map_or(0, |b| b.len() / row);
    let d189_cells = if d189.is_some() { 3usize } else { 0usize };
    // WHOLE, CELLS, EXPORTS, then one cell a row of `table`, Pillar #4 `InterfaceCell`s, and D189 cells.
    let mut defines: SVec<'a, (Cell, ContentId)> = sized(3 + table.len() / row + iface_rows + d189_cells + usize::from(api_digest.is_some()))?;
    EngineCheckError::push(&mut defines, (WHOLE, record.out), WHAT)?;
    EngineCheckError::push(&mut defines, (CELLS, ContentId::of(CELLS_DOMAIN, table)), WHAT)?;
    EngineCheckError::push(&mut defines, (EXPORTS, exports_id), WHAT)?;
    if let Some(id) = api_digest {
        EngineCheckError::push(&mut defines, (API_SHARD, id), WHAT)?;
    }
    let mut last: Option<[u8; 16]> = None;
    for bytes in table.chunks_exact(row) {
        let mut key = [0u8; 16];
        key.copy_from_slice(&bytes[..16]);
        let mut digest = [0u8; 16];
        digest.copy_from_slice(&bytes[16..]);
        // The table is sorted by key, each once (names_cells.rs `table`): a row out of order
        // would be a reader's binary search missing it, so it is refused here, not sorted.
        if last.map_or(false, |last| last >= key) {
            return Err(EngineCheckError::CellTable { task: name, what: "is not sorted by key, each once" });
        }
        last = Some(key);
        // The engine's own cells of a record are all but their first byte zero; a hashed key
        // equal to one would stand for two cells.
        if key[1..] == [0u8; 15] {
            return Err(EngineCheckError::CellTable { task: name, what: "holds a key equal to one of the engine's own cells" });
        }
        EngineCheckError::push(&mut defines, (Cell(key), blaze_scope::names_cells::expand_digest(digest)), WHAT)?;
    }
    if let Some(iface) = iface_bytes.as_ref() {
        for bytes in iface.chunks_exact(row) {
            let mut key = [0u8; 16];
            key.copy_from_slice(&bytes[..16]);
            let mut digest = [0u8; 16];
            digest.copy_from_slice(&bytes[16..]);
            if key[1..] == [0u8; 15] {
                return Err(EngineCheckError::CellTable { task: name, what: "holds an interface cell equal to one of the engine's own cells" });
            }
            EngineCheckError::push(&mut defines, (Cell(key), blaze_scope::names_cells::expand_digest(digest)), WHAT)?;
        }
    }
    if let Some(sidecar) = d189 {
        EngineCheckError::push(
            &mut defines,
            (d189_body_cell(blaze_scope::held_bodies_record::BodySection::HeldBodies), sidecar.held_bodies_digest),
            WHAT,
        )?;
        EngineCheckError::push(
            &mut defines,
            (d189_body_cell(blaze_scope::held_bodies_record::BodySection::Tree), sidecar.tree_record_digest),
            WHAT,
        )?;
        EngineCheckError::push(&mut defines, (d189_effect_items_cell(), sidecar.effect_items_key), WHAT)?;
    }
    defines.sort_unstable_by_key(|(cell, _)| *cell);
    defines.dedup_by_key(|(cell, _)| *cell);
    Ok((defines, exports_id))
}

/// Worker-side once-verified exports slot for committed (or copying-route) bytes: allocated once
/// per crate in the coordinator's frame, verified lazily on the first dependent worker thread
/// via `OnceLock` (rule 74), checking only header + section bounds + crate name in O(1) so
/// untouched pages of `core`/`alloc`/`std` CAS records are never faulted on edits.
struct LazyExports<'j> {
    bytes: &'j [u8],
    krate: &'j str,
    verified: OnceLock<Result<Verified<'j>, blaze_scope::crate_scope::RecordRead>>,
    bitmap: ModuleBitmap<'j>,
    digest: OnceLock<ContentId>,
    api_digest: Option<ContentId>,
}

impl<'j> LazyExports<'j> {
    fn new(bytes: &'j [u8], krate: &'j str, early_digest: Option<ContentId>) -> Self {
        let digest = early_digest.map_or_else(OnceLock::new, OnceLock::from);
        Self { bytes, krate, verified: OnceLock::new(), bitmap: ModuleBitmap::for_bytes(bytes), digest, api_digest: None }
    }

    fn verify(&'j self) -> Result<Verified<'j>, &'j blaze_scope::crate_scope::RecordRead> {
        self.verified
            .get_or_init(|| {
                record_checked_test(self.krate);
                Verified::check_header_with_bitmap(self.bytes, &self.bitmap)
            })
            .as_ref()
            .map(|proof| *proof)
    }

    fn digest(&self) -> ContentId {
        *self.digest.get_or_init(|| exports_digest(self.bytes))
    }
}

/// Worker-side once-verified exports slot for an uncommitted shared-arena record in a
/// `StoreSnapshot`: `CheckedHead::check_header` runs lazily once on the first dependent worker
/// thread and subsequent readers rebind in O(1) without pinning `Lent::kept_arenas`.
struct LazyUncommitted<'j> {
    offset: usize,
    len: usize,
    krate: &'j str,
    checked: OnceLock<Result<(CheckedHead, ContentId), blaze_scope::crate_scope::RecordRead>>,
    early_digest: Option<ContentId>,
    api_digest: Option<ContentId>,
}

impl<'j> LazyUncommitted<'j> {
    fn new(offset: usize, len: usize, krate: &'j str, early_digest: Option<ContentId>, api_digest: Option<ContentId>) -> Self {
        Self { offset, len, krate, checked: OnceLock::new(), early_digest, api_digest }
    }

    fn verify(&self, slice: &[u8]) -> Result<(CheckedHead, ContentId), &blaze_scope::crate_scope::RecordRead> {
        self.checked
            .get_or_init(|| {
                record_checked_test(self.krate);
                let head = CheckedHead::check_header(slice)?;
                let digest = self.early_digest.unwrap_or_else(|| exports_digest(slice));
                Ok((head, digest))
            })
            .as_ref()
            .map(|pair| *pair)
    }

    fn digest_with(&self, snap: Option<&crate::store::StoreSnapshot>, key: Key) -> Option<ContentId> {
        if let Some(id) = self.early_digest {
            return Some(id);
        }
        if let Some(Ok((_, digest))) = self.checked.get() {
            return Some(*digest);
        }
        let record = match snap?.get(key) {
            Ok(record) => record?,
            Err(refused) => {
                bstd::error::ignored(refused, Ignore::CoarserRead);
                return None;
            }
        };
        let end = self.offset.checked_add(self.len)?;
        let slice = record.get(self.offset..end)?;
        Some(exports_digest(slice))
    }
}

/// How a dependency's exports reach `Job::run`: verified lazily once on the first dependent
/// worker thread from a committed mapping ([`LazyExports`]) or short-lived uncommitted snapshot
/// ([`LazyUncommitted`]).
#[derive(Clone, Copy)]
enum ExportRef<'j> {
    Lazy(&'j LazyExports<'j>),
    LazyInSnapshot(&'j LazyUncommitted<'j>),
}

#[derive(Clone, Copy)]
enum UncommittedMapped<'w> {
    Lazy(&'w LazyUncommitted<'w>, bool),
    Unreadable(&'w str),
}

/// The mapped exports of a dependency, checked once ([`checked`] or [`checked_head`]), or its
/// failed out (the worker makes an error crate).
#[derive(Clone, Copy)]
struct Dependency<'j> {
    index: usize,
    input: Input,
    absent: bool,
    has_exports: bool,
    exports: Option<ExportRef<'j>>,
}

/// Scratch shared by successive producer walks. Only visited indices need clearing.
pub(crate) struct ProducerWalk<'j> {
    stack: Vec<usize, &'j Frame>,
    touched: Vec<usize, &'j Frame>,
    seen: Vec<bool, &'j Frame>,
    post: Vec<(usize, bool), &'j Frame>,
    ready: Vec<(u64, bool), &'j Frame>,
    generation: u64,
}

impl<'j> ProducerWalk<'j> {
    pub(crate) fn new(frame: &'j Frame) -> Self {
        Self { stack: Vec::new_in(frame), touched: Vec::new_in(frame), seen: Vec::new_in(frame),
            post: Vec::new_in(frame), ready: Vec::new_in(frame), generation: 1 }
    }

    /// A publication changed the engine's frontier.
    pub(crate) fn clear(&mut self) { self.generation += 1; }

    fn start(&mut self, at: usize, count: usize) {
        self.seen.resize(count, false);
        for index in self.touched.drain(..) {
            if let Some(seen) = self.seen.get_mut(index) {
                *seen = false;
            }
        }
        self.stack.clear();
        self.stack.push(at);
    }

    fn pop(&mut self) -> Result<Option<usize>, CliError> {
        while let Some(index) = self.stack.pop() {
            let seen = self.seen.get_mut(index).ok_or(CliError::Text { what: "invalid Names producer index" })?;
            if !core::mem::replace(seen, true) {
                self.touched.push(index);
                return Ok(Some(index));
            }
        }
        Ok(None)
    }
}

/// The immutable world columns a worker indexes. A mixed request keeps lending them
/// while the coordinator files new resolutions in `Names`; the slices contain only
/// descriptors, and the records and pack bytes stay in place.
#[derive(Clone, Copy)]
struct WorldColumns<'j> {
    crates: &'j [blaze_world::Crate<'j>],
    packs: crate::job_texts::SyncPacks<'j>,
    corrected: &'j [(u32, &'j str, &'j str)],
}

struct TimedName<'a> {
    answer: Result<WorkerAnswer<'a>, WorkerError>,
    /// When the coordinator admitted it ([`NamesQueue::submit`]): `start` minus this is the
    /// time it was queued for a worker slot (engine_times.rs `Times::queued`).
    submitted: u64,
    start: u64,
    end: u64,
    scratch: u64,
}

struct RunningName<'j, 'a> {
    task: EngineTask,
    done: &'j bstd::sync::Flag,
    waiter: &'j blaze_core::wait::Parker,
    clock: &'j bstd::clock::Clock,
    output: &'j blaze_core::lock::Lock<Option<TimedName<'a>>>,
    handle: bstd::task::Task<'j, ()>,
    #[cfg(test)]
    end_tick: Option<u64>,
}

struct WaitingName<'j, 'a> {
    probe: Probe,
    task: EngineTask,
    /// Reachability, source-weighted critical height, then Kahn poll rank, highest first.
    prio: u64,
    scope: &'j bstd::task::Scope<'j>,
    job: Job<'j, 'j>,
    script: Option<(Input, bool)>,
    blocked: Option<(Why, Option<blaze_own::String<SharedAlloc<'a>>>)>,
    root: &'j Dir<ReadWrite>,
    clock: &'j bstd::clock::Clock,
    board: &'j crate::engine_status::Board<'j>,
    outlined: &'j [Outlined<'j>],
    alloc: SharedAlloc<'a>,
    waiter: &'j blaze_core::wait::Parker,
    /// When it was admitted, ns since the clock's start ([`TimedName::submitted`]).
    submitted: u64,
}

impl PartialEq for WaitingName<'_, '_> {
    fn eq(&self, other: &Self) -> bool {
        self.prio == other.prio && self.job.at == other.job.at && self.task.planned.name == other.task.planned.name
    }
}

impl Eq for WaitingName<'_, '_> {}

impl PartialOrd for WaitingName<'_, '_> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for WaitingName<'_, '_> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        // `Heap4` is a min-heap: dispatch highest critical-path `prio` first, deterministic
        // tie-break on crate index `job.at` then task `Name` (rule 25).
        other
            .prio
            .cmp(&self.prio)
            .then_with(|| self.job.at.cmp(&other.job.at))
            .then_with(|| self.task.planned.name.cmp(&other.task.planned.name))
    }
}

impl<'j, 'a: 'j> WaitingName<'j, 'a> {
    fn start(self, frame: &'j Frame) -> RunningName<'j, 'a> {
        let Self { task, prio: _, scope, job, probe, script, blocked, root, clock, board, outlined, alloc, waiter, submitted } = self;
        let name = task.planned.name;
        #[cfg(test)]
        let end_tick = crate::engine_scripts::runner_clock().map(|sim| sim.names_admitted(name, job.crates[job.at].input.name)).filter(|tick| *tick > 0);
        let done: &'j bstd::sync::Flag = frame.alloc(bstd::sync::Flag::new());
        let output: &'j blaze_core::lock::Lock<Option<TimedName<'a>>> = frame.alloc(blaze_core::lock::Lock::new("engine.names.output", None));
        let notice = crate::engine_scripts::Notice::One { finished: done, waiter };
        let label = crate::engine_status::Label::of(job.crates.get(job.at).map_or("<unknown crate>", |row| row.input.name));
        let checkout = crate::source_tree::CheckoutBinding::capture();
        let handle = scope.may_overlap("crate scope", crate::names::SCOPE_FRAME, move |cx| {
            let _notice = notice;
            let _checkout = checkout.enter();
            let start = crate::engine_times::ns(clock.now().since_start());
            let shown = board.show(Stage::Names, label, 0, board.now(clock));
            let failure = |why, words| WorkerAnswer {
                done: crate::engine_tasks::failed_with(&task, failure_reads(job.deps, job.uncommitted_snap.as_deref(), script, job.macro_module, alloc), alloc),
                result: Err((TaskFailure { name, why }, words)),
                scope_bytes: crate::names::metered::ScopeBytes::default(),
            };
            let answer = match work::unwinding(|| match blocked {
                None => job.run(cx, root, &task, outlined, alloc, probe),
                Some((why, words)) => Ok(failure(why, words)),
            }) {
                Ok(answer) => answer,
                Err(work::Panicked) => Ok(failure(Why::Panicked { used: cx.frame().committed().widen_to::<u64>(), limit: crate::names::SCOPE_FRAME.widen_to::<u64>() }, None)),
            };
            shown.end(board.now(clock));
            *output.lock() = Some(TimedName { answer, submitted, start, end: crate::engine_times::ns(clock.now().since_start()), scratch: cx.frame().committed().widen_to::<u64>() });
            Ok::<(), Infallible>(())
        });
        RunningName { task, done, waiter, clock, output, handle, #[cfg(test)] end_tick }
    }
}

/// Jobs running beside Scripts. Nothing in a worker borrows the coordinator's mutable
/// names table, the store handle, or the engine's set of entered tasks.
pub(crate) struct NamesQueue<'j, 'a> {
    frame: &'j Frame,
    bump: blaze_own::Bump<'j>,
    local: blaze_own::Alloc<'j>,
    slots: &'j crate::engine_scripts::PoolSlots,
    columns: Option<WorldColumns<'j>>,
    walk: ProducerWalk<'j>,
    mapped: crate::guarded::Scratch<'j, Option<(Input, Mapped<'j>)>>,
    /// Short-lived snapshot of the current uncommitted shared arena, keyed by `store.commits()`:
    /// dropped as soon as a commit advances so `Arc<Arena>` frees without pinning `kept_arenas`.
    uncommitted_snap: Option<(u32, crate::store::SharedSnapshot)>,
    uncommitted_mapped: crate::guarded::Scratch<'j, Option<(Input, UncommittedMapped<'j>)>>,
    /// Exports digests already computed on the producing crate's worker (`finish`), indexed by
    /// crate index `at`, so downstream crates skip re-hashing `exports_digest`.
    early_digests: crate::guarded::Scratch<'j, Option<(Key, ContentId)>>,
    /// Stage-scoped compiled declarative macro cache + Wave-0 pre-parsed outline cache shared
    /// across all `Names` jobs in this run.
    shared_prepares: Option<crate::names::SharedPrepares>,
    /// Stage-scoped Wave-0 pre-parsed ZIR outline cache.
    preparsed_outlines: Option<engine_outlines::PreparsedOutlines>,
    /// Bottom-up Graham/Hu Critical-Path + LPT source-bytes heights computed after Wave-0.
    lpt_critical_heights: Vec<u64, Global>,
    /// High-water mark of concurrently running `Names` workers in this queue.
    max_in_flight: u32,
    width: usize,
    order: BTreeMap<(bool, core::cmp::Reverse<u32>, u16, Name), EngineTask, &'j Frame>,
    waiting: Heap4<WaitingName<'j, 'a>, &'j Frame>,
    running: BTreeMap<Name, RunningName<'j, 'a>, &'j Frame>,
    ended: crate::guarded::Scratch<'j, bstd::task::Task<'j, ()>>,
    answered: BTreeMap<Name, (EngineTask, TimedName<'a>), &'j Frame>,
    scratch: BTreeMap<u16, blaze_scope::GuardedVec<'j, (u64, Name)>, &'j Frame>,
    /// Each admitted task's producers, (the task, a producer), handed to the times as tasks
    /// are filed ([`NamesQueue::finish`]).
    edges: crate::guarded::Scratch<'j, (Name, Name)>,
    // Drop after all queue entries that borrow the reader's arena.
    reader: Option<crate::names::QueueReader>,
}

impl<'j, 'a: 'j> NamesQueue<'j, 'a> {
    pub(crate) fn new(frame: &'j Frame, local: blaze_own::Alloc<'j>, slots: &'j crate::engine_scripts::PoolSlots) -> Self {
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        with alloc = bump.alloc() {
            Self {
                frame, bump, local, slots, columns: None, walk: ProducerWalk::new(frame),
                mapped: crate::guarded::Scratch::new(), uncommitted_snap: None,
                uncommitted_mapped: crate::guarded::Scratch::new(), early_digests: crate::guarded::Scratch::new(),
                shared_prepares: None, preparsed_outlines: None, lpt_critical_heights: Vec::new_in(Global),
                max_in_flight: 0, width: 1, order: BTreeMap::new_in(frame), waiting: Heap4::new_in(frame),
                running: BTreeMap::new_in(frame), answered: BTreeMap::new_in(frame), scratch: BTreeMap::new_in(frame),
                ended: crate::guarded::Scratch::new(), edges: crate::guarded::Scratch::new(), reader: None,
            }
        }
    }

    pub(crate) fn is_empty(&self) -> bool { self.order.is_empty() }

    pub(crate) fn running_len(&self) -> usize { self.running.len() }

    pub(crate) fn active_names(&self) -> usize { self.waiting.len() + self.running.len() }

    pub(crate) fn queued_len(&self) -> usize { self.order.len().max(self.waiting.len()) }

    pub(crate) fn has_completion(&self) -> bool {
        self.running.values().any(|r| r.done.is_set())
    }

    /// Filing priority is computed from the plan alone. File a non-leaf to expose
    /// downstream work before waiting on a leaf.
    pub(crate) fn first(&self) -> Option<EngineTask> {
        self.order.first_key_value().map(|(_, task)| *task)
    }

    /// Highest-priority ALREADY-FINISHED `Names` task (non-leaf highest critical-path priority,
    /// lowest wave, then Name), eliminating wave-wide and hash-order head-of-line blocking.
    pub(crate) fn first_ready(&self) -> Option<EngineTask> {
        self.order
            .iter()
            .find(|((_, _, _, name), _)| self.answered.contains_key(name))
            .map(|(_, task)| *task)
    }

    /// Next ALREADY-FINISHED `Names` task in `phase` (if `feeds_only`, restricted to non-leaf
    /// tasks so leaf crates do not delay admitting newly unblocked downstream waves).
    pub(crate) fn next_ready_in_phase(&self, phase: blaze_engine::Phase, feeds_only: bool) -> Option<EngineTask> {
        self.order
            .iter()
            .find(|((is_leaf, _, _, name), task)| {
                task.planned.phase == phase && (!feeds_only || !*is_leaf) && self.answered.contains_key(name)
            })
            .map(|(_, task)| *task)
    }

    #[cfg(test)]
    fn next_virtual(&self) -> Option<(u64, Name)> {
        self.running.values().filter_map(|r| r.end_tick.map(|tick| (tick, r.task.planned.name))).min()
    }

    #[cfg(test)]
    pub(crate) fn next_tick(&self) -> Option<u64> {
        self.next_virtual().map(|(tick, _)| tick)
    }

    pub(crate) fn dispatch(&mut self) -> Result<(), CliError> {
        while self.running.len() < self.width && self.slots.free() {
            let Some(waiting) = self.waiting.pop() else { break };
            let name = waiting.task.planned.name;
            // A name runs once: `Admissions::admit` refuses a second admission, so a running
            // task under this name is the coordinator's bug, and its handle is never overwritten
            // (an overwrite dropped the live task unjoined).
            match self.running.entry(name) {
                blaze_own::btree::Entry::Vacant(slot) => {
                    self.slots.take()?;
                    slot.insert(waiting.start(self.frame));
                    let live = u32::try_from(self.running.len()).unwrap_or(u32::MAX);
                    if live > self.max_in_flight {
                        self.max_in_flight = live;
                    }
                }
                blaze_own::btree::Entry::Occupied(_) => return Err(EngineCheckError::Twice { task: name }.into()),
            }
        }
        Ok(())
    }

    /// Return a worker slot without publishing. Either stage can take the slot when
    /// the coordinator next dispatches; `first` decides publication.
    pub(crate) fn observe_next(&mut self, cx: &Cx) -> Result<(), CliError> {
        let next = || -> Result<Name, CliError> {
            let run = self.running.values().next().ok_or_else(|| CliError::Text { what: "the Names completion queue has no crate worker (engine_names.rs)" })?;
            crate::engine_scripts::wait_finished(cx, run.clock, run.waiter, || self.running.values().any(|r| r.done.is_set()), "a ready crate scope to finish", self.running.len())?;
            self.running.iter().find(|(_, r)| r.done.is_set()).map(|(&name, _)| name)
                .ok_or_else(|| CliError::Text { what: "no completed Names task remained ready after the wait" })
        };
        #[cfg(test)]
        let name = if let Some((tick, name)) = self.next_virtual() {
            crate::engine_scripts::runner_clock().expect("a Names task with a simulated end has a clock").names_finished(name, tick);
            name
        } else { next()? };
        #[cfg(not(test))]
        let name = next()?;
        let run = self.running.get(&name).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::NamesRunning, key: name })?;
        crate::engine_scripts::wait_finished(cx, run.clock, run.waiter, || run.done.is_set(), "the selected Names output", self.running.len())?;
        let run = self.running.remove(&name).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::NamesRunning, key: name })?;
        // A bstd join may run unrelated jobs while the signalled closure is
        // returning. Take its published result now, join after both stages end.
        with alloc = self.bump.alloc() { self.ended.push(run.handle); }
        self.slots.release()?;
        let timed = run.output.lock().take().ok_or_else(|| CliError::Text { what: "a Names worker ended before publishing its output (engine_names.rs)" })?;
        self.answered.insert(name, (run.task, timed));
        Ok(())
    }

    pub(crate) fn is_finished(&self, name: Name) -> bool {
        self.answered.contains_key(&name)
    }

    pub(crate) fn set_width(&mut self, scope: &bstd::task::Scope<'_>, handles: &Handles<'_, '_>, _runnable_scripts: usize) -> core::num::NonZeroU32 {
        let width = handles.workers.get().min(scope.workers());
        #[cfg(test)]
        let width = if crate::engine_scripts::runner_clock().is_some() { handles.workers.get() } else { width };
        let workers = core::num::NonZeroU32::new(width).unwrap_or(core::num::NonZeroU32::MIN);
        // Scripts always dispatch first in `Pipeline::admit` and `Pipeline::collect`, taking every
        // pool slot runnable scripts can actually use; `Names` fills every remaining free slot up
        // to the full pool `width` without an artificial `width / 2` throttle.
        self.width = usize::try_from(workers.get()).unwrap_or(1);
        workers
    }

    /// Snapshot the inputs the selected task can read before admitting it. The worker
    /// then needs neither a producer wait nor access to a changing input table.
    #[expect(clippy::too_many_arguments, reason = "one worker scope and the request's store, names, and timing handles")]
    pub(crate) fn submit<'r: 'j, 'f: 'j>(
        &mut self, scope: &'j bstd::task::Scope<'j>, cx: &Cx, stage: &mut NamesStage<'f>,
        store: &mut dyn crate::store::Store<'r>, read: &mut EngineRecords<'r>, view: blaze_engine::View<'_, '_>,
        handles: &Handles<'j, 'f>, task: EngineTask, alloc: SharedAlloc<'a>, frame: &'f Frame,
        waiter: &'j blaze_core::wait::Parker, runnable_scripts: usize,
    ) -> Result<(), CliError> {
        let name = task.planned.name;
        stage.admissions.admit(name)?;
        let feeds_names = stage.feeds_names(name);
        let prio = stage.prio(name);
        let names = stage.names.as_ref().ok_or(EngineCheckError::MissingEntry { task: name, table: Table::NamesWorld, key: name })?;
        // A names task runs: the world is made now if no task made it yet (as `run_phase`).
        let made = match names.made_or_make(cx, handles.root, store, handles.env, crate::names::NeededBy::NamesTask)? {
            Ok(made) => made,
            Err(why) => return Err(EngineCheckError::NamesWorld(why).into()),
        };
        // SAFETY: only arena- or command-backed descriptors enter jobs. Results own their
        // data. drain joins workers and discards queued views before releasing the lease.
        #[expect(unsafe_code, reason = "the queue holds the reader through worker joins")]
        let world = unsafe { made.world_for_queue(&mut self.reader) };
        let at = names.crate_at(name.subject).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::WorldCrates, key: name })?;
        let runner = if stage.dag().map_or(true, |dag| dag.uses_proc_macro(at)) {
            NamesStage::runner(cx, names, made, handles, frame)
        } else {
            Ok(None)
        };
        let columns = *self.columns.get_or_insert_with(|| WorldColumns {
            crates: self.frame.alloc_slice_copy(&world.crates),
            packs: match made.lazy_trees() {
                Some(lazy) => crate::job_texts::SyncPacks::SyncLazy(lazy, &handles.env.fs),
                None => crate::job_texts::SyncPacks::Open(self.frame.alloc_slice_copy(world.texts.packs())),
            },
            corrected: self.frame.alloc_slice_copy(world.texts.corrected()),
        });
        let invalid = || EngineCheckError::MissingEntry { task: name, table: Table::WorldCrates, key: name };
        let current = columns.crates.get(at).ok_or_else(invalid)?;
        let krate = current.input.name;
        #[cfg(test)]
        if let Some(clock) = crate::engine_scripts::runner_clock() { clock.names_entered(name, krate); }
        let script = names.script_of(at).map(|script| lookup(&stage.made, name, script, stage.failed_out)).transpose()?;
        let macro_module = macro_module_input(&stage.made, names.list(), at, name, stage.failed_out)?;
        let refused = |what| Why::Refused { what, rule: crate::names::RULE };
        let mut gate = match (runner, world.refusal(at), script, macro_module) {
            (Err(words), _, _, _) => Err((refused("the proc-macro runner could not be made"), Some(blaze_own::String::from_str_in(words, alloc)))),
            (_, Some(reason), _, _) => Err((refused("a crate the toolchain shelf cannot build"), Some(blaze_own::text::format(alloc, core::format_args!("crate `{krate}`: {reason}"))))),
            (_, _, Some((input, true)), _) => Err((Why::Waited { on: input.name }, None)),
            (_, _, _, Some((input, true))) => Err((Why::Waited { on: input.name }, None)),
            (Ok(procs), None, _, _) => match proc_module_gate(procs, at, krate, alloc) {
                Some(blocked) => Err(blocked),
                None => Ok(procs),
            },
        };
        let script_bytes = match (gate.is_ok(), script) {
            (true, Some((input, _))) => Some((input, self.frame.alloc(work::payload(cx, store, &input, self.frame)?).payload())),
            (false, _) | (true, None) => None,
        };
        let all = world.sysroot;
        // Its producers for the stage's critical path (engine_times.rs `Times::names_path`):
        // each direct dependency's Names task and its crate's Scripts task.
        for g in edges_of(current, all, at) {
            let producer = *stage.crate_names.get(g).ok_or_else(invalid)?;
            with alloc = self.bump.alloc() { self.edges.push((name, producer)); }
        }
        if let Some((input, _)) = script {
            with alloc = self.bump.alloc() { self.edges.push((name, input.name)); }
        }
        if let Some((input, _)) = macro_module {
            with alloc = self.bump.alloc() { self.edges.push((name, input.name)); }
        }
        let commits = store.commits();
        if self.uncommitted_snap.as_ref().map_or(false, |(was, _)| *was != commits) {
            self.uncommitted_snap = None;
            self.uncommitted_mapped.clear();
        }
        with alloc = self.bump.alloc() {
            self.mapped.resize(columns.crates.len(), None);
            self.uncommitted_mapped.resize(columns.crates.len(), None);
            self.early_digests.resize(columns.crates.len(), None);
        }
        self.walk.start(at, columns.crates.len());
        let mut deps = Vec::new_in(self.frame);
        let route = crate::engine_memory::route_now();
        let mut exports = ReadExports { read, route };
        let mut unreadable: Option<(usize, &str)> = None;
        let mut needs_uncommitted_snap = false;
        while let Some(g) = self.walk.pop()? {
            let dependency = columns.crates.get(g).ok_or_else(invalid)?;
            self.walk.stack.extend(edges_of(dependency, all, g));
            if g == at { continue; }
            let (input, absent) = lookup(&stage.made, name, *stage.crate_names.get(g).ok_or_else(invalid)?, stage.failed_out)?;
            let mut dep = Dependency { index: g, input, absent, has_exports: false, exports: None };
            if gate.is_ok() {
                let krate_g = dependency.input.name;
                let early_digest = self
                    .early_digests
                    .get(g)
                    .copied()
                    .flatten()
                    .and_then(|(key, id)| (key == input.at).then_some(id));
                if let Some((_, mapped)) = self.mapped.get(g).copied().flatten().filter(|(previous, _)| *previous == input) {
                    match mapped {
                        Mapped::Lazy(lazy, has_exports) => {
                            dep.exports = Some(ExportRef::Lazy(lazy));
                            dep.has_exports = has_exports;
                        }
                        Mapped::Failed => {}
                        Mapped::Unreadable(why) => {
                            if unreadable.map_or(true, |(first, _)| g < first) {
                                unreadable = Some((g, why));
                            }
                        }
                    }
                } else if let Some((_, mapped)) = self.uncommitted_mapped.get(g).copied().flatten().filter(|(previous, _)| *previous == input) {
                    match mapped {
                        UncommittedMapped::Lazy(lazy, has_exports) => {
                            dep.exports = Some(ExportRef::LazyInSnapshot(lazy));
                            dep.has_exports = has_exports;
                            needs_uncommitted_snap = true;
                        }
                        UncommittedMapped::Unreadable(why) => {
                            if unreadable.map_or(true, |(first, _)| g < first) {
                                unreadable = Some((g, why));
                            }
                        }
                    }
                } else if input.out == stage.failed_out {
                    if let Some(slot) = self.mapped.get_mut(g) {
                        *slot = Some((input, Mapped::Failed));
                    }
                } else if let Some((lazy, defined)) = stage.sidecars.upstream(
                    cx, store, input, krate_g, self.frame, exports.read, &view,
                )? {
                    *self.mapped.get_mut(g).ok_or_else(invalid)? = Some((input, Mapped::Lazy(lazy, defined)));
                    dep.exports = Some(ExportRef::Lazy(lazy));
                    dep.has_exports = defined;
                } else {
                    match exports.exports_committed(cx, store, &input, krate_g, self.local) {
                        Ok(Some(bytes)) => {
                            let (lazy, has_exports) = stage.sidecars.mapped_exports(input, bytes, krate_g, early_digest, &view);
                            let lazy = self.frame.alloc(lazy);
                            if let Some(slot) = self.mapped.get_mut(g) {
                                *slot = Some((input, Mapped::Lazy(lazy, has_exports)));
                            }
                            dep.exports = Some(ExportRef::Lazy(lazy));
                            dep.has_exports = has_exports;
                        }
                        Ok(None) => {
                            // Uncommitted shared-arena record: read via a short-lived snapshot so
                            // `Lent::shared_lent` stays false and the arena frees on commit.
                            let use_snapshot = matches!(route, crate::engine_memory::ExportsRoute::InPlace);
                            if use_snapshot {
                                let has_key = match &self.uncommitted_snap {
                                    Some((_, snap)) => match snap.get(input.at) {
                                        Ok(got) => got.is_some(),
                                        Err(refused) => {
                                            bstd::error::ignored(refused, Ignore::FreshSnapshot);
                                            false
                                        }
                                    },
                                    None => false,
                                };
                                if !has_key {
                                    self.uncommitted_snap = store.snapshot()?.map(|snap| (commits, snap));
                                }
                            }
                            if let Some((_, snap)) = self.uncommitted_snap.as_ref().filter(|_| use_snapshot) {
                                match exports.exports_from_snapshot(snap.as_ref(), &input, krate_g, self.local) {
                                    Ok((bytes, offset, len)) => {
                                        let cell_digest = blaze_engine::CellDigests::cell(&view, &CellId { of: input.name, cell: EXPORTS });
                                        let api_digest = stage.sidecars.pending.get(&input.at).map(|s| s.summary.api_digest);
                                        let defined = cell_digest != blaze_drive::key::ABSENT && usable_exports(bytes);
                                        let has_exports = api_digest.is_some() || defined;
                                        let known_digest = early_digest.or_else(|| defined.then_some(cell_digest));
                                        let lazy = self.frame.alloc(LazyUncommitted::new(offset, len, krate_g, known_digest, api_digest));
                                        if let Some(slot) = self.uncommitted_mapped.get_mut(g) {
                                            *slot = Some((input, UncommittedMapped::Lazy(lazy, has_exports)));
                                        }
                                        dep.exports = Some(ExportRef::LazyInSnapshot(lazy));
                                        dep.has_exports = has_exports;
                                        needs_uncommitted_snap = true;
                                    }
                                    Err(ReadError::Load(crate::front_load::LoadError::Store(error))) => return Err(error),
                                    Err(error) => {
                                        let why = blaze_own::text::format(self.frame, core::format_args!("{error}")).into_bump_str();
                                        bstd::error::ignored(error, Ignore::SaidInRefusal);
                                        if let Some(slot) = self.uncommitted_mapped.get_mut(g) {
                                            *slot = Some((input, UncommittedMapped::Unreadable(why)));
                                        }
                                        if unreadable.map_or(true, |(first, _)| g < first) {
                                            unreadable = Some((g, why));
                                        }
                                    }
                                }
                            } else {
                                // `Copying` test control (or non-snapshot test store).
                                match exports.exports(cx, store, &input, krate_g, self.frame, self.local) {
                                    Ok(bytes) => {
                                        let (lazy, has_exports) = stage.sidecars.mapped_exports(input, bytes, krate_g, early_digest, &view);
                                        let lazy = self.frame.alloc(lazy);
                                        if let Some(slot) = self.mapped.get_mut(g) {
                                            *slot = Some((input, Mapped::Lazy(lazy, has_exports)));
                                        }
                                        dep.exports = Some(ExportRef::Lazy(lazy));
                                        dep.has_exports = has_exports;
                                    }
                                    Err(ReadError::Load(crate::front_load::LoadError::Store(error))) => return Err(error),
                                    Err(error) => {
                                        let why = blaze_own::text::format(self.frame, core::format_args!("{error}")).into_bump_str();
                                        bstd::error::ignored(error, Ignore::SaidInRefusal);
                                        if let Some(slot) = self.mapped.get_mut(g) {
                                            *slot = Some((input, Mapped::Unreadable(why)));
                                        }
                                        if unreadable.map_or(true, |(first, _)| g < first) {
                                            unreadable = Some((g, why));
                                        }
                                    }
                                }
                            }
                        }
                        Err(ReadError::Load(crate::front_load::LoadError::Store(error))) => return Err(error),
                        Err(error) => {
                            let why = blaze_own::text::format(self.frame, core::format_args!("{error}")).into_bump_str();
                            bstd::error::ignored(error, Ignore::SaidInRefusal);
                            if let Some(slot) = self.mapped.get_mut(g) {
                                *slot = Some((input, Mapped::Unreadable(why)));
                            }
                            if unreadable.map_or(true, |(first, _)| g < first) {
                                unreadable = Some((g, why));
                            }
                        }
                    }
                }
            }
            dep.has_exports &= !dependency.proc_macro;
            deps.push(dep);
        }
        deps.sort_unstable_by_key(|dep| dep.index);
        let deps: &'j [Dependency<'j>] = deps.into_bump_slice();
        if let Some((g, why)) = unreadable {
            let dependency = columns.crates.get(g).ok_or_else(invalid)?;
            let words = blaze_own::text::format(alloc, core::format_args!("crate `{krate}`: the record of its dependency `{}`: {why}", dependency.input.name));
            gate = Err((refused("a dependency's record"), Some(words)));
        }
        let source = if gate.is_ok() { world.texts.crate_env(at) } else { None };
        let env = if let Some(source) = source {
            match EnvLent::new(source).copy_in(self.bump) {
                Ok(copy) => Some(EnvLent::new(self.frame.alloc(copy))),
                Err(error) => {
                    gate = Err((refused("a crate's environment"), Some(blaze_own::text::format(alloc, core::format_args!("crate `{krate}`: its environment's build-script record did not open again: {error:?}")))));
                    None
                }
            }
        } else { None };
        let workers = self.set_width(scope, handles, runnable_scripts);
        let uncommitted_snap = if gate.is_ok() && needs_uncommitted_snap {
            self.uncommitted_snap.as_ref().map(|(_, snap)| Share::share(snap))
        } else {
            None
        };
        let prev_scope_key = stage
            .made
            .binary_search_by_key(&name, |(n, _)| *n)
            .ok()
            .and_then(|idx| stage.made[idx].1)
            .filter(|&(_, out)| out != stage.failed_out)
            .map(|(k, _)| k);
        let prev_snap = if gate.is_ok() && prev_scope_key.is_some() {
            if self.uncommitted_snap.is_none() {
                self.uncommitted_snap = store.snapshot()?.map(|snap| (commits, snap));
            }
            self.uncommitted_snap.as_ref().map(|(_, snap)| Share::share(snap))
        } else {
            None
        };
        if self.shared_prepares.is_none() {
            // Never open a sealed pack speculatively. Its exact dependency
            // identities become available only when its task is admitted.
            let mut target_crates = blaze_scope::GuardedVec::new_in(handles.env.heap.shared().local());
            for c in 0..columns.crates.len() {
                if *stage.closed.get(c).ok_or_else(invalid)? || world.refusal(c).is_some() {
                    continue;
                }
                let uncached = c == at
                    || stage
                        .crate_names
                        .get(c)
                        .map_or(false, |n| stage.made.binary_search_by_key(n, |(m, _)| *m).is_err());
                if uncached {
                    target_crates.push(c);
                }
            }
            let cache = engine_outlines::PreparsedOutlines::new(handles.env.heap.shared());
            let outcome = engine_outlines::preparse_world_outlines(
                cx,
                columns.crates,
                &target_crates,
                columns.packs,
                columns.corrected,
                handles.root,
                handles.outlined,
                handles.workers,
                &handles.env.clock,
                &cache,
                handles.env.heap.shared(),
            )?;
            if let Some(dag) = stage.dag() {
                self.lpt_critical_heights = engine_outlines::reweight_critical_heights(dag, &outcome.crate_source_bytes);
            }
            stage.parallel_stats.apply_preparse(outcome.stats);
            self.shared_prepares = Some(crate::names::SharedPrepares::with_outlines(handles.env.heap.shared(), cache.share())
                .map_err(prepares_error)?);
            self.preparsed_outlines = Some(cache);
        }
        let probe = if let Some(target) = stage.target.filter(|_| stage.closed.get(at) == Some(&true) && !handles.oracle.on() && matches!(&gate, Ok(None))) {
            probe_scope(cx, store, handles, &task, current, names.list().env_facts(at), target, deps, script, macro_module)?
        } else {
            Probe::default()
        };
        // The coordinator supplies bit 63 (reachable) and bits 0..32 (poll rank).
        // Fill bits 32..63 from the preparse, which also sees off-workspace sources.
        let rank = stage.dispatch_ranks.get(at).copied().unwrap_or(0);
        let height = self.lpt_critical_heights.get(at).copied().filter(|&h| h > 0)
            .unwrap_or_else(|| u64::from(prio));
        let dispatch_prio = rank | (height.min(u64::from(u32::MAX >> 1)) << 32);
        let job = Job { at, crates: columns.crates, all, deps, uncommitted_snap, prev_scope_key, prev_snap, script: script_bytes, macro_module, home_root: handles.env.home_root(), env, packs: columns.packs,
            corrected: columns.corrected, procs: gate.as_ref().ok().copied().flatten(), kept: handles.env.heap.shared(),
            shared_prepares: self.shared_prepares.as_ref().map(crate::names::SharedPrepares::share),
            workers, oracle: handles.oracle, clock: &handles.env.clock, board: handles.board, serve: handles.serve(),
            unsafe_policy: handles.unsafe_policy };
        self.order.insert((!feeds_names, core::cmp::Reverse(prio), task.planned.phase.wave, name), task);
        self.waiting.push(WaitingName { task, prio: dispatch_prio, scope, job, probe, script, blocked: gate.err(), root: handles.root, clock: &handles.env.clock,
            board: handles.board, outlined: handles.outlined, alloc, waiter, submitted: crate::engine_times::ns(handles.env.clock.now().since_start()) });
        Ok(())
    }

    pub(crate) fn finish<'f>(
        &mut self, _cx: &Cx, name: Name, stage: &mut NamesStage<'f>, buffer: &mut Buffer<'a>,
        times: &mut crate::engine_times::Times, frame: &'f Frame,
    ) -> Result<(), CliError> {
        let (task, timed) = self.answered.remove(&name).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::NamesAnswered, key: name })?;
        let key = (!stage.feeds_names(name), core::cmp::Reverse(stage.prio(name)), task.planned.phase.wave, name);
        self.order.remove(&key).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::NamesOrder, key: name })?;
        times.interval(name, timed.start, timed.end);
        times.queued(name, timed.submitted, timed.start);
        times.depends(&self.edges);
        self.edges.clear();
        times.names_width(u32::try_from(self.width).unwrap_or(u32::MAX));
        stage.parallel_stats.note_in_flight(self.max_in_flight);
        stage.parallel_stats.record_task(timed.start, timed.end);
        if let Some(cache) = self.preparsed_outlines.as_ref() {
            stage.parallel_stats.apply_preparse(cache.stats());
        }
        let answer = timed.answer?.into_completion(frame)?;
        if let Ok(finished) = &answer.result {
            if let Some(at) = stage.names.as_ref().and_then(|names| names.crate_at(name.subject)) {
                if self.early_digests.len() <= at {
                    with alloc = self.bump.alloc() { self.early_digests.resize(at.saturating_add(1), None); }
                }
                if let Some(slot) = self.early_digests.get_mut(at) {
                    *slot = Some((finished.key, finished.exports_id));
                }
            }
        }
        stage.memory.scope_bytes(answer.scope_bytes);
        stage.file(&task, answer, buffer)?;
        self.scratch.entry(task.planned.phase.wave).or_insert_with(|| blaze_scope::GuardedVec::new_in(self.bump.alloc())).push((timed.scratch, name));
        if self.order.is_empty() {
            while let Some((wave, mut scratch)) = self.scratch.pop_first() {
                stage.memory.wave(wave, self.frame.committed().widen_to::<u64>(), &mut scratch, u32::try_from(self.width).unwrap_or(u32::MAX));
            }
        }
        Ok(())
    }

    pub(crate) fn wait_running(&self, cx: &Cx) -> Result<(), CliError> {
        if let Some(run) = self.running.values().next() {
            crate::engine_scripts::wait_finished(cx, run.clock, run.waiter, || self.running.values().all(|r| r.done.is_set()), "the submitted Names workers to end", self.running.len())?;
        }
        Ok(())
    }

    /// Close every linear handle after both stages have published their final
    /// output slots. An error's unfiled worker output owns allocations too.
    pub(crate) fn drain(&mut self, cx: &Cx) -> Result<(), CliError> {
        let mut error = None;
        while let Some((_, run)) = self.running.pop_first() {
            if let Err(why) = run.handle.join(cx) {
                error.get_or_insert(CliError::Pool(why));
            }
            drop(run.output.lock().take());
            if let Err(why) = self.slots.release() {
                error.get_or_insert(why);
            }
        }
        while let Some(handle) = self.ended.pop() {
            if let Err(why) = handle.join(cx) {
                error.get_or_insert(CliError::Pool(why));
            }
        }
        // A failed admission can leave jobs that never started.
        self.waiting.clear();
        self.uncommitted_snap = None;
        self.uncommitted_mapped.clear();
        self.mapped.clear();
        self.columns = None;
        self.shared_prepares = None;
        self.preparsed_outlines = None;
        self.lpt_critical_heights.clear();
        self.reader = None;
        match error {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }
}

enum Blocked<'j> {
    Runner(&'j str),
    Shelf(&'j blaze_scope::units::UnitsError<'j>),
    Script(Name),
    MacroModule(Name),
    ProcModule(&'j str),
}

/// Checks whether a proc-macro crate's registered module in `procs` is unavailable (missing or
/// unreadable), returning a typed `Why::Refused` gate error instead of letting `CrateScope`
/// silently fall back to parsing source text (rule 3).
fn proc_module_gate<'a>(
    procs: Option<&crate::proc_runner::ProcRunner<'_>>,
    at: usize,
    krate: &str,
    alloc: SharedAlloc<'a>,
) -> Option<(Why, Option<blaze_own::String<SharedAlloc<'a>>>)> {
    let error = procs?.exports_of(at).err()?;
    Some((
        Why::Refused { what: "a proc-macro crate's compiled module is unavailable", rule: crate::names::RULE },
        Some(blaze_own::text::format(alloc, core::format_args!("crate `{krate}`: {error}"))),
    ))
}

/// The input `name` (a dependency's names or the crate's script) as made so far. A name not in
/// `made` is a NEED, not a table's slip: `task` reads an input its plan did not hand it (a
/// producer not yet ended, the planner's bug), so it is [`EngineCheckError::Unseen`] naming that
/// read (engine_script_reads_e2e_tests.rs `control_early_names_admission_reads_a_missing_script_cfg`).
fn lookup(made: &[(Name, Option<(Key, ContentId)>)], task: Name, name: Name, failed: ContentId) -> Result<(Input, bool), EngineCheckError> {
    let i = made.binary_search_by_key(&name, |row| row.0).map_err(|_| EngineCheckError::Unseen { task, read: name })?;
    let value = made[i].1;
    let (at, out) = value.unwrap_or((Key::default(), failed));
    Ok((Input { name, at, out }, value.is_none()))
}

/// The `Kind::MacroModule` producer task for non-toolchain proc-macro crate `at`, or `None`.
pub(crate) fn macro_module_of(
    list: &blaze_world::crate_list::CrateList<'_>,
    at: usize,
) -> Option<Name> {
    use blaze_world::crate_list::CrateGraph as _;
    (!list.toolchain(at) && list.proc_macro(at)).then(|| {
        Name::new(Kind::MacroModule, crate::macros::subject_of(list.package(at), list.version(at)))
    })
}

/// Returns the settled `Kind::MacroModule` input for proc-macro crate `at`, paired with whether
/// that `MacroModule` task failed (`absent = true`, recorded as `ABSENT` so a subsequent module
/// compile success wakes this `CrateScope`, rule 21).
///
/// Refuses a prematurely admitted proc-macro crate whose `MacroModule` has not yet been marked in
/// `made` with `EngineCheckError::Unseen` (rules 3 and 21).
fn macro_module_input(
    made: &[(Name, Option<(Key, ContentId)>)],
    list: &blaze_world::crate_list::CrateList<'_>,
    at: usize,
    task: Name,
    failed_out: ContentId,
) -> Result<Option<(Input, bool)>, EngineCheckError> {
    macro_module_of(list, at).map(|mm| lookup(made, task, mm, failed_out)).transpose()
}

fn input_cell(input: Input, absent: bool) -> (CellId, ContentId) {
    (CellId { of: input.name, cell: WHOLE }, if absent { blaze_drive::key::ABSENT } else { input.out })
}

fn dep_input_cell(dep: &Dependency<'_>, snap: Option<&crate::store::StoreSnapshot>) -> (CellId, ContentId) {
    match (dep.absent, dep.has_exports, dep.exports) {
        (false, true, Some(ExportRef::Lazy(lazy))) => match lazy.api_digest {
            Some(id) => (CellId { of: dep.input.name, cell: API_SHARD }, id),
            None => (CellId { of: dep.input.name, cell: EXPORTS }, lazy.digest()),
        },
        (false, true, Some(ExportRef::LazyInSnapshot(lazy))) => {
            if let Some(id) = lazy.api_digest {
                (CellId { of: dep.input.name, cell: API_SHARD }, id)
            } else if let Some(digest) = lazy.digest_with(snap, dep.input.at) {
                (CellId { of: dep.input.name, cell: EXPORTS }, digest)
            } else {
                input_cell(dep.input, dep.absent)
            }
        }
        (true, _, _) | (false, false, _) | (false, true, None) => input_cell(dep.input, dep.absent),
    }
}

fn failure_reads<'a>(
    deps: &[Dependency<'_>],
    snap: Option<&crate::store::StoreSnapshot>,
    script: Option<(Input, bool)>,
    macro_module: Option<(Input, bool)>,
    alloc: SharedAlloc<'a>,
) -> SVec<'a, (CellId, ContentId)> {
    let mut reads = SVec::with_capacity_in(deps.len() + usize::from(script.is_some()) + usize::from(macro_module.is_some()), alloc);
    reads.extend(deps.iter().map(|dep| dep_input_cell(dep, snap)));
    reads.extend(script.map(|(input, absent)| input_cell(input, absent)));
    reads.extend(macro_module.map(|(input, absent)| input_cell(input, absent)));
    reads
}

fn failure_reads_verified<'a>(
    deps: &[Dependency<'_>],
    verified: &[Option<Verified<'_>>],
    snap: Option<&crate::store::StoreSnapshot>,
    script: Option<(Input, bool)>,
    macro_module: Option<(Input, bool)>,
    alloc: SharedAlloc<'a>,
) -> SVec<'a, (CellId, ContentId)> {
    let mut reads = SVec::with_capacity_in(deps.len() + usize::from(script.is_some()) + usize::from(macro_module.is_some()), alloc);
    for (dep, checked) in deps.iter().zip(verified.iter()) {
        if checked.is_some() {
            reads.push(dep_input_cell(dep, snap));
        } else {
            reads.push(input_cell(dep.input, dep.absent));
        }
    }
    reads.extend(script.map(|(input, absent)| input_cell(input, absent)));
    reads.extend(macro_module.map(|(input, absent)| input_cell(input, absent)));
    reads
}

struct Job<'j, 'd> {
    at: usize,
    crates: &'j [blaze_world::Crate<'j>],
    all: Sysroot,
    deps: &'d [Dependency<'j>],
    /// Short-lived snapshot keeping any `ExportRef::InSnapshot` arena alive for this job alone.
    uncommitted_snap: Option<crate::store::SharedSnapshot>,
    /// Previous `CrateScope` CAS key on re-entry (`None` on cold builds), used to diff old vs new
    /// `NamesRecord` for non-structural `Buffer::cell_masks`.
    prev_scope_key: Option<Key>,
    prev_snap: Option<crate::store::SharedSnapshot>,
    script: Option<(Input, &'j [u8])>,
    /// For a proc-macro crate, its settled `Kind::MacroModule` task (with `absent = true` if the
    /// module build failed) so any change to its compiled module (or a failed module later
    /// succeeding) wakes this `CrateScope` and refreshes both `proc_macro_key` and module-derived
    /// `proc_exports` (Rule 21).
    macro_module: Option<(Input, bool)>,
    home_root: Option<crate::store::HomeRoot<'j>>,
    env: Option<EnvLent<'j, 'j>>,
    packs: crate::job_texts::SyncPacks<'j>,
    corrected: &'j [(u32, &'j str, &'j str)],
    procs: Option<&'j crate::proc_runner::ProcRunner<'static>>,
    kept: SharedAlloc<'static>,
    shared_prepares: Option<crate::names::SharedPrepares>,
    workers: core::num::NonZeroU32,
    /// `--names-oracle` ([`NamesOracle`]) and the clock its check is timed by (rule 75).
    oracle: NamesOracle,
    clock: &'j bstd::clock::Clock,
    board: &'j crate::engine_status::Board<'j>,
    /// What it serves the files its crate finds by ([`Serve`]).
    serve: Serve<'j>,
    /// Policy governing `unsafe`, FFI/ABI escapes, and `asm!` in non-blessed crates (Stage 1).
    unsafe_policy: crate::names::UnsafePolicy,
}

struct WorkerAnswer<'a> {
    done: Done<'a>,
    result: Result<Finished<work::Record<SharedAlloc<'static>>>, (TaskFailure, Option<blaze_own::String<SharedAlloc<'a>>>)>,
    scope_bytes: crate::names::metered::ScopeBytes,
}

struct Finished<R> {
    global: Option<GlobalScope>,
    record: R,
    resolved: Resolved,
    ok: bool,
    unresolved: u32,
    key: Key,
    exports_id: ContentId,
    split: Option<CrateShardSplit<Global>>,
    head: SVec<'static, u8>,
    /// The crate's oracle comparison, under `--names-oracle` when its check reported.
    oracle: Option<OracleCrate>,
    /// What its names said of the files found (D161).
    found: FoundBy,
    /// D189 CAS sidecar blobs (`HeldBodiesRecord` `BZHB` v2, `TreeRecord` `BZMT` v5, and
    /// `MacroEffect`-enriched `ItemsRecord`) merged into `made.extras.records` so `engine_store`
    /// persists and `index_beside`-pins them atomically alongside `CrateScope`.
    d189_extras: std::vec::Vec<(ContentId, std::vec::Vec<u8>)>,
    /// Member `CrateScope` `BSD1` semantic dependency-prefix record, written via `store.put` in
    /// [`NamesStage::put_semantic_deps`] (kept out of `d189_extras` so `CrateScope`'s
    /// `index_beside` remains a pure function of the record's bytes).
    semantic_deps: Option<(Key, std::vec::Vec<u8>)>,
    /// Non-structural 128-bit Bloom masks for moved `ModNames`/`ModExports` cells (fed into
    /// `Buffer::cell_masks` in `NamesStage::file`).
    cell_masks: SVec<'static, (CellId, u128)>,
}

struct Completion<'a, 'f> {
    done: Done<'a>,
    result: Result<Finished<work::Made<'f>>, Failure<'f>>,
    scope_bytes: crate::names::metered::ScopeBytes,
}

impl<'a> WorkerAnswer<'a> {
    fn into_completion<'f>(self, frame: &'f Frame) -> Result<Completion<'a, 'f>, CliError> {
        let result = match self.result {
            Ok(Finished { record: header, mut resolved, ok, unresolved, key, exports_id, split, head, oracle, found, d189_extras, semantic_deps, cell_masks, global }) => {
                // Only the small record columns cross into the coordinator's frame. The
                // payload and expansion buffers keep their worker allocation through the put.
                let mut made = header.clone_in(frame).map_err(|_| EngineCheckError::Grow { what: work::HELD_REFUSED, had: header.reads.len() })?;
                crate::names::hand_payload(&mut resolved, &mut made)?;
                if !d189_extras.is_empty() {
                    made.sidecars.reserve(d189_extras.len());
                    for entry in d189_extras {
                        made.sidecars.push(entry);
                    }
                    made.sidecars.sort_unstable_by_key(|(id, _)| *id);
                    made.sidecars.dedup_by_key(|(id, _)| *id);
                }
                Ok(Finished { record: made, resolved, ok, unresolved, key, exports_id, split, head, oracle, found, d189_extras: std::vec::Vec::new(), semantic_deps, cell_masks, global })
            }
            Err((failure, words)) => Err(Failure { failure, words: words.map(|s| work::held_str(s.as_str(), frame)) }),
        };
        Ok(Completion { done: self.done, result, scope_bytes: self.scope_bytes })
    }
}

/// A names worker's error returns from its thread, and it holds the whole [`EngineCheckError`]:
/// both must be `Send`. Said here, at the types, so a variant that holds frame memory (a
/// `CliError`, a box in an `Alloc`) is refused where it is written, not at the distant spawn.
const _: () = {
    const fn crosses_a_thread<T: Send>() {}
    crosses_a_thread::<WorkerError>();
    crosses_a_thread::<crate::engine_check::EngineCheckError>();
    crosses_a_thread::<crate::names::NamesError>();
};

enum WorkerError {
    Engine(EngineCheckError),
    RecordEncode(blaze_drive::record::EncodeError),
    Pool(bstd::task::TaskError),
    Finding(&'static str),
    /// A file the crate's names found could not be read to be outlined ([`Job::run`]): the
    /// request stops on it, as the walk's plan does on a file it reaches (engine_check.rs `plan`).
    Unread(crate::work::Unread),
    Stale(std::string::String),
    /// An outlined record's payload could not be read while choosing a data or definition
    /// cell (engine_tasks.rs `outline_items`: it was already released, or is no outline).
    /// The plain error, not a `CliError` (which holds frame-allocated parts and is not `Send`):
    /// it crosses from the worker and becomes a `CliError` on the command thread
    /// (`From<WorkerError> for CliError`).
    Payload(crate::engine_tasks::DataDigestError),
}

impl From<EngineCheckError> for WorkerError {
    fn from(error: EngineCheckError) -> Self { Self::Engine(error) }
}

impl From<WorkerError> for CliError {
    fn from(error: WorkerError) -> Self {
        match error {
            WorkerError::Engine(error) => error.into(),
            WorkerError::RecordEncode(error) => CliError::RecordEncode(error),
            WorkerError::Pool(error) => CliError::Pool(error),
            WorkerError::Finding(what) => CliError::Text { what },
            WorkerError::Unread(error) => error.into(),
            WorkerError::Stale(paths) => CliError::Changed { paths },
            WorkerError::Payload(error) => error.into(),
        }
    }
}

impl Job<'_, '_> {
    fn run<'a>(&self, cx: &Cx, root: &Dir<ReadWrite>, task: &EngineTask, outlined: &[Outlined<'_>], alloc: SharedAlloc<'a>, probe: Probe) -> Result<WorkerAnswer<'a>, WorkerError> {
        let scratch = blaze_own::Erased::new(cx.frame());
        let bump = scratch.bump();
        let local = bump.alloc();
        let name = task.planned.name;
        let krate = *self.crates.get(self.at).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::WorldCrates, key: name })?;
        let script_input = self.script.map(|(input, _)| input);
        let snap_ref = self.uncommitted_snap.as_deref();
        // Pre-build branded per-module verification bitmaps for any uncommitted snapshot
        // dependencies so their immutable borrow outlives `resolve_with_prepares` (0 alloc when
        // all deps are committed, e.g. on every edit).
        let uncommitted_count = if snap_ref.is_some() {
            self.deps.iter().filter(|d| matches!(d.exports, Some(ExportRef::LazyInSnapshot(_)))).count()
        } else {
            0
        };
        let mut uncommitted_bitmaps = blaze_scope::GuardedVec::new_in(alloc.local());
        uncommitted_bitmaps.reserve(uncommitted_count);
        if let Some(snap) = snap_ref {
            for (idx, dep) in self.deps.iter().enumerate() {
                let Some(ExportRef::LazyInSnapshot(lazy)) = dep.exports else { continue };
                let record = match snap.get(dep.input.at) {
                    Ok(Some(record)) => record,
                    Ok(None) => continue,
                    Err(refused) => {
                        bstd::error::ignored(refused, Ignore::SaidAtVerify);
                        continue;
                    }
                };
                if let Some(slice) = lazy.offset.checked_add(lazy.len).and_then(|end| record.get(lazy.offset..end)) {
                    uncommitted_bitmaps.push((idx, ModuleBitmap::for_bytes(slice)));
                }
            }
        }
        // Verify dependency exports lazily on worker threads (once per crate via `OnceLock`,
        // rule 74), in sorted `dep.index` order so any unreadable dependency stops deterministically.
        let mut verified_deps = blaze_scope::GuardedVec::new_in(local);
        verified_deps.reserve(self.deps.len());
        let mut first_bad: Option<blaze_own::String<SharedAlloc<'a>>> = None;
        for (idx, dep) in self.deps.iter().enumerate() {
            match dep.exports {
                Some(ExportRef::Lazy(lazy)) => match lazy.verify() {
                    Ok(proof) => verified_deps.push(Some(proof)),
                    Err(error) => {
                        verified_deps.push(None);
                        if first_bad.is_none() {
                            let dep_krate = self.crates.get(dep.index).map_or("", |c| c.input.name);
                            first_bad = Some(blaze_own::text::format(
                                alloc,
                                core::format_args!(
                                    "crate `{}`: the record of its dependency `{dep_krate}`: its exports record did not check: {error:?}",
                                    krate.input.name
                                ),
                            ));
                        }
                    }
                },
                Some(ExportRef::LazyInSnapshot(lazy)) => {
                    let dep_krate = self.crates.get(dep.index).map_or("", |c| c.input.name);
                    let bitmap = uncommitted_bitmaps.binary_search_by_key(&idx, |(i, _)| *i).ok()
                        .map(|at| &uncommitted_bitmaps[at].1);
                    let res: Result<Verified<'_>, blaze_own::String<SharedAlloc<'a>>> = (|| {
                        let Some(snap) = snap_ref else {
                            return Err(blaze_own::text::format(alloc, core::format_args!("crate {}: missing snapshot for uncommitted dependency {dep_krate}", krate.input.name)));
                        };
                        let record = match snap.get(dep.input.at) {
                            Ok(Some(bytes)) => bytes,
                            Ok(None) => return Err(blaze_own::text::format(alloc, core::format_args!("crate {}: uncommitted dependency {dep_krate} absent from snapshot", krate.input.name))),
                            Err(why) => {
                                let words = blaze_own::text::format(alloc, core::format_args!("crate {}: uncommitted dependency {dep_krate} snapshot error: {why}", krate.input.name));
                                bstd::error::ignored(why, Ignore::SaidInRefusal);
                                return Err(words);
                            }
                        };
                        let Some(slice) = lazy.offset.checked_add(lazy.len).and_then(|end| record.get(lazy.offset..end)) else {
                            return Err(blaze_own::text::format(alloc, core::format_args!("crate {}: uncommitted dependency {dep_krate} exports slice out of bounds", krate.input.name)));
                        };
                        match lazy.verify(slice) {
                            Ok((head, _digest)) => {
                                // `StoreSnapshot::get` may return bytes at a different address
                                // across snapshots (e.g. after a background flush/remap). When the
                                // cached `CheckedHead`'s address no longer matches this snapshot's
                                // slice, re-verify this exact slice header in O(1) instead of
                                // failing every dependent crate.
                                let rebound = match bitmap {
                                    Some(bitmap) => head.rebind_with_bitmap(slice, bitmap),
                                    None => head.rebind(slice),
                                };
                                match rebound {
                                    Some(proof) => Ok(proof),
                                    None => match CheckedHead::check_header(slice) {
                                        Ok(fresh) => {
                                            let bound = match bitmap {
                                                Some(bitmap) => fresh.rebind_with_bitmap(slice, bitmap),
                                                None => fresh.rebind(slice),
                                            };
                                            bound.ok_or_else(|| {
                                                blaze_own::text::format(alloc, core::format_args!("crate {}: uncommitted dependency {dep_krate} exports identity mismatch", krate.input.name))
                                            })
                                        }
                                        Err(error) => Err(blaze_own::text::format(
                                            alloc,
                                            core::format_args!(
                                                "crate `{}`: the record of its dependency `{dep_krate}`: its exports record did not check: {error:?}",
                                                krate.input.name
                                            ),
                                        )),
                                    },
                                }
                            }
                            Err(error) => Err(blaze_own::text::format(
                                alloc,
                                core::format_args!(
                                    "crate `{}`: the record of its dependency `{dep_krate}`: its exports record did not check: {error:?}",
                                    krate.input.name
                                ),
                            )),
                        }
                    })();
                    match res {
                        Ok(proof) => verified_deps.push(Some(proof)),
                        Err(words) => {
                            verified_deps.push(None);
                            if first_bad.is_none() {
                                first_bad = Some(words);
                            }
                        }
                    }
                }
                None => verified_deps.push(None),
            }
        }
        if let Some(words) = first_bad {
            let reads = failure_reads_verified(self.deps, &verified_deps, snap_ref, script_input.map(|s| (s, false)), self.macro_module, alloc);
            return Ok(WorkerAnswer {
                done: crate::engine_tasks::failed_with(task, reads, alloc),
                result: Err((TaskFailure { name, why: Why::Refused { what: "a dependency's record", rule: crate::names::RULE } }, Some(words))),
                scope_bytes: crate::names::metered::ScopeBytes::default(),
            });
        }
        let refuse = |what, words| WorkerAnswer {
            done: crate::engine_tasks::failed_with(task, failure_reads(self.deps, snap_ref, script_input.map(|s| (s, false)), self.macro_module, alloc), alloc),
            result: Err((TaskFailure { name, why: Why::Refused { what, rule: crate::names::RULE } }, Some(words))),
            scope_bytes: crate::names::metered::ScopeBytes::default(),
        };
        let area;
        let outputs = if let Some((script, bytes)) = self.script {
            let record = crate::scripts::payload_parts(bytes).ok_or(blaze_build_script::outputs::RecordError::Layout);
            match record.and_then(|(_, record)| blaze_build_script::outputs::OutputsRef::open(record)) {
                Ok(outputs) => {
                    area = crate::scripts::file_area(self.home_root, &outputs);
                    Some(outputs.with_area(&area))
                }
                Err(error) => return Ok(refuse("a build script's record", blaze_own::text::format(alloc, core::format_args!("crate `{}`: its build script's record ({:?}) is not an outputs record: {error:?}", krate.input.name, script.name)))),
            }
        } else { None };
        let input = outputs.map_or(krate.input, |outputs| blaze_world::joined(&krate.input, outputs, bump));
        let mut order = blaze_scope::GuardedVec::new_in(local);
        order.reserve(self.deps.len());
        let mut order_proofs = blaze_scope::GuardedVec::new_in(local);
        order_proofs.reserve(self.deps.len());
        let mut positions = blaze_scope::GuardedVec::from_iter_in(core::iter::repeat(None).take(self.deps.len()), local);
        let mut place = |g: usize| -> Result<usize, EngineCheckError> {
            let dependency = self.crates.get(g).ok_or(EngineCheckError::MissingEntry { task: name, table: Table::WorldCrates, key: name })?;
            let index = self.deps.binary_search_by_key(&g, |d| d.index)
                .map_err(|_| EngineCheckError::Unseen { task: name, read: blaze_drive::key::crate_scope_name(&dependency.input.key) })?;
            let invalid = || EngineCheckError::MissingEntry { task: name, table: Table::WorldCrates, key: name };
            let dep = *self.deps.get(index).ok_or_else(invalid)?;
            Ok(*positions.get_mut(index).ok_or_else(invalid)?.get_or_insert_with(|| {
                let next = order.len();
                order.push(dep);
                order_proofs.push(verified_deps.get(index).copied().flatten());
                next
            }))
        };
        let mut own_deps = blaze_scope::GuardedVec::new_in(local);
        own_deps.reserve(input.deps.len());
        for &(alias, g) in input.deps {
            own_deps.push((alias, place(g)?));
        }
        let all = self.all.all();
        let given = crate::names::sysroot_given(matches!(krate.origin, blaze_world::Origin::Toolchain(_)), self.at, all.map(|id| id.map(CrateId::index)), input.deps);
        let mut ids = [None; 5];
        for ((slot, id), give) in ids.iter_mut().zip(all).zip(given) {
            if let Some(id) = id {
                let position = if give { place(id.index())? } else if id.index() == self.at { self.deps.len() } else { continue };
                *slot = Some(CrateId(u32::try_from(position).map_err(|_| WorkerError::Finding("sysroot crate index exceeds u32"))?));
            }
        }
        for dep in self.deps { place(dep.index)?; }
        let sysroot = Sysroot { core: ids[0], alloc: ids[1], std: ids[2], proc_macro: ids[3], bstd: ids[4] };
        let mut exports = blaze_scope::GuardedVec::new_in(local);
        exports.reserve(order.len());
        for (dep, maybe_proof) in order.iter().zip(order_proofs.iter().copied()) {
            let proof = match maybe_proof {
                Some(proof) => proof,
                None => {
                    // A failed dependency's error record: a header and one empty root, made and
                    // checked here, for this crate alone.
                    let source = self.crates.get(dep.index).ok_or(EngineCheckError::MissingEntry {
                        task: name, table: Table::WorldCrates, key: dep.input.name,
                    })?.input;
                    let record = match blaze_scope::crate_scope::error_record(source.key, source.name, source.edition, local) {
                        Ok(record) => blaze_scope::resolve::aligned(&record, bump),
                        Err(error) => return Ok(refuse("a failed dependency's error record", blaze_own::text::format(alloc, core::format_args!("crate `{}`: the error record of its failed dependency `{}`: {error:?}", input.name, source.name)))),
                    };
                    match Verified::check(record) {
                        Ok(proof) => proof,
                        Err(error) => return Ok(refuse("a failed dependency's error record", blaze_own::text::format(alloc, core::format_args!("crate `{}`: the error record of its failed dependency `{}` did not check: {error:?}", input.name, source.name)))),
                    }
                }
            };
            exports.push(proof);
        }
        let heads = blaze_scope::GuardedVec::from_iter_in(exports.iter().map(|proof| proof.bytes()), local);
        let need = |keys: &[blaze_id::CrateItemKey]| {
            for key in keys {
                if !self.crates.iter().any(|krate| krate.input.key == *key) {
                    return Ok(refuse("a needed crate the world does not hold", blaze_own::String::from_str_in("the resolution needs a crate's record this command's world does not hold", alloc)));
                }
            }
            Err(EngineCheckError::Unseen { task: name, read: keys.first().map_or(name, blaze_drive::key::crate_scope_name) }.into())
        };
        match blaze_scope::crate_scope::unmet_reaches(&heads, local) {
            Ok(keys) if keys.is_empty() => {}
            Ok(keys) => return need(&keys),
            Err(error) => return Ok(refuse("a dependency's record", blaze_own::text::format(alloc, core::format_args!("crate `{}`: a dependency's record: {error:?}", input.name)))),
        }
        let joined;
        let env = match (self.env, outputs) {
            (Some(lent), Some(outputs)) => {
                let env = match lent.copy_in(bump) {
                    Ok(env) => env,
                    Err(error) => return Ok(refuse("a crate's environment", blaze_own::text::format(alloc, core::format_args!("crate `{}`: its environment's build-script record did not open again: {error:?}", input.name)))),
                };
                joined = env.joined(outputs, bump);
                Some(EnvLent::new(&joined))
            }
            (env, _) => env,
        };
        let implicit_entry_root = input.implicit.entry.then(|| input.root.strip_prefix("/0/")).flatten();
        // Bodies emits the D189 sidecars. Only crates with held bodies then need a Modules
        // solve for the block-local items in the primary names and items records.
        let block_scopes = if krate.member
            && self.procs.is_none()
            && implicit_entry_root.is_none()
            && !matches!(input.name, "core" | "std" | "alloc")
        {
            blaze_scope::surface::BlockScopes::Bodies
        } else {
            blaze_scope::surface::BlockScopes::Modules
        };
        let job = ScopeJob { workers: self.workers, kept: self.kept, at: self.at, member: krate.member, input: CrateInput { deps: &own_deps, ..input }, deps: &exports, sysroot, packs: self.packs.into(), outlined: Some(outlined), corrected: self.corrected, env, procs: self.procs, oracle: self.oracle, clock: self.clock, board: Some(self.board), block_scopes };
        let (resolution, scope_bytes) = match probe.resolved {
            Some(resolved) => (
                Resolution::Made { resolved: blaze_own::Box::into_inner(resolved), ok: true, unresolved: 0, oracle: None, d189: None },
                crate::names::metered::ScopeBytes::default(),
            ),
            None => crate::names::resolve_with_prepares(cx, root, &job, self.shared_prepares.as_ref(), cx.frame()),
        };
        let (resolved, ok, unresolved, oracle, d189) = match resolution {
            Resolution::Made { resolved, ok, unresolved, oracle, d189 } => (resolved, ok, unresolved, oracle, d189),
            Resolution::Need(keys) => return need(&keys),
            Resolution::Stale(path) => return Err(WorkerError::Stale(path)),
            // A panic stays a panic (it stands on no reads), with the words saying which
            // allocator refused (names/scope.rs `resolve_metered`).
            Resolution::Panicked { used, words } => {
                return Ok(WorkerAnswer {
                    done: crate::engine_tasks::failed_with(task, failure_reads(self.deps, snap_ref, script_input.map(|s| (s, false)), self.macro_module, alloc), alloc),
                    result: Err((TaskFailure { name, why: Why::Panicked { used, limit: crate::names::SCOPE_FRAME.widen_to::<u64>() } }, Some(blaze_own::String::from_str_in(&words, alloc)))),
                    scope_bytes,
                });
            }
        };
        // Stage 1 unsafe policy enforcement: forbid `extern` blocks, `#[no_mangle]`,
        // `#[export_name]`, `#[link_section]`, and `static mut` in non-blessed crates when
        // `UnsafePolicy::ForbidNonBlessed` is active (verified by `Origin::Toolchain(_)` origin,
        // never trusting a crates.io/remote crate merely named `core`).
        if self.unsafe_policy.forbids_non_blessed()
            && !crate::names::is_blessed_platform_crate(input.name, matches!(krate.origin, blaze_world::Origin::Toolchain(_))) {
            if let Some(violation) = crate::names::check_stage1_unsafe_policy(
                cx,
                root,
                self.packs.into(),
                input.name,
                resolved.payload(),
                resolved.checkout_reads().0,
                local,
            ) {
                return Ok(refuse(
                    "unsafe construct disallowed without `--allow-unsafe`",
                    blaze_own::String::from_str_in(&violation.detail, alloc),
                ));
            }
        }
        // THE NEED (D161): the files the resolution read that no outline holds, with the resolved
        // crate still in hand, served here: each outlined on this worker as the walk outlines a
        // file it reaches (engine_check.rs `outline_found`, one code), `finish` run over them, and
        // the outlines filed after the names by `Engine::plan_file` (engine_check.rs
        // `serve_found`). The control's plant serves none: the first is the stop that names it.
        let needed = unoutlined(name, input.name, &resolved, outlined, self.serve.plants.found_cap(), self.kept)?;
        if let Some(first) = needed.first() {
            if !self.serve.plants.serves() {
                return Err(unseen_file(name, first.read, input.name, first.path, self.kept).into());
            }
        }
        let mut found = FoundBy { unit: name, read: SVec::new_in(self.kept), outlined: SVec::new_in(self.kept), probes: SVec::new_in(self.kept) };
        if !needed.is_empty() {
            // A found file is its crate's: its edition and root are the crate root's outline's.
            // Its root's path in the checkout (the crate list's is under `/0/`, engine_body_plan.rs `root_file`).
            let root_path = input.root.strip_prefix("/0/").unwrap_or(input.root);
            let root_file = Name::file(root_path.as_bytes());
            let Some(crate_root) = outline_at(outlined, root_file, root_path) else {
                return Err(EngineCheckError::Unseen { task: name, read: root_file }.into());
            };
            let (unit_root, edition) = (crate_root.name, crate_root.edition);
            for need in needed.iter() {
                // A module's file is read at its slot `x.rs`, `x/mod.rs`, `x.bl`, or `x/mod.bl`,
                // the slot named `x.rs` either way (sweep.rs `real_path`); a data file at its own path.
                let module = need.read.kind == Kind::Surface;
                let slot = match (module, crate::sweep::module_slot_stem(need.path)) {
                    (true, Some(dir)) => blaze_own::text::format(local, core::format_args!("{dir}.rs")),
                    (false, _) | (true, None) => blaze_own::String::from_str_in(need.path, local),
                };
                let want = crate::engine_check::FoundWant { slot: slot.as_str(), module, edition: if module { edition } else { blaze_drive::record::DATA_FILE }, root: unit_root, external: !krate.member };
                let (one, probed) = crate::engine_check::outline_found(cx, root, &self.serve.stamps, &want, self.serve.plants, self.kept).map_err(WorkerError::Unread)?;
                found.read.push(one.name);
                found.probes.push((SVec::from_slice_in(slot.as_bytes(), self.kept), probed, module));
                found.outlined.push(one);
            }
        }
        // Its borrow of `resolved` ends before the crate moves into `finish`.
        drop(needed);
        // The walk's found files this crate read: by name, or by the path it read one at.
        // Only match a found file whose role agrees with the read (a Rust module read against a
        // non-data found file; a data include read against a data found file), so a crate that
        // `include_str!`s another crate's macro-written module does not claim ownership of it.
        if !self.serve.found.is_empty() {
            let (files, _, data) = resolved.checkout_reads();
            for (path, is_data_read) in files.iter().map(|path| (path.as_str(), false)).chain(data.iter().map(|(path, _)| (path.as_str(), true))) {
                let Some(one) = outline_at(outlined, Name::file(path.as_bytes()), path) else { continue };
                if let Ok(at) = self.serve.found.binary_search_by_key(&one.name, |(file, _)| *file) {
                    if self.serve.found.get(at).map_or(false, |(_, place)| crate::data_include::is_data(place.edition) == is_data_read) {
                        found.read.push(one.name);
                    }
                }
            }
        }
        found.read.sort_unstable();
        found.read.dedup();
        // By name, the probes in the same order (rule 25: the order the crate read them in is not
        // in what it answers).
        found.outlined.sort_unstable_by_key(|one| one.name);
        found.probes.sort_unstable_by_key(|(slot, ..)| Name::file(slot));
        let d189_sidecar = if ok { d189 } else { None };
        let prev_names_info = self.prev_scope_key.zip(self.prev_snap.as_deref());
        let mut answer = finish(NamesPool::new(cx, self.workers), task, input.name, input.shown_from, implicit_entry_root, resolved, ok, unresolved, oracle, d189_sidecar, &order, &exports, snap_ref, prev_names_info, script_input, self.macro_module, outlined, found, alloc, local, bump, self.kept)?;
        answer.scope_bytes = scope_bytes;
        if let Ok(made) = &mut answer.result {
            made.global = probe.global;
        }
        Ok(answer)
    }
}

/// The request's outline of the checkout file at `path`: by its name, else by the path it was
/// read at (a module's `x/mod.rs`, named by its slot `x.rs`).
fn outline_at<'o, 'h>(outlined: &'o [Outlined<'h>], name: Name, path: &str) -> Option<&'o Outlined<'h>> {
    match outlined.binary_search_by(|one| one.name.cmp(&name)) {
        Ok(at) => Some(&outlined[at]),
        Err(_) => outlined.iter().find(|one| one.path.as_slice() == path.as_bytes()),
    }
}

/// A file a crate's names read that no outline of the request holds: the cell it reads (a
/// module file's `Surface`, a data file's outline) and the path it read it at.
#[derive(Clone, Copy)]
struct NeedFile<'p> {
    read: Name,
    path: &'p str,
}

/// Every file `resolved` read that `outlined` holds no outline of, in read order, each once: a
/// module file a macro wrote (`cfg_if!`'s `mod unix;`, `mod $n;`), a data file of a computed
/// path. At most `cap` ([`crate::engine_check::FOUND_CAP`], rule 18): past it
/// [`EngineCheckError::FoundTooMany`] names the crate, the count and the first and last file.
fn unoutlined<'p>(task: Name, krate: &str, resolved: &'p Resolved, outlined: &[Outlined<'_>], cap: usize, heap: SharedAlloc<'static>) -> Result<blaze_run::guarded::GuardedVec<'static, NeedFile<'p>>, EngineCheckError> {
    let (files, _, data) = resolved.checkout_reads();
    let mut needed: blaze_run::guarded::GuardedVec<'static, NeedFile<'p>> = blaze_run::guarded::GuardedVec::new_in(heap.local());
    let mut count = 0u32;
    let mut last = None;
    let modules = files.iter().map(|path| (Name::new(Kind::Surface, Name::file(path.as_bytes()).subject), path.as_str()));
    let datas = data.iter().map(|(path, _)| (Name::file(path.as_bytes()), path.as_str()));
    // Probe by name first. Only unresolved paths need the physical-path pass (mod.rs
    // aliases); index those requests, avoiding a workspace-sized index for each crate.
    let mut missing = blaze_own::BTreeMap::new_in(heap);
    let mut candidates = blaze_scope::GuardedVec::new_in(heap.local());
    for (read, path) in modules.chain(datas) {
        // Held, even as a failed outline (that failure is its own row's, `finish` stops on it):
        // only a file no entry holds is a need. A module read (`Kind::Surface`) is NOT satisfied
        // by a `DATA_FILE` outline (no Rust surface): it must be outlined as Rust.
        let file = Name::file(path.as_bytes());
        let need_surface = read.kind == Kind::Surface;
        let ok_outline = |one: &Outlined<'_>| !need_surface || !crate::data_include::is_data(one.edition);
        if outlined.binary_search_by(|one| one.name.cmp(&file)).ok().and_then(|at| outlined.get(at)).map_or(false, ok_outline)
            || missing.contains_key(path.as_bytes())
        {
            continue;
        }
        // Modules precede data reads and impose the stricter requirement.
        missing.insert(path.as_bytes(), need_surface);
        candidates.push(NeedFile { read, path });
    }
    if missing.is_empty() {
        return Ok(needed);
    }
    for one in outlined {
        let key = one.path.as_slice();
        if missing.get(key).map_or(false, |&surface| !surface || !crate::data_include::is_data(one.edition)) {
            missing.remove(key);
            if missing.is_empty() {
                return Ok(needed);
            }
        }
    }
    for NeedFile { read, path } in candidates {
        if !missing.contains_key(path.as_bytes()) {
            continue;
        }
        count = count.saturating_add(1);
        last = Some(path);
        if needed.len() < cap {
            needed.push(NeedFile { read, path });
        }
    }
    if bstd::int::idx(count) > cap {
        return Err(EngineCheckError::FoundTooMany {
            task,
            krate: blaze_own::String::from_str_in(krate, heap.clone()),
            count,
            cap: u32::try_from(cap).unwrap_or(u32::MAX),
            first: blaze_own::String::from_str_in(needed.first().map_or(last.unwrap_or(""), |one| one.path), heap.clone()),
            last: blaze_own::String::from_str_in(last.unwrap_or(""), heap),
        });
    }
    Ok(needed)
}

/// The stop for a file read the plan did not hand: named by the crate and the path (rule 19),
/// the strings made only on that stop.
fn unseen_file(task: Name, read: Name, krate: &str, path: &str, heap: SharedAlloc<'static>) -> EngineCheckError {
    EngineCheckError::UnseenFile { task, read, krate: blaze_own::String::from_str_in(krate, heap.clone()), path: blaze_own::String::from_str_in(path, heap) }
}

#[expect(clippy::too_many_arguments, reason = "one resolved crate and the inputs it was handed")]
fn finish<'a>(pool: NamesPool<'_>, task: &EngineTask, krate: &str, shown_from: &str, implicit_entry_root: Option<&str>, resolved: Resolved, ok: bool, unresolved: u32, oracle: Option<OracleCrate>, d189: Option<D189Sidecar>, deps: &[Dependency<'_>], dep_exports: &[Verified<'_>], snap: Option<&crate::store::StoreSnapshot>, prev_names_info: Option<(Key, &crate::store::StoreSnapshot)>, script: Option<Input>, macro_module: Option<(Input, bool)>, outlined: &[Outlined<'_>], found: FoundBy, alloc: SharedAlloc<'a>, scratch: blaze_own::Alloc<'_>, bump: blaze_own::Bump<'_>, heap: SharedAlloc<'static>) -> Result<WorkerAnswer<'a>, WorkerError> {
    let name = task.planned.name;
    // A file this crate found and its worker outlined (which may upgrade a walk `DATA_FILE` to a
    // Rust outline), else one the request's outlines hold.
    let outline_of = |file: Name, path: &str| outline_of(&found.outlined, file, path).or_else(|| outline_of(outlined, file, path));
    let surface_outline_of = |file: Name, path: &str| surface_outline_of(&found.outlined, file, path).or_else(|| surface_outline_of(outlined, file, path));
    let mut record = work::Record::new_in(name, heap);
    record.out = resolved.out;
    resolved.file_findings(&mut record).map_err(|crate::names::FindingText(what)| WorkerError::Finding(what))?;
    let (files, absent, data) = resolved.checkout_reads();
    let count = files.len() + absent.len() + data.len() + deps.len() + usize::from(script.is_some()) + usize::from(macro_module.is_some());
    record.reads.reserve(count);
    let mut reads = SVec::with_capacity_in(count, alloc);
    // A file read the plan did not hand ([`unoutlined`] found none before this call; kept so a
    // read that slips past it still stops by name, rule 3).
    let unseen = |read: Name, path: &str| unseen_file(name, read, krate, path, heap.clone());
    for path in files {
        let file = Name::file(path.as_bytes());
        let surface = Name::new(Kind::Surface, file.subject);
        if let Some((record_of, digest)) = surface_outline_of(file, path)
            .and_then(|record| crate::engine_tasks::surface_of(record).map(|digest| (record, digest)))
        {
            // Canonicalize `record.reads` to the outline's owning slot (`record_of.name`), matching
            // `reads` and `front_load.rs`: a `#[cfg_attr(..., path = ".../mod.rs")]` found file is
            // outlined under its module slot (`.../dir.rs`), so storing the physical path here made
            // the scheduler miss the file's `Signature` heads.
            record.reads.push((Name::new(Kind::Surface, record_of.name.subject), digest));
            reads.push((CellId { of: record_of.name, cell: crate::engine_tasks::SURFACE }, digest));
        } else if let Some(record_of) = outline_of(file, path).filter(|record| record.out == crate::work::failed_out())
        {
            // A failed outline (e.g. non-UTF-8 `FILE_NOT_TEXT`) defines `WHOLE = failed_out()`
            // and no `SURFACE` cell; bind to `WHOLE` so fixing the file wakes this crate.
            record.reads.push((record_of.name, record_of.out));
            reads.push((CellId { of: record_of.name, cell: WHOLE }, record_of.out));
        } else {
            return Err(unseen(surface, path).into());
        }
    }
    // D104 (rule 21): a blaze-edition binary's root top-level `fn main` is the whole-item input
    // of the implicit `#[::std::main]` call (`blaze-scope` task/lower.rs), whose expansion is
    // stored in this `CrateScope` record. `Outline::surface()` omits plain fn bodies because
    // `blaze-zir` does not know `Implicit::entry`, so record `definition_cell` for every
    // top-level `fn main` in the crate root file in this mode. Plain Rust binaries use the
    // surface's declaration and body structure, which already track the entry root.
    if let Some(root_path) = implicit_entry_root {
        let root_file = Name::file(root_path.as_bytes());
        if let Some((root_outlined, root_record)) =
            surface_outlined(&found.outlined, root_file, root_path).or_else(|| surface_outlined(outlined, root_file, root_path))
        {
            let view = crate::engine_tasks::outline_items(root_record).map_err(WorkerError::Payload)?;
            let sig_file = crate::signature::SignatureFile::new(&root_outlined.path);
            for (index, entry) in view.children(None) {
                if entry.item.kind() == blaze_surface::ItemKind::Function && blaze_scope::task::unraw(entry.name) == "main" {
                    let entry_name = sig_file.entry_from_chain(crate::signature::stored_chain(view, index));
                    record.reads.push((entry_name, entry.item.hash));
                    reads.push((CellId { of: root_outlined.name, cell: crate::engine_tasks::definition_cell(entry_name) }, entry.item.hash));
                }
            }
        }
    }
    let payload = resolved.payload();
    let parts = crate::names::sections::sections(payload).map_err(|_| EngineCheckError::CellTable { task: name, what: "is in a payload whose sections do not read" })?;
    // Rule 21: `blaze-zir` omits bare `#[test]` / `#[bench]` plain-fn bodies and bare
    // `STD_EXPR_MACROS` body text from `Outline::surface()`. When a non-stdlib crate shadows
    // `test`/`bench` with a user attribute macro, or shadows/imports/defines any name in
    // `STD_EXPR_MACROS` (or enables `#[no_implicit_prelude]` or emitted a failed macro call),
    // record `definition_cell(entry_name)` reads so body edits still wake `CrateScope`.
    // Module-local expr-macro shadowing is scoped to items in the shadowed module(s) and their
    // descendants so unrelated files (e.g. `main.rs`) record zero `definition_cell` reads.
    let non_stdlib = !matches!(krate, "core" | "std" | "alloc");
    let mut shadowed = if non_stdlib {
        shadowed_in_names(pool, parts.names, dep_exports, bump).map_err(WorkerError::Pool)?
    } else {
        ShadowedNames { test: false, expr_all: false, expr_modules: with alloc = bump.alloc() { crate::guarded::Scratch::new() } }
    };
    if record.findings.iter().any(|(rule, ..)| *rule == crate::names::failed_call::FAILED_CALL) {
        shadowed.expr_all = true;
    }
    if shadowed.needs_definition_reads() {
        let items_map = if !shadowed.expr_all && !shadowed.expr_modules.is_empty() {
            ShadowedItemsMap::open(parts.items, shown_from, bump)
        } else {
            None
        };
        if !shadowed.expr_all && !shadowed.expr_modules.is_empty() && items_map.is_none() {
            shadowed.expr_all = true;
        }
        let mut expr_outlines = with alloc = bump.alloc() { crate::guarded::Scratch::new() };
        for path in files {
            let file = Name::file(path.as_bytes());
            if let Some((file_outlined, file_record)) =
                surface_outlined(&found.outlined, file, path).or_else(|| surface_outlined(outlined, file, path))
            {
                let (file_expr, expr_filter): (bool, Option<&[blaze_surface::ItemIndex]>) = if shadowed.expr_all {
                    (true, None)
                } else if let Some(map) = items_map.as_ref() {
                    let matched = with alloc = bump.alloc() {
                        map.shadowed_outlines_for_path(&file_outlined.path, &shadowed, &mut expr_outlines)
                    };
                    match matched {
                        Some(true) => (true, Some(expr_outlines.as_slice())),
                        Some(false) => (false, None),
                        None => (true, None),
                    }
                } else {
                    (false, None)
                };
                if !shadowed.test && !file_expr {
                    continue;
                }
                let view = crate::engine_tasks::outline_items(file_record).map_err(WorkerError::Payload)?;
                record_shadowed_definition_reads(
                    pool,
                    file_outlined.name,
                    &file_outlined.path,
                    view,
                    shadowed.test,
                    file_expr,
                    expr_filter,
                    &mut record.reads,
                    &mut reads,
                ).map_err(WorkerError::Pool)?;
            }
        }
    }
    for path in absent {
        let file = Name::file(path.as_bytes());
        record.reads.push((Name::new(Kind::Surface, file.subject), blaze_drive::key::ABSENT));
        let digest = outlined.binary_search_by_key(&file, |o| o.name).ok().and_then(|i| outlined[i].made.as_ref().ok())
            .and_then(crate::engine_tasks::surface_of).unwrap_or(blaze_drive::key::ABSENT);
        reads.push((CellId { of: file, cell: crate::engine_tasks::SURFACE }, digest));
    }
    for (path, _) in data {
        let file = Name::file(path.as_bytes());
        let record_of = outline_of(file, path).ok_or_else(|| unseen(file, path))?;
        // A dual-included Rust source file defines its raw bytes digest on `DATA` (`WHOLE` is its
        // outline parts digest, which comment/whitespace edits do not move); a pure `DATA_FILE`
        // defines `data_out` / `absent_out` directly on `WHOLE`.
        let (cell, out) = match crate::engine_tasks::data_digest_of(record_of).map_err(WorkerError::Payload)? {
            Some(digest) => (crate::engine_tasks::DATA, digest),
            None => (WHOLE, record_of.out),
        };
        record.reads.push((file, out));
        reads.push((CellId { of: record_of.name, cell }, out));
    }
    for dep in deps {
        record.reads.push((dep.input.name, dep.input.out));
        reads.push(dep_input_cell(dep, snap));
    }
    if let Some(input) = script {
        record.reads.push((input.name, input.out));
        reads.push(input_cell(input, false));
    }
    if let Some((input, absent)) = macro_module {
        record.reads.push((input.name, input.out));
        reads.push(input_cell(input, absent));
    }
    reads.sort_unstable_by_key(|row| row.0);
    reads.dedup_by_key(|row| row.0);
    record.parts.push(Part { name: Name::links_of(name), locate: Locate::Source(blaze_ladder::native_links::table_digest(parts.links)), place: 0 });
    let has_d189 = d189.is_some();
    if let Some(sidecar) = d189.as_ref() {
        record.parts.push(Part { name: held_bodies_part_name(name), locate: Locate::Source(sidecar.held_bodies_key), place: sidecar.held_count });
        record.parts.push(Part { name: tree_record_part_name(name), locate: Locate::Source(sidecar.tree_record_key), place: 0 });
        record.parts.push(Part { name: effect_items_part_name(name), locate: Locate::Source(sidecar.effect_items_key), place: 0 });
    }
    let cell_masks = compute_names_cell_masks(name, prev_names_info, parts.names, bump, heap.clone());
    let semantic_deps = resolved.used_dep_prefixes().map(|prefixes| {
        let bsd1_bytes = crate::unused_deps::encode_semantic_deps(prefixes, std::alloc::Global);
        let bsd1_key = crate::unused_deps::semantic_deps_key(&bsd1_bytes);
        (bsd1_key, bsd1_bytes)
    });
    if let Some((bsd1_key, _)) = semantic_deps.as_ref() {
        record.parts.push(Part {
            name: crate::unused_deps::semantic_deps_part_name(name),
            locate: Locate::Source(bsd1_key.0),
            place: 0,
        });
    }
    let has_listed = has_d189 || semantic_deps.is_some();
    let header = if has_listed {
        let listed = blaze_drive::record::Listed { parts: &record.parts, paths: &[], findings: &[] };
        blaze_drive::record::write_listed_head(name, task.planned.source, record.out, &record.reads, &listed, payload.len(), scratch)
    } else {
        blaze_drive::record::write_plain_head(name, task.planned.source, record.out, &record.reads, payload.len(), scratch)
    };
    let header = header.try_as_slice().map_err(WorkerError::RecordEncode)?;
    let key = if has_listed {
        let mut h = blaze_ids::Hasher::new("blaze-cli engine listed crate scope key 1");
        h.update(&task.key.0.0)
            .update(&u64::try_from(header.len()).unwrap_or(u64::MAX).to_le_bytes())
            .update(header)
            .update(&u64::try_from(payload.len()).unwrap_or(u64::MAX).to_le_bytes())
            .update(payload);
        Key(h.finish())
    } else {
        crate::engine_store::record_key(task.key, record.out, &record.reads, payload)
    };
    let head = SVec::from_slice_in(header, heap);
    let split = if ok && record.out != work::failed_out() && usable_exports(parts.exports) {
        Some(global::split_names_api(parts.exports, key, bump).map_err(WorkerError::Finding)?)
    } else {
        None
    };
    let (defines, exports_id) = cells_of(
        name, &record, parts.exports, parts.cells, parts.names, parts.items, d189.as_ref(),
        split.as_ref().map(|s| s.summary.api_digest), alloc, bump,
    )?;
    let mut d189_extras = std::vec::Vec::new();
    if let Some(sidecar) = d189 {
        d189_extras.reserve(3);
        d189_extras.push((sidecar.held_bodies_key, sidecar.held_bodies_bytes));
        d189_extras.push((sidecar.tree_record_key, sidecar.tree_record_bytes));
        d189_extras.push((sidecar.effect_items_key, sidecar.effect_items_bytes));
    }
    let done = Done { name, key: task.key, out: record.out, defines, reads, findings: u32::try_from(record.findings.len()).unwrap_or(u32::MAX), failed: false };
    Ok(WorkerAnswer { done, result: Ok(Finished { record, resolved, ok, unresolved, key, exports_id, split, head, oracle, found, d189_extras, semantic_deps, cell_masks, global: None }), scope_bytes: crate::names::metered::ScopeBytes::default() })
}

/// Computes non-structural 128-bit Bloom wake masks for `ModNames` and `ModExports` cells when a
/// `CrateScope` re-enters over a previously stored record (`prev_names_info`). Structural diffs
/// (globs, traits, chains, flags, refused calls, textual macros) are omitted so `Engine::merge`
/// wakes all readers of that module unconditionally.
fn compute_names_cell_masks(
    name: Name,
    prev_names_info: Option<(Key, &crate::store::StoreSnapshot)>,
    new_names_bytes: &[u8],
    bump: blaze_own::Bump<'_>,
    heap: SharedAlloc<'static>,
) -> SVec<'static, (CellId, u128)> {
    let mut out = SVec::new_in(heap);
    let Some((prev_key, prev_snap)) = prev_names_info else {
        return out;
    };
    if new_names_bytes.is_empty() {
        return out;
    }
    let prev_rec_bytes = match prev_snap.get(prev_key) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return out,
        Err(why) => {
            bstd::error::ignored(why, Ignore::PrevNamesRead);
            return out;
        }
    };
    let Ok(blaze_drive::record::Stored::Whole(whole)) = blaze_drive::record::open(prev_rec_bytes) else {
        return out;
    };
    let Ok(prev_parts) = crate::names::sections::sections(whole.payload) else {
        return out;
    };
    if prev_parts.names.is_empty() {
        return out;
    }
    diff_names_cell_masks(name, prev_parts.names, new_names_bytes, bump, &mut out);
    out
}

/// Pure sans-IO core of [`compute_names_cell_masks`]: diffs `old_names_bytes` vs `new_names_bytes`
/// via `diff_module_bindings` and `diff_crate_exports` and emits non-structural `(CellId, u128)`
/// Bloom wake masks for `ModNames` and `ModExports`.
fn diff_names_cell_masks(
    name: Name,
    old_names_bytes: &[u8],
    new_names_bytes: &[u8],
    bump: blaze_own::Bump<'_>,
    out: &mut SVec<'static, (CellId, u128)>,
) {
    use blaze_scope::names_cells::{InterfaceCell, diff_crate_exports, diff_module_bindings};
    fn align_slice<'r, 's: 'r, 'b: 'r>(bytes: &'s [u8], bump: blaze_own::Bump<'b>) -> &'r [u8] {
        if bytes.as_ptr().align_offset(16) == 0 {
            bytes
        } else {
            blaze_scope::resolve::aligned(bytes, bump)
        }
    }
    let Ok(old_v) = blaze_scope::names_record::Verified::check_header(align_slice(old_names_bytes, bump)) else {
        return;
    };
    let Ok(new_v) = blaze_scope::names_record::Verified::check_header(align_slice(new_names_bytes, bump)) else {
        return;
    };
    let old_rec = blaze_scope::names_record::NamesRecord::open(old_v);
    let new_rec = blaze_scope::names_record::NamesRecord::open(new_v);
    let alloc = bump.alloc();
    for &(module, structural, bits) in diff_module_bindings(&old_rec, &new_rec, alloc).iter() {
        if !structural && bits != 0 {
            out.push((CellId { of: name, cell: Cell(InterfaceCell::ModNames { module }.key()) }, bits));
        }
    }
    for &(module, structural, bits) in diff_crate_exports(&old_rec, &new_rec, alloc).iter() {
        if !structural && bits != 0 {
            out.push((CellId { of: name, cell: Cell(InterfaceCell::ModExports { module }.key()) }, bits));
        }
    }
}

/// Shadowing summary over a crate's [`blaze_scope::names_record::NamesRecord`] and `dep_exports`.
///
/// - `test`: crate-wide `#[test]` / `#[bench]` attribute macro shadowing.
/// - `expr_all`: crate-wide `STD_EXPR_MACROS` shadowing (`root.macro_exports()`, non-stdlib
///   `#[macro_use]` dependencies, `#[no_implicit_prelude]` or expr shadowing at the crate root,
///   or a `FAILED_CALL` finding).
/// - `expr_modules`: sorted, deduplicated module keys whose own scope (or an ancestor's) shadows
///   any `STD_EXPR_MACROS` macro when `!expr_all`.
struct ShadowedNames<'a> {
    test: bool,
    expr_all: bool,
    expr_modules: crate::guarded::Scratch<'a, blaze_id::ItemKey>,
}

impl ShadowedNames<'_> {
    fn any_expr(&self) -> bool {
        self.expr_all || !self.expr_modules.is_empty()
    }

    fn module_expr_shadowed(&self, module: blaze_id::ItemKey) -> bool {
        self.expr_all || self.expr_modules.binary_search(&module).is_ok()
    }

    fn needs_definition_reads(&self) -> bool {
        self.test || self.any_expr()
    }
}

/// Maps physical checkout-relative file paths in a crate's [`blaze_scope::items_record::ItemsRecord`]
/// to their `T_ITEMS` outline indices belonging to expr-shadowed modules.
struct ShadowedItemsMap<'a> {
    items: blaze_scope::items_record::ItemsRecord<'a>,
    /// Sorted `(checkout_relative_path, file_index)` rows for `0..items.files()`.
    files: crate::guarded::Scratch<'a, (&'a str, u32)>,
}

impl<'a> ShadowedItemsMap<'a> {
    fn open(items_bytes: &[u8], shown_from: &str, bump: blaze_own::Bump<'a>) -> Option<Self> {
        if items_bytes.is_empty() {
            return None;
        }
        let aligned: &'a [u8] = blaze_scope::resolve::aligned(items_bytes, bump);
        let proof = blaze_scope::items_record::VerifiedItems::check_header(aligned).ok()?;
        let items = blaze_scope::items_record::ItemsRecord::from_verified(proof, bump.alloc());
        let mut files = with alloc = bump.alloc() { crate::guarded::Scratch::with_capacity(items.files()) };
        for idx in 0..items.files() {
            let Ok(file_idx) = u32::try_from(idx) else { return None };
            let row = items.file_surface(file_idx).ok()??;
            let Some(in_pkg) = row.path.in_package(shown_from, bump.alloc()) else { continue };
            let rel = in_pkg
                .strip_prefix("/0/")
                .or_else(|| in_pkg.strip_prefix('/'))
                .unwrap_or(in_pkg.as_str());
            with alloc = bump.alloc() {
                files.push((&*bump.alloc_str(rel), file_idx));
            }
        }
        files.sort_unstable();
        Some(ShadowedItemsMap { items, files })
    }

    /// Populates `out` with sorted, deduplicated [`blaze_surface::ItemIndex`] entries in `file_path`
    /// that belong to a shadowed module in `shadowed`.
    ///
    /// - `Some(true)`: file was matched in `items` and has >= 1 shadowed outline in `out`.
    /// - `Some(false)`: file was matched in `items` and has zero shadowed items (`out` is empty).
    /// - `None`: file was not found in `items` (or reading failed); caller treats the whole file
    ///   conservatively as shadowed.
    fn shadowed_outlines_for_path(
        &self,
        file_path: &[u8],
        shadowed: &ShadowedNames<'_>,
        out: &mut blaze_own::cap::Vec<blaze_surface::ItemIndex>,
    ) -> Option<bool> using alloc: blaze_own::Alloc<'_> {
        out.clear();
        let path_str = core::str::from_utf8(file_path).ok()?;
        let path_str = path_str.strip_prefix("/0/").or_else(|| path_str.strip_prefix('/')).unwrap_or(path_str);
        let lo = self.files.partition_point(|&(p, _)| p < path_str);
        if lo >= self.files.len() || self.files[lo].0 != path_str {
            return None;
        }
        let mut hi = lo;
        while hi < self.files.len() && self.files[hi].0 == path_str {
            let file_idx = self.files[hi].1;
            let indices = self.items.file_item_indices(file_idx).ok()?;
            for row_idx in indices {
                let id = self.items.identity_at(row_idx).ok()??;
                if id.at != Some(blaze_scope::resolve::At::File(file_idx)) {
                    continue;
                }
                if shadowed.module_expr_shadowed(id.module)
                    || (id.kind == blaze_surface::ItemKind::Module && shadowed.module_expr_shadowed(id.key))
                {
                    out.push(id.outline);
                }
            }
            hi += 1;
        }
        if out.is_empty() {
            return Some(false);
        }
        out.sort_unstable();
        crate::guarded::dedup_sorted(out);
        Some(true)
    }
}

/// Shadow check over `names_bytes` (a `CrateScope` payload's `names` section) and `dep_exports`
/// for both `#[test]`/`#[bench]` attribute macros and [`blaze_zir::nested::STD_EXPR_MACROS`]
/// function-like macros.
///
/// Crate-wide shadowing (`root.macro_exports()`, non-stdlib `#[macro_use]` dependencies, crate-root
/// shadowing, or `#[test]` shadowing) protects the whole crate conservatively. Module-local
/// textual/import/glob/prelude shadowing is scoped to the shadowed module(s) and their descendants
/// in the module tree (`names.chain(module)`), so unrelated modules like `main.rs` record zero
/// `definition_cell` reads.
fn shadowed_in_names<'b>(pool: NamesPool<'_>, names_bytes: &[u8], dep_exports: &[Verified<'_>], bump: blaze_own::Bump<'b>) -> Result<ShadowedNames<'b>, bstd::task::TaskError> {
    let alloc = bump.alloc();
    let empty = || ShadowedNames { test: false, expr_all: false, expr_modules: with alloc = alloc { crate::guarded::Scratch::new() } };
    if names_bytes.is_empty() {
        return Ok(empty());
    }
    let aligned = if names_bytes.as_ptr().align_offset(16) == 0 {
        names_bytes
    } else {
        blaze_scope::resolve::aligned(names_bytes, bump)
    };
    let Ok(verified) = blaze_scope::names_record::Verified::check_header(aligned) else {
        return Ok(empty());
    };
    // Glob walks from independent chunks may encounter the same scope. Only
    // its immutable bytes and the proof's atomic verification bits are shared.
    let cache = verified.new_module_cache(alloc);
    let names = blaze_scope::names_record::NamesRecord::open(verified.bind_cache(&cache));
    let is_attr_macro = |def: blaze_surface::Def| {
        matches!(def.kind, blaze_surface::DefKind::Macro(shapes) if shapes.accepts(blaze_surface::CallShape::Attr))
    };
    let is_fn_macro = |def: blaze_surface::Def| {
        matches!(def.kind, blaze_surface::DefKind::Macro(shapes) if shapes.accepts(blaze_surface::CallShape::FnLike))
    };
    let visible_from = |vis: blaze_surface::Visibility, chain: &[blaze_id::ItemKey], krate: blaze_id::CrateItemKey| -> bool {
        match vis {
            blaze_surface::Visibility::Public => true,
            blaze_surface::Visibility::Crate(k) => k == krate,
            blaze_surface::Visibility::Restricted(m) => chain.contains(&m),
        }
    };

    let mut shadowed_test = false;
    let mut expr_all = false;

    let root = names.crate_root();
    for (name, _, shapes) in root.macro_exports() {
        if !shadowed_test && shapes.accepts(blaze_surface::CallShape::Attr) && matches!(name, "test" | "bench") {
            shadowed_test = true;
        }
        if !expr_all && shapes.accepts(blaze_surface::CallShape::FnLike) && blaze_zir::nested::is_std_expr_macro(name) {
            expr_all = true;
        }
        if shadowed_test && expr_all {
            break;
        }
    }
    let is_stdlib_macro = |crates: &[&str], mac: &str, key: blaze_id::ItemKey, shape: blaze_surface::CallShape| -> bool {
        dep_exports.iter().any(|proof| {
            let dep = blaze_scope::scope_record::DepRecord::open(*proof);
            if !crates.contains(&dep.name()) {
                return false;
            }
            if dep.key().prefix() == key.crate_prefix() {
                return true;
            }
            let Some(scope) = dep.scope(dep.root()) else {
                return false;
            };
            let view = scope.view();
            let matches_def = |def: blaze_surface::Def| {
                def.key == key && matches!(def.kind, blaze_surface::DefKind::Macro(shapes) if shapes.accepts(shape))
            };
            if view.get(blaze_surface::Namespace::Macros, mac).map_or(false, |b| matches_def(b.def))
                || view.macro_exports().any(|def| def.name == mac && def.def == key && def.shapes.accepts(shape))
            {
                return true;
            }
            // Built-in prelude macros (`core::prelude::v1::{test, bench, ...}`, `std::prelude::v1::*`).
            let Some(prelude) = view.get(blaze_surface::Namespace::Types, "prelude") else {
                return false;
            };
            let Some(prelude_scope) = dep.scope(prelude.def.key) else {
                return false;
            };
            let Some(v1) = prelude_scope.view().get(blaze_surface::Namespace::Types, "v1") else {
                return false;
            };
            let Some(v1_scope) = dep.scope(v1.def.key) else {
                return false;
            };
            v1_scope.view().get(blaze_surface::Namespace::Macros, mac).map_or(false, |b| matches_def(b.def))
        })
    };
    let is_stdlib_expr_macro = |mac: &str, key: blaze_id::ItemKey| -> bool {
        is_stdlib_macro(&["core", "alloc", "std"], mac, key, blaze_surface::CallShape::FnLike)
    };
    let is_stdlib_test_attr = |attr: &str, key: blaze_id::ItemKey| -> bool {
        is_stdlib_macro(&["core", "std"], attr, key, blaze_surface::CallShape::Attr)
    };

    // Check `#[macro_use] extern crate ...` roots from non-stdlib dependencies.
    let self_root = names.root_module();
    let own_krate = names.key();
    let own_prefix = own_krate.prefix();
    for root_key in root.macro_use() {
        if shadowed_test && expr_all {
            break;
        }
        if root_key == self_root {
            continue;
        }
        let dep = dep_exports
            .iter()
            .map(|proof| blaze_scope::scope_record::DepRecord::open(*proof))
            .find(|dep| dep.root() == root_key);
        let Some(dep) = dep else {
            // Unknown `#[macro_use]` root: conservatively treat expr macros as shadowed.
            expr_all = true;
            continue;
        };
        if matches!(dep.name(), "core" | "alloc" | "std") {
            continue;
        }
        if let Some(scope) = dep.scope(root_key) {
            let view = scope.view();
            if !shadowed_test {
                for attr in ["test", "bench"] {
                    if view.get(blaze_surface::Namespace::Macros, attr).map_or(false, |b| is_attr_macro(b.def)) {
                        shadowed_test = true;
                        break;
                    }
                }
            }
            if !expr_all {
                for &mac in blaze_zir::nested::STD_EXPR_MACROS.iter() {
                    if view.get(blaze_surface::Namespace::Macros, mac).map_or(false, |b| is_fn_macro(b.def)) {
                        expr_all = true;
                        break;
                    }
                }
            }
            if !shadowed_test || !expr_all {
                for def in view.macro_exports() {
                    if !shadowed_test && def.shapes.accepts(blaze_surface::CallShape::Attr) && matches!(def.name, "test" | "bench") {
                        shadowed_test = true;
                    }
                    if !expr_all && def.shapes.accepts(blaze_surface::CallShape::FnLike) && blaze_zir::nested::is_std_expr_macro(def.name) {
                        expr_all = true;
                    }
                }
            }
        }
    }

    // The macro-use roots above are common input. Within a chunk, finding a
    // shadow only skips probes whose result is already true. Union chunk answers
    // before propagating them down the module tree, including across chunks.
    if shadowed_test && expr_all {
        return Ok(ShadowedNames { test: true, expr_all: true, ..empty() });
    }
    let initial = (shadowed_test, expr_all);
    let mut direct_expr = with alloc = alloc { crate::guarded::Scratch::new() };
    pool.map(
        names.modules().len(),
        || names.modules().zip(0u32..).map(|(module, item_id)| {
            // NamesRecord stores a u32 module count and at most u16::MAX
            // 32-byte keys in each encoded ancestor list.
            let byte_len = u32::try_from(core::mem::size_of_val(names.chain(module).unwrap_or(&[]))).unwrap_or(u32::MAX);
            ChunkItem {
                item_id,
                byte_start: 0, byte_len, weight: u64::from(byte_len).max(1),
            }
        }).collect::<std::vec::Vec<_>>(),
        |range| {
            let (mut shadowed_test, mut expr_all) = initial;
            let mut direct_expr = Vec::new_in(Global);
            let mut glob_work = Vec::new_in(Global);
            let mut glob_seen = blaze_hash::HashSet::new_in(Global);
            const MAX_GLOB_STEPS: usize = 256;

            let mut record_direct_expr = |module: blaze_id::ItemKey, expr_all: &mut bool| {
                // An anonymous block module sits inside an enclosing fn/const/static item owned by its
                // nearest non-anonymous ancestor module; mark that enclosing module so its body is covered.
                let owner_mod = if names.anonymous(module) {
                    names
                        .chain(module)
                        .and_then(|chain| chain.iter().copied().find(|&m| !names.anonymous(m)))
                        .unwrap_or(self_root)
                } else {
                    module
                };
                if owner_mod == self_root {
                    *expr_all = true;
                } else {
                    direct_expr.push(owner_mod);
                }
            };

            for module in names.modules().skip(range.start).take(range.len()) {
                if shadowed_test && expr_all {
                    break;
                }
                let mut mod_expr = !expr_all && names.no_implicit_prelude(module);
                let Some(scope) = names.scope(module) else {
                    if !expr_all {
                        record_direct_expr(module, &mut expr_all);
                    }
                    continue;
                };
                // `#[macro_export]` macros are exported crate-wide.
                if !shadowed_test || !expr_all {
                    for def in scope.macro_exports() {
                        if !shadowed_test && def.shapes.accepts(blaze_surface::CallShape::Attr) && matches!(def.name, "test" | "bench") {
                            shadowed_test = true;
                        }
                        if !expr_all && def.shapes.accepts(blaze_surface::CallShape::FnLike) && blaze_zir::nested::is_std_expr_macro(def.name) {
                            expr_all = true;
                        }
                        if shadowed_test && expr_all {
                            break;
                        }
                    }
                }
                // Module-local textual `macro_rules!` (and `#[macro_use]` children already carried in).
                if !shadowed_test || (!expr_all && !mod_expr) {
                    for def in scope.textual() {
                        if !shadowed_test && def.shapes.accepts(blaze_surface::CallShape::Attr) && matches!(def.name, "test" | "bench") {
                            shadowed_test = true;
                        }
                        if !expr_all && !mod_expr && def.shapes.accepts(blaze_surface::CallShape::FnLike) && blaze_zir::nested::is_std_expr_macro(def.name) {
                            mod_expr = true;
                        }
                        if shadowed_test && (expr_all || mod_expr) {
                            break;
                        }
                    }
                }
                if !shadowed_test {
                    for attr in ["test", "bench"] {
                        if let Some(binding) = scope.get(blaze_surface::Namespace::Macros, attr) {
                            if is_attr_macro(binding.def)
                                && !is_stdlib_test_attr(attr, binding.def.key) {
                                shadowed_test = true;
                                break;
                            }
                        }
                    }
                }
                if !expr_all && !mod_expr {
                    for &mac in blaze_zir::nested::STD_EXPR_MACROS.iter() {
                        if let Some(binding) = scope.get(blaze_surface::Namespace::Macros, mac) {
                            if is_fn_macro(binding.def)
                                && !is_stdlib_expr_macro(mac, binding.def.key) {
                                mod_expr = true;
                                break;
                            }
                        }
                    }
                }
                // Check glob-imported modules (local and dependency), since `ScopeView::bindings()` does
                // not materialize glob-imported names. Enums export no macros and are skipped.
                let want_test = !shadowed_test;
                let want_expr = !expr_all && !mod_expr;
                if (want_test || want_expr) && blaze_surface::ScopeView::globs(&scope).len() > 0 {
                    let start_chain = names.chain(module).unwrap_or(&[]);
                    glob_work.clear();
                    glob_seen.clear();
                    glob_seen.insert(module);
                    for edge in blaze_surface::ScopeView::globs(&scope) {
                        if edge.source.kind == blaze_surface::DefKind::Module {
                            glob_work.push(edge.source.key);
                        }
                    }
                    while let Some(target) = glob_work.pop() {
                        if glob_seen.contains(&target) {
                            continue;
                        }
                        if glob_seen.len() >= MAX_GLOB_STEPS {
                            if want_test {
                                shadowed_test = true;
                            }
                            if want_expr {
                                mod_expr = true;
                            }
                            break;
                        }
                        glob_seen.insert(target);
                        if target.crate_prefix() == own_prefix {
                            let Some(tscope) = names.scope(target) else {
                                if want_test {
                                    shadowed_test = true;
                                }
                                if want_expr {
                                    mod_expr = true;
                                }
                                break;
                            };
                            if !shadowed_test {
                                for attr in ["test", "bench"] {
                                    if let Some(binding) = tscope.get(blaze_surface::Namespace::Macros, attr) {
                                        if visible_from(binding.vis, start_chain, own_krate)
                                            && is_attr_macro(binding.def)
                                            && !is_stdlib_test_attr(attr, binding.def.key) {
                                            shadowed_test = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if !expr_all && !mod_expr {
                                for &mac in blaze_zir::nested::STD_EXPR_MACROS.iter() {
                                    if let Some(binding) = tscope.get(blaze_surface::Namespace::Macros, mac) {
                                        if visible_from(binding.vis, start_chain, own_krate)
                                            && is_fn_macro(binding.def)
                                            && !is_stdlib_expr_macro(mac, binding.def.key) {
                                            mod_expr = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            for edge in blaze_surface::ScopeView::globs(&tscope) {
                                if edge.source.kind == blaze_surface::DefKind::Module && visible_from(edge.vis, start_chain, own_krate) {
                                    glob_work.push(edge.source.key);
                                }
                            }
                        } else {
                            let dep = dep_exports
                                .iter()
                                .map(|proof| blaze_scope::scope_record::DepRecord::open(*proof))
                                .find(|dep| dep.key().prefix() == target.crate_prefix());
                            let Some(dep) = dep else {
                                // Unknown foreign glob source: conservatively flag shadowed.
                                if want_test {
                                    shadowed_test = true;
                                }
                                if want_expr {
                                    mod_expr = true;
                                }
                                break;
                            };
                            let Some(tscope) = dep.scope(target) else {
                                if want_test {
                                    shadowed_test = true;
                                }
                                if want_expr {
                                    mod_expr = true;
                                }
                                break;
                            };
                            let view = tscope.view();
                            if !shadowed_test {
                                for attr in ["test", "bench"] {
                                    if let Some(binding) = view.get(blaze_surface::Namespace::Macros, attr) {
                                        if binding.vis == blaze_surface::Visibility::Public
                                            && is_attr_macro(binding.def)
                                            && !is_stdlib_test_attr(attr, binding.def.key) {
                                            shadowed_test = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if !expr_all && !mod_expr {
                                for &mac in blaze_zir::nested::STD_EXPR_MACROS.iter() {
                                    if let Some(binding) = view.get(blaze_surface::Namespace::Macros, mac) {
                                        if binding.vis == blaze_surface::Visibility::Public
                                            && is_fn_macro(binding.def)
                                            && !is_stdlib_expr_macro(mac, binding.def.key) {
                                            mod_expr = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if !shadowed_test || (!expr_all && !mod_expr) {
                                for def in view.macro_exports() {
                                    if !shadowed_test
                                        && def.shapes.accepts(blaze_surface::CallShape::Attr)
                                        && matches!(def.name, "test" | "bench")
                                        && !is_stdlib_test_attr(def.name, def.def)
                                    {
                                        shadowed_test = true;
                                    }
                                    if !expr_all
                                        && !mod_expr
                                        && def.shapes.accepts(blaze_surface::CallShape::FnLike)
                                        && blaze_zir::nested::is_std_expr_macro(def.name)
                                        && !is_stdlib_expr_macro(def.name, def.def)
                                    {
                                        mod_expr = true;
                                    }
                                }
                            }
                            for edge in blaze_surface::ScopeView::globs(&view) {
                                if edge.source.kind == blaze_surface::DefKind::Module && edge.vis == blaze_surface::Visibility::Public {
                                    glob_work.push(edge.source.key);
                                }
                            }
                        }
                        if shadowed_test && (expr_all || mod_expr) {
                            break;
                        }
                    }
                }
                if !expr_all && mod_expr {
                    record_direct_expr(module, &mut expr_all);
                }
            }
            (shadowed_test, expr_all, direct_expr)
        },
        |(test, all, local)| {
            shadowed_test |= test;
            expr_all |= all;
            with alloc = alloc {
                direct_expr.extend_from_slice(&local);
            }
        },
    )?;

    let mut expr_modules = with alloc = alloc { crate::guarded::Scratch::new() };
    if !expr_all && !direct_expr.is_empty() {
        direct_expr.sort_unstable();
        crate::guarded::dedup_sorted(&mut direct_expr);
        // Propagate shadowing to every descendant module in the module tree (textual `macro_rules!`
        // in a parent module is visible to child `mod`s declared after it, and block modules
        // inherit their enclosing module's scope).
        for module in names.modules() {
            if direct_expr.binary_search(&module).is_ok()
                || names.chain(module).map_or(false, |chain| chain.iter().any(|anc| direct_expr.binary_search(anc).is_ok()))
            {
                with alloc = alloc {
                    expr_modules.push(module);
                }
            }
        }
        expr_modules.sort_unstable();
        crate::guarded::dedup_sorted(&mut expr_modules);
    }
    Ok(ShadowedNames { test: shadowed_test, expr_all, expr_modules })
}

#[cfg(test)]
fn has_shadowed_test_attr(names_bytes: &[u8], bump: blaze_own::Bump<'_>) -> bool {
    shadowed_in_names(NamesPool(None), names_bytes, &[], bump).expect("Names analysis").test
}

#[cfg(test)]
fn has_shadowed_expr_macro(names_bytes: &[u8], dep_exports: &[Verified<'_>], bump: blaze_own::Bump<'_>) -> bool {
    shadowed_in_names(NamesPool(None), names_bytes, dep_exports, bump).expect("Names analysis").any_expr()
}

/// Returns `true` if `index` or any enclosing ancestor in `view` appears in the sorted `allowed`
/// outline-index slice (covering free items directly in `T_ITEMS`, associated items inside
/// `impl`/`trait` blocks whose owner is in `T_ITEMS`, and items inside inline `mod`s).
fn entry_in_shadowed_outlines(
    view: blaze_surface::FileItemsView<'_>,
    index: blaze_surface::ItemIndex,
    allowed: &[blaze_surface::ItemIndex],
) -> bool {
    let mut cur = Some(index);
    let mut steps = 0usize;
    while let Some(idx) = cur {
        if allowed.binary_search(&idx).is_ok() {
            return true;
        }
        steps += 1;
        if steps > view.len() {
            return true;
        }
        cur = view.item(idx).and_then(|e| e.item.parent);
    }
    false
}

/// Records `definition_cell(entry_name)` reads for entries whose bodies `Outline::surface()`
/// omits when shadowed: attributed functions (`shadowed_test`) and `Fn`/`Const`/`Static`
/// items with `body_holds_items == true` (`shadowed_expr`, optionally narrowed to items whose
/// outline index or enclosing item appears in `expr_outlines`). Each matching entry is recorded once.
#[expect(clippy::too_many_arguments, reason = "file identity, shadow flags/filter, and output read lists")]
fn record_shadowed_definition_reads<A: core::alloc::Allocator>(
    pool: NamesPool<'_>,
    file_name: Name,
    file_path: &[u8],
    view: blaze_surface::FileItemsView<'_>,
    shadowed_test: bool,
    shadowed_expr: bool,
    expr_outlines: Option<&[blaze_surface::ItemIndex]>,
    record_reads: &mut Vec<(Name, ContentId), A>,
    reads: &mut SVec<'_, (CellId, ContentId)>,
) -> Result<(), bstd::task::TaskError> {
    let sig_file = crate::signature::SignatureFile::new(file_path);
    pool.map(
        view.len(),
        || view.children(None).map(|(index, entry)| {
            let span = entry.item.range;
            ChunkItem {
                item_id: index.0,
                byte_start: span.start,
                byte_len: span.len(),
                weight: u64::from(span.len()).max(1),
            }
        }).collect::<std::vec::Vec<_>>(),
        |range| {
            let mut matched = Vec::new_in(Global);
            // FileItemsView verifies the u32 row count before exposing the iterator.
            for (index, entry) in (0u32..).zip(view.items()).skip(range.start).take(range.len()) {
                let item_idx = blaze_surface::ItemIndex(index);
                let want_test = shadowed_test
                    && entry.item.kind() == blaze_surface::ItemKind::Function
                    && view.attrs(&entry.item).any(|attr| attr.kind == blaze_surface::AttrKind::Other);
                let want_expr = shadowed_expr
                    && matches!(
                        entry.item.detail,
                        blaze_surface::ItemDetail::Fn { body_holds_items: true }
                            | blaze_surface::ItemDetail::Const { body_holds_items: true }
                            | blaze_surface::ItemDetail::Static { body_holds_items: true }
                    )
                    && expr_outlines.map_or(true, |allowed| entry_in_shadowed_outlines(view, item_idx, allowed));
                if want_test || want_expr {
                    let entry_name = sig_file.entry_from_chain(crate::signature::stored_chain(view, item_idx));
                    matched.push((entry_name, entry.item.hash));
                }
            }
            matched
        },
        |matched| {
            for (entry_name, hash) in matched {
                record_reads.push((entry_name, hash));
                reads.push((CellId { of: file_name, cell: crate::engine_tasks::definition_cell(entry_name) }, hash));
            }
        },
    )
}

/// Records `definition_cell(entry_name)` reads for every function in `view` carrying an
/// `AttrKind::Other` attribute (which includes bare `#[test]` and `#[bench]`).
#[cfg(test)]
fn record_attr_fn_definition_reads<A: core::alloc::Allocator>(
    file_name: Name,
    file_path: &[u8],
    view: blaze_surface::FileItemsView<'_>,
    record_reads: &mut Vec<(Name, ContentId), A>,
    reads: &mut SVec<'_, (CellId, ContentId)>,
) {
    record_shadowed_definition_reads(NamesPool(None), file_name, file_path, view, true, false, None, record_reads, reads).expect("Names analysis");
}

/// Results may arrive in any order. The engine's task index orders every observable merge.
fn order_completions<T>(answers: &mut [(usize, T)]) {
    #[cfg(test)]
    if schedule_test::finish_order() { return; }
    answers.sort_unstable_by_key(|(index, _)| *index);
}

#[cfg(test)]
pub(crate) mod schedule_test {
    use super::{
        Admissions, BTreeMap, CHECKED, Cell, CellId, Class, ContentId, Cx, Done, EngineCheckError,
        EngineTask, Failure, Frame, Global, Heap4, Infallible, Key, Kind, LazyExports, Name,
        NamesPool, SVec, ShadowedItemsMap, SharedAlloc, Sysroot, Tag, TaskFailure, Vec, Verified,
        build_names_dag, exports_digest, has_shadowed_expr_macro, has_shadowed_test_attr,
        record_attr_fn_definition_reads, record_shadowed_definition_reads, shadowed_in_names, work,
    };
    use core::cell::RefCell;
    use std::vec::Vec as List;

    #[test]
    fn engine_script_names_refuses_readmission_before_and_after_filing() {
        let mut admissions = Admissions(BTreeMap::new_in(Global));
        let task = Name::new(Kind::CrateScope, Name::file(b"free1/src/lib.rs").subject);
        admissions.admit(task).expect("first entry");
        assert!(matches!(admissions.admit(task), Err(EngineCheckError::Twice { task: refused }) if refused == task));
        admissions.finish(task).expect("the first entry can still file its result");
        assert!(matches!(admissions.admit(task), Err(EngineCheckError::Twice { task: refused }) if refused == task));
        println!("duplicate Names admission refused before and after filing");
    }

    #[test]
    fn names_dag_critical_path_priority_ranks_hubs_ahead_of_leaves_and_breaks_ties_by_index() {
        // Graph:
        //   0 (leaf_a): no dependents
        //   1 (core):   depended on by 2 (alloc), 3 (std), 4 (syn), 5 (app_a), 6 (app_b)
        //   2 (alloc):  depends on 1; depended on by 3 (std)
        //   3 (std):    depends on 1, 2; depended on by 4 (syn), 5 (app_a), 6 (app_b)
        //   4 (syn):    depends on 1, 3; depended on by 5 (app_a), 6 (app_b)
        //   5 (app_a):  depends on 1, 3, 4 (leaf)
        //   6 (app_b):  depends on 1, 3, 4 (leaf)
        //   7 (leaf_b): no dependents
        let edges: [&[usize]; 8] = [
            &[],
            &[],
            &[1],
            &[1, 2],
            &[1, 3],
            &[1, 3, 4],
            &[1, 3, 4],
            &[],
        ];
        let frame = Frame::with_reserve(1 << 20, Tag::Nameres).expect("dag test frame");
        let dag = build_names_dag(edges.len(), |_| true, |at| edges[at].iter().copied(), |_| false, &frame).expect("acyclic dag");

        // Wave depths match longest path from roots.
        assert_eq!(dag.entries[0].depth, 0);
        assert_eq!(dag.entries[1].depth, 0);
        assert_eq!(dag.entries[2].depth, 1);
        assert_eq!(dag.entries[3].depth, 2);
        assert_eq!(dag.entries[4].depth, 3);
        assert_eq!(dag.entries[5].depth, 4);
        assert_eq!(dag.entries[6].depth, 4);
        assert_eq!(dag.entries[7].depth, 0);

        // Critical-path priority strictly prioritizes hubs on the critical path over leaves.
        assert!(dag.prio(1) > dag.prio(2), "core > alloc");
        assert!(dag.prio(2) > dag.prio(3), "alloc > std");
        assert!(dag.prio(3) > dag.prio(4), "std > syn");
        assert!(dag.prio(4) > dag.prio(5), "syn > app_a");
        assert_eq!(dag.prio(0), 1);
        assert_eq!(dag.prio(7), 1);
        assert!(dag.prio(1) > dag.prio(0), "hub core must outrank wave-0 leaf");

        // Verify Heap4 priority ordering on wave-0 crates: core(1) pops before leaf_a(0) and leaf_b(7),
        // with equal-priority leaves broken deterministically by crate index (0 before 7).
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct PrioKey {
            prio: u32,
            at: usize,
        }
        impl PartialOrd for PrioKey {
            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }
        impl Ord for PrioKey {
            fn cmp(&self, other: &Self) -> core::cmp::Ordering {
                other.prio.cmp(&self.prio).then_with(|| self.at.cmp(&other.at))
            }
        }
        let mut heap: Heap4<PrioKey, &Frame> = Heap4::new_in(&frame);
        for at in [7usize, 0, 1] {
            heap.push(PrioKey { prio: dag.prio(at), at });
        }
        assert_eq!(heap.pop().map(|k| k.at), Some(1));
        assert_eq!(heap.pop().map(|k| k.at), Some(0));
        assert_eq!(heap.pop().map(|k| k.at), Some(7));
        assert_eq!(heap.pop(), None);

        // Reverse CSR `dependents_of` lists exact sorted dependents.
        assert_eq!(dag.dependents_of(1), &[2, 3, 4, 5, 6]);
        assert_eq!(dag.dependents_of(4), &[5, 6]);
        assert!(dag.dependents_of(0).is_empty());

        // Cycle detection returns Err.
        let cyclic: [&[usize]; 2] = [&[1], &[0]];
        assert!(build_names_dag(cyclic.len(), |_| true, |at| cyclic[at].iter().copied(), |_| false, &frame).is_err());
    }

    #[test]
    fn names_dag_uses_proc_macro_propagates_transitively_to_dependents_only() {
        // 0: core, 1: memchr (depends on 0), 2: pm (proc-macro, depends on 0),
        // 3: mid (depends on 0, 2), 4: app (depends on 3), 5: free (depends on 0, 1).
        let edges: [&[usize]; 6] = [&[], &[0], &[0], &[0, 2], &[3], &[0, 1]];
        let frame = Frame::with_reserve(1 << 20, Tag::Nameres).expect("dag test frame");
        let dag = build_names_dag(edges.len(), |_| true, |at| edges[at].iter().copied(), |at| at == 2, &frame).expect("acyclic dag");
        assert!(!dag.uses_proc_macro(0), "core does not use proc macros");
        assert!(!dag.uses_proc_macro(1), "memchr does not use proc macros");
        assert!(dag.uses_proc_macro(2), "proc-macro crate uses proc macros");
        assert!(dag.uses_proc_macro(3), "direct dependent uses proc macros");
        assert!(dag.uses_proc_macro(4), "transitive dependent uses proc macros");
        assert!(!dag.uses_proc_macro(5), "proc-macro-free crate never pays proc runner init");
    }

    #[test]
    fn lazy_exports_verifies_once_across_concurrent_workers() {
        let frame = Frame::with_reserve(2 << 20, Tag::Nameres).expect("lazy exports frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let local = bump.alloc();
        let key = blaze_id::CrateItemKey(ContentId::of("test lazy_exports_once", b"lazy_hub"));
        let raw = blaze_scope::crate_scope::error_record(key, "lazy_hub", blaze_surface::Edition::E2024, local).expect("error_record");
        let aligned = blaze_scope::resolve::aligned(&raw, bump);
        let lazy: &LazyExports<'_> = frame.alloc(LazyExports::new(aligned, "lazy_hub_concurrent", None));

        {
            let mut checks = CHECKED.lock();
            checks.krate = "lazy_hub_concurrent";
            checks.count = 0;
        }
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(41, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("root context");
        let scope = cx.scope();
        scope.narrow_workers(core::num::NonZeroU32::new(8).expect("nonzero"), Class::Foreground);
        let mut handles = Vec::with_capacity_in(16, &frame);
        for _ in 0..16 {
            handles.push(scope.may_overlap("lazy exports verify test", 64 << 10, move |_cx: &Cx| {
                let proof = lazy.verify().expect("valid exports record");
                assert_eq!(proof.key(), key);
                Ok::<_, Infallible>(lazy.digest())
            }));
        }
        let expected_digest = exports_digest(aligned);
        for h in handles.into_iter() {
            assert_eq!(h.join(&cx).expect("join worker"), expected_digest);
        }
        scope.join(&cx).expect("join scope");
        let count = {
            let mut checks = CHECKED.lock();
            checks.krate = "";
            core::mem::replace(&mut checks.count, 0)
        };
        assert_eq!(count, 1, "LazyExports must verify exactly once across 16 concurrent workers");
    }

    #[test]
    fn shadowed_test_proc_macro_records_definition_cell_while_builtin_test_does_not() {
        use blaze_id::CrateItemKey;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct MemSources<'a>(&'a [(usize, &'a str, &'a str)]);
        impl<'a> SourceTexts<'a> for MemSources<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                self.0.iter().find(|&&(k, p, _)| k == krate && p == path).map(|&(_, _, text)| text)
            }
        }

        let proc_src = "#![no_core]\n#[proc_macro_attribute]\npub fn test(_attr: TokenStream, item: TokenStream) -> TokenStream { item }\n";
        let user_src = "#![no_core]\nuse my_macros::test;\n#[test]\nfn shadowed_test() { let x = 1; }\nfn plain_fn() { let y = 2; }\n";
        let normal_src = "#![no_core]\n#[test]\nfn builtin_test() { let x = 1; }\nfn plain_fn() { let y = 2; }\n";

        let frame = Frame::with_reserve(8 << 20, Tag::Nameres).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let rust = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let proc_implicit = Implicit { proc_macro: true, ..rust };
        let sources = MemSources(&[
            (0, "/macros/lib.rs", proc_src),
            (1, "/user/lib.rs", user_src),
            (2, "/normal/lib.rs", normal_src),
        ]);
        let deps_user = [("my_macros", 0usize)];
        let test_cfg = [("test", None)];
        let crates = [
            CrateInput {
                name: "my_macros",
                key: CrateItemKey(ContentId::of("test shadowed_test proc_macro", b"my_macros")),
                edition: Edition::E2021,
                implicit: proc_implicit,
                root: "/macros/lib.rs",
                shown_from: "/",
                features: &[],
                deps: &[],
                cfg: &[],
                script: None,
            },
            CrateInput {
                name: "user",
                key: CrateItemKey(ContentId::of("test shadowed_test user", b"user")),
                edition: Edition::E2021,
                implicit: rust,
                root: "/user/lib.rs",
                shown_from: "/",
                features: &[],
                deps: &deps_user,
                cfg: &test_cfg,
                script: None,
            },
            CrateInput {
                name: "normal",
                key: CrateItemKey(ContentId::of("test shadowed_test normal", b"normal")),
                edition: Edition::E2021,
                implicit: rust,
                root: "/normal/lib.rs",
                shown_from: "/",
                features: &[],
                deps: &[],
                cfg: &test_cfg,
                script: None,
            },
        ];
        let solved = resolve_crates(&crates, Sysroot::default(), &sources, &blaze_scope::task::Serial, bump).expect("resolve_crates");
        let user_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), solved.krate(1)).expect("encode user names");
        let normal_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), solved.krate(2)).expect("encode normal names");

        assert!(has_shadowed_test_attr(&user_names, bump), "crate importing user #[proc_macro_attribute] pub fn test must trigger definition_cell reads");
        assert!(!has_shadowed_test_attr(&normal_names, bump), "normal crate using built-in #[test] must not trigger definition_cell reads");

        let outline = blaze_zir::file_items::outline(user_src, Edition::E2021, alloc);
        let file_items_bytes = outline.to_file_items(user_src, ContentId::of(crate::sweep::FILE_DOMAIN, user_src.as_bytes()), alloc).expect("to_file_items");
        let file_items_aligned = blaze_scope::resolve::aligned(&file_items_bytes, bump);
        let view = blaze_surface::FileItemsView::read(file_items_aligned).expect("FileItemsView::read");
        let file_name = Name::file(b"user/lib.rs");
        let heap = blaze_own::testing::heap();
        let mut record_reads: Vec<(Name, ContentId), SharedAlloc<'_>> = Vec::new_in(heap.shared());
        let mut reads: SVec<'_, (CellId, ContentId)> = SVec::new_in(heap.shared());
        record_attr_fn_definition_reads(file_name, b"user/lib.rs", view, &mut record_reads, &mut reads);

        assert_eq!(reads.len(), 1, "only attributed #[test] fn must record definition_cell, not plain_fn");
        let sig_file = crate::signature::SignatureFile::new(b"user/lib.rs");
        let shadowed_item = view.items().enumerate().find(|(_, e)| e.name == "shadowed_test").expect("shadowed_test entry");
        let expected_entry = sig_file.entry_from_chain(crate::signature::stored_chain(view, blaze_surface::ItemIndex(u32::try_from(shadowed_item.0).expect("small"))));
        let expected_cell = CellId { of: file_name, cell: crate::engine_tasks::definition_cell(expected_entry) };
        assert_eq!(reads[0], (expected_cell, shadowed_item.1.item.hash));
        assert_eq!(record_reads[0], (expected_entry, shadowed_item.1.item.hash));
    }

    #[test]
    fn shadowed_std_expr_macro_records_definition_cell_while_normal_crate_does_not() {
        use blaze_id::CrateItemKey;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct MemSources<'a>(&'a [(usize, &'a str, &'a str)]);
        impl<'a> SourceTexts<'a> for MemSources<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                self.0.iter().find(|&&(k, p, _)| k == krate && p == path).map(|&(_, _, text)| text)
            }
        }

        let macro_dep_src = "#![no_core]\n#[macro_export]\nmacro_rules! println { ($($t:tt)*) => {}; }\n";
        let local_shadow_src = "#![no_core]\nmacro_rules! assert_eq { ($a:expr, $b:expr) => {}; }\nfn calls_assert() { assert_eq!(1, 1); }\nfn plain_fn() { let y = 2; }\n";
        let import_shadow_src = "#![no_core]\nuse dep_macros::println;\nfn calls_println() { println!(\"hi\"); }\n";
        let no_prelude_src = "#![no_core]\n#![no_implicit_prelude]\nfn plain() { let x = 1; }\n";
        let normal_src = "#![no_core]\nfn plain() { let x = 1; }\n";

        let frame = Frame::with_reserve(8 << 20, Tag::Nameres).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let rust = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let sources = MemSources(&[
            (0, "/dep/lib.rs", macro_dep_src),
            (1, "/local/lib.rs", local_shadow_src),
            (2, "/imported/lib.rs", import_shadow_src),
            (3, "/noprelude/lib.rs", no_prelude_src),
            (4, "/normal/lib.rs", normal_src),
        ]);
        const DEPS_IMPORTED: &[(&str, usize)] = &[("dep_macros", 0usize)];
        let mk = |name: &'static str, root: &'static str, deps: &'static [(&'static str, usize)]| CrateInput {
            name,
            key: CrateItemKey(ContentId::of("test shadowed_expr_macro", name.as_bytes())),
            edition: Edition::E2021,
            implicit: rust,
            root,
            shown_from: "/",
            features: &[],
            deps,
            cfg: &[],
            script: None,
        };
        let crates = [
            mk("dep_macros", "/dep/lib.rs", &[]),
            mk("local_shadow", "/local/lib.rs", &[]),
            mk("import_shadow", "/imported/lib.rs", DEPS_IMPORTED),
            mk("no_prelude", "/noprelude/lib.rs", &[]),
            mk("normal", "/normal/lib.rs", &[]),
        ];
        let solved = resolve_crates(&crates, Sysroot::default(), &sources, &blaze_scope::task::Serial, bump).expect("resolve_crates");
        let local_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), solved.krate(1)).expect("encode local");
        let import_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), solved.krate(2)).expect("encode import");
        let noprelude_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), solved.krate(3)).expect("encode noprelude");
        let normal_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), solved.krate(4)).expect("encode normal");

        assert!(has_shadowed_expr_macro(&local_names, &[], bump), "local macro_rules! assert_eq must trigger expr-macro shadow guard");
        assert!(has_shadowed_expr_macro(&import_names, &[], bump), "imported use dep_macros::println must trigger expr-macro shadow guard");
        assert!(has_shadowed_expr_macro(&noprelude_names, &[], bump), "#![no_implicit_prelude] must trigger expr-macro shadow guard");
        assert!(!has_shadowed_expr_macro(&normal_names, &[], bump), "normal crate must not trigger expr-macro shadow guard");

        // `record_shadowed_definition_reads` records `definition_cell` ONLY for items with `body_holds_items == true`.
        let outline = blaze_zir::file_items::outline(local_shadow_src, Edition::E2021, alloc);
        let file_items_bytes = outline.to_file_items(local_shadow_src, ContentId::of(crate::sweep::FILE_DOMAIN, local_shadow_src.as_bytes()), alloc).expect("to_file_items");
        let file_items_aligned = blaze_scope::resolve::aligned(&file_items_bytes, bump);
        let view = blaze_surface::FileItemsView::read(file_items_aligned).expect("FileItemsView::read");
        let file_name = Name::file(b"local/lib.rs");
        let heap = blaze_own::testing::heap();
        let mut record_reads: Vec<(Name, ContentId), SharedAlloc<'_>> = Vec::new_in(heap.shared());
        let mut reads: SVec<'_, (CellId, ContentId)> = SVec::new_in(heap.shared());
        record_shadowed_definition_reads(NamesPool(None), file_name, b"local/lib.rs", view, false, true, None, &mut record_reads, &mut reads).expect("Names analysis");

        assert_eq!(reads.len(), 1, "only fn with body_holds_items=true must record definition_cell, not plain_fn");
        let sig_file = crate::signature::SignatureFile::new(b"local/lib.rs");
        let calls_item = view.items().enumerate().find(|(_, e)| e.name == "calls_assert").expect("calls_assert entry");
        let expected_entry = sig_file.entry_from_chain(crate::signature::stored_chain(view, blaze_surface::ItemIndex(u32::try_from(calls_item.0).expect("small"))));
        let expected_cell = CellId { of: file_name, cell: crate::engine_tasks::definition_cell(expected_entry) };
        assert_eq!(reads[0], (expected_cell, calls_item.1.item.hash));
        assert_eq!(record_reads[0], (expected_entry, calls_item.1.item.hash));
    }

    #[test]
    fn names_chunks_preserve_nested_definition_read_order() {
        use core::fmt::Write;

        let mut text = std::string::String::new();
        for i in 0..160 {
            writeln!(text, "mod m{i} {{ #[test] fn check() {{}} }}").expect("test source");
        }
        let frame = Frame::with_reserve(8 << 20, Tag::Nameres).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let outline = blaze_zir::file_items::outline(&text, blaze_surface::Edition::E2021, bump.alloc());
        let id = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
        let bytes = outline.to_file_items(&text, id, bump.alloc()).expect("file items");
        let view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(&bytes, bump)).expect("file outline");
        let io = bstd::io::Io::sim(71);
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("root context");
        let heap = blaze_own::testing::heap();
        let run = |workers| {
            // Give the inline simulator the requested partition count so it executes
            // both the single pass and the chunked merge even on a single host thread.
            let pool = NamesPool(Some((&cx, core::num::NonZeroU32::new(workers).expect("worker count"))));
            let mut record = Vec::new_in(heap.shared());
            let mut cells = SVec::new_in(heap.shared());
            record_shadowed_definition_reads(pool, Name::file(b"lib.rs"), b"lib.rs", view, true, false, None, &mut record, &mut cells).expect("Names analysis");
            (record, cells)
        };
        let serial = run(1);
        let parallel = run(4);
        assert_eq!(serial.0.len(), 160);
        assert_eq!(serial.0.as_slice(), parallel.0.as_slice());
        assert_eq!(serial.1.as_slice(), parallel.1.as_slice());
    }

    #[test]
    fn stdlib_prelude_test_attr_does_not_trigger_shadowed_definition_reads() {
        use blaze_id::CrateItemKey;
        use blaze_scope::crate_scope::resolve_crate;
        use blaze_scope::prepares::Prepares;
        use blaze_scope::resolve::{CrateInput, SourceTexts};
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct MemSources<'a>(&'a [(usize, &'a str, &'a str)]);
        impl<'a> SourceTexts<'a> for MemSources<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                self.0.iter().find(|&&(k, p, _)| k == krate && p == path).map(|&(_, _, text)| text)
            }
        }

        let core_src = "#![no_core]\n\
            pub mod macros {\n\
                pub mod builtin {\n\
                    #[rustc_builtin_macro]\n\
                    pub macro test($item:item) {}\n\
                }\n\
            }\n\
            pub mod prelude {\n\
                pub mod v1 {\n\
                    pub use crate::macros::builtin::test;\n\
                }\n\
            }\n";
        let user_src = "#![no_core]\nuse core::prelude::v1::*;\n#[test]\nfn ok() { let x = 1; }\n";

        let frame = Frame::with_reserve(8 << 20, Tag::Nameres).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let prepares = Prepares::new_in(bump);
        let rust = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let sources = MemSources(&[
            (0, "/core/lib.rs", core_src),
            (1, "/user/lib.rs", user_src),
        ]);
        let core_input = CrateInput {
            name: "core",
            key: CrateItemKey(ContentId::of("test stdlib prelude test", b"core")),
            edition: Edition::E2021,
            implicit: rust,
            root: "/core/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let core_solved = resolve_crate(&core_input, &[], Sysroot::default(), &sources, 0, &blaze_scope::task::Serial, prepares, bump).expect("resolve core");
        let core_exports = blaze_scope::resolve::aligned(&core_solved.record, bump);
        let core_verified = Verified::check(core_exports).expect("verify core exports");

        const DEPS_USER: &[(&str, usize)] = &[("core", 0usize)];
        const TEST_CFG: &[(&str, Option<&str>)] = &[("test", None)];
        let user_input = CrateInput {
            name: "user",
            key: CrateItemKey(ContentId::of("test stdlib prelude test", b"user")),
            edition: Edition::E2021,
            implicit: rust,
            root: "/user/lib.rs",
            shown_from: "/",
            features: &[],
            deps: DEPS_USER,
            cfg: TEST_CFG,
            script: None,
        };
        let user_solved = resolve_crate(&user_input, &[core_exports], Sysroot::default(), &sources, 1, &blaze_scope::task::Serial, prepares, bump).expect("resolve user");
        let user_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), user_solved.names).expect("encode user names");

        assert!(
            !shadowed_in_names(NamesPool(None), &user_names, &[core_verified], bump).expect("Names analysis").test,
            "importing core::prelude::v1::* built-in #[test] must not falsely trigger shadowed_test"
        );
        // Without stdlib exports proof, the same glob conservatively flags shadowed_test=true (planted-bug control).
        assert!(
            shadowed_in_names(NamesPool(None), &user_names, &[], bump).expect("Names analysis").test,
            "unrecognized #[test] macro binding must conservatively flag shadowed_test"
        );
    }

    #[test]
    fn module_local_expr_macro_shadowing_excludes_root_and_includes_descendants() {
        use blaze_id::CrateItemKey;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_surface::{Edition, Namespace};
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct MemSources<'a>(&'a [(usize, &'a str, &'a str)]);
        impl<'a> SourceTexts<'a> for MemSources<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                self.0.iter().find(|&&(k, p, _)| k == krate && p == path).map(|&(_, _, text)| text)
            }
        }

        let main_src = "#![no_core]\nmod doc;\nmod sibling;\nfn main() { write!(1, \"root\"); }\n";
        let doc_src = "mod help;\nfn doc_fn() { write!(1, \"doc\"); }\n";
        let help_src = "macro_rules! write { ($($t:tt)*) => {}; }\nmod child;\nfn help_fn() { write!(1, \"help\"); }\nfn help_plain() { let x = 1; }\n";
        let child_src = "fn child_fn() { write!(1, \"child\"); }\n";
        let sibling_src = "fn sibling_fn() { write!(1, \"sibling\"); }\n";
        let inline_src = "#![no_core]\nfn root_fn() { write!(1, \"root\"); }\nmod shadowed_inline {\n    macro_rules! write { ($($t:tt)*) => {}; }\n    fn inner_fn() { write!(1, \"inner\"); }\n}\n";

        let frame = Frame::with_reserve(8 << 20, Tag::Nameres).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let rust = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let sources = MemSources(&[
            (0, "/rg/main.rs", main_src),
            (0, "/rg/doc/mod.rs", doc_src),
            (0, "/rg/doc/help.rs", help_src),
            (0, "/rg/doc/help/child.rs", child_src),
            (0, "/rg/sibling.rs", sibling_src),
            (1, "/inline/lib.rs", inline_src),
        ]);
        let crates = [
            CrateInput {
                name: "rg",
                key: CrateItemKey(ContentId::of("test module_local_expr_shadow", b"rg")),
                edition: Edition::E2021,
                implicit: rust,
                root: "/rg/main.rs",
                shown_from: "/",
                features: &[],
                deps: &[],
                cfg: &[],
                script: None,
            },
            CrateInput {
                name: "inline_crate",
                key: CrateItemKey(ContentId::of("test module_local_expr_shadow", b"inline")),
                edition: Edition::E2021,
                implicit: rust,
                root: "/inline/lib.rs",
                shown_from: "/",
                features: &[],
                deps: &[],
                cfg: &[],
                script: None,
            },
        ];
        let solved = resolve_crates(&crates, Sysroot::default(), &sources, &blaze_scope::task::Serial, bump).expect("resolve_crates");

        // Multi-file crate: `doc::help` defines local `macro_rules! write!`; `main`, `doc`, and
        // `sibling` must NOT be shadowed, while `doc::help` and its child `doc::help::child` MUST be.
        let rg = solved.krate(0);
        let rg_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), rg).expect("encode rg names");
        let rg_items = blaze_scope::items_record::encode(rg, alloc).expect("encode rg items");
        let shadowed = shadowed_in_names(NamesPool(None), &rg_names, &[], bump).expect("Names analysis");

        let root_mod = rg.root;
        let doc_mod = rg.done.get(&root_mod).expect("root scope").scope.as_ref().get(Namespace::Types, "doc").expect("doc").def.key;
        let sibling_mod = rg.done.get(&root_mod).expect("root scope").scope.as_ref().get(Namespace::Types, "sibling").expect("sibling").def.key;
        let help_mod = rg.done.get(&doc_mod).expect("doc scope").scope.as_ref().get(Namespace::Types, "help").expect("help").def.key;
        let child_mod = rg.done.get(&help_mod).expect("help scope").scope.as_ref().get(Namespace::Types, "child").expect("child").def.key;

        assert!(!shadowed.test, "crate without #[test] macro shadowing must not flag shadowed.test");
        assert!(!shadowed.expr_all, "module-local macro_rules! write! must not mark the whole crate shadowed");
        assert!(shadowed.any_expr(), "module-local macro_rules! write! must record shadowed module(s)");
        assert!(!shadowed.module_expr_shadowed(root_mod), "crate root must NOT be expr-shadowed by sibling submodule");
        assert!(!shadowed.module_expr_shadowed(doc_mod), "parent module without #[macro_use] must NOT be expr-shadowed");
        assert!(!shadowed.module_expr_shadowed(sibling_mod), "unrelated sibling module must NOT be expr-shadowed");
        assert!(shadowed.module_expr_shadowed(help_mod), "defining module must be expr-shadowed");
        assert!(shadowed.module_expr_shadowed(child_mod), "child module of defining module must be expr-shadowed");

        let items_map = ShadowedItemsMap::open(&rg_items, "/", bump).expect("open rg items map");
        let mut outlines = with alloc = alloc { crate::guarded::Scratch::new() };
        with alloc = alloc {
            assert_eq!(items_map.shadowed_outlines_for_path(b"rg/main.rs", &shadowed, &mut outlines), Some(false), "main.rs must have zero shadowed outlines");
            assert!(outlines.is_empty());
            assert_eq!(items_map.shadowed_outlines_for_path(b"rg/doc/mod.rs", &shadowed, &mut outlines), Some(false), "doc/mod.rs must have zero shadowed outlines");
            assert_eq!(items_map.shadowed_outlines_for_path(b"rg/sibling.rs", &shadowed, &mut outlines), Some(false), "sibling.rs must have zero shadowed outlines");
            assert_eq!(items_map.shadowed_outlines_for_path(b"rg/doc/help.rs", &shadowed, &mut outlines), Some(true), "doc/help.rs must have shadowed outlines");
        }

        let heap = blaze_own::testing::heap();
        let help_outline = blaze_zir::file_items::outline(help_src, Edition::E2021, alloc);
        let help_bytes = help_outline.to_file_items(help_src, ContentId::of(crate::sweep::FILE_DOMAIN, help_src.as_bytes()), alloc).expect("help file_items");
        let help_view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(&help_bytes, bump)).expect("help view");
        let mut record_reads: Vec<(Name, ContentId), SharedAlloc<'_>> = Vec::new_in(heap.shared());
        let mut reads: SVec<'_, (CellId, ContentId)> = SVec::new_in(heap.shared());
        record_shadowed_definition_reads(NamesPool(None), Name::file(b"rg/doc/help.rs"), b"rg/doc/help.rs", help_view, false, true, Some(outlines.as_slice()), &mut record_reads, &mut reads).expect("Names analysis");
        assert_eq!(reads.len(), 1, "only help_fn (body_holds_items=true) in doc/help.rs must record definition_cell");

        with alloc = alloc {
            assert_eq!(items_map.shadowed_outlines_for_path(b"rg/doc/help/child.rs", &shadowed, &mut outlines), Some(true), "child.rs must have shadowed outlines");
        }
        let child_outline = blaze_zir::file_items::outline(child_src, Edition::E2021, alloc);
        let child_bytes = child_outline.to_file_items(child_src, ContentId::of(crate::sweep::FILE_DOMAIN, child_src.as_bytes()), alloc).expect("child file_items");
        let child_view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(&child_bytes, bump)).expect("child view");
        record_reads.clear();
        reads.clear();
        record_shadowed_definition_reads(NamesPool(None), Name::file(b"rg/doc/help/child.rs"), b"rg/doc/help/child.rs", child_view, false, true, Some(outlines.as_slice()), &mut record_reads, &mut reads).expect("Names analysis");
        assert_eq!(reads.len(), 1, "child_fn in descendant child.rs must record definition_cell");

        // Inline submodule inside root file: only items inside `mod shadowed_inline` record
        // `definition_cell`, while `root_fn` in the same file records none.
        let inline_krate = solved.krate(1);
        let inline_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), inline_krate).expect("encode inline names");
        let inline_items = blaze_scope::items_record::encode(inline_krate, alloc).expect("encode inline items");
        let inline_shadowed = shadowed_in_names(NamesPool(None), &inline_names, &[], bump).expect("Names analysis");
        let inline_root = inline_krate.root;
        let inline_sub = inline_krate.done.get(&inline_root).expect("inline root").scope.as_ref().get(Namespace::Types, "shadowed_inline").expect("shadowed_inline").def.key;
        assert!(!inline_shadowed.expr_all);
        assert!(!inline_shadowed.module_expr_shadowed(inline_root));
        assert!(inline_shadowed.module_expr_shadowed(inline_sub));

        let inline_map = ShadowedItemsMap::open(&inline_items, "/", bump).expect("open inline items map");
        with alloc = alloc {
            assert_eq!(inline_map.shadowed_outlines_for_path(b"inline/lib.rs", &inline_shadowed, &mut outlines), Some(true));
        }
        let inline_outline = blaze_zir::file_items::outline(inline_src, Edition::E2021, alloc);
        let inline_bytes = inline_outline.to_file_items(inline_src, ContentId::of(crate::sweep::FILE_DOMAIN, inline_src.as_bytes()), alloc).expect("inline file_items");
        let inline_view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(&inline_bytes, bump)).expect("inline view");
        record_reads.clear();
        reads.clear();
        record_shadowed_definition_reads(NamesPool(None), Name::file(b"inline/lib.rs"), b"inline/lib.rs", inline_view, false, true, Some(outlines.as_slice()), &mut record_reads, &mut reads).expect("Names analysis");
        assert_eq!(reads.len(), 1, "only inner_fn inside shadowed_inline must record definition_cell, not root_fn");
        let sig_file = crate::signature::SignatureFile::new(b"inline/lib.rs");
        let inner_item = inline_view.items().enumerate().find(|(_, e)| e.name == "inner_fn").expect("inner_fn entry");
        let expected_entry = sig_file.entry_from_chain(crate::signature::stored_chain(inline_view, blaze_surface::ItemIndex(u32::try_from(inner_item.0).expect("small"))));
        assert_eq!(record_reads[0], (expected_entry, inner_item.1.item.hash));
    }

    #[derive(Debug, PartialEq, Eq)]
    pub(crate) struct Row {
        pub(crate) name: Name,
        wave: u16,
        reads: List<(CellId, ContentId)>,
        defines: List<(Cell, ContentId)>,
        pub(crate) key: Option<Key>,
        pub(crate) wire: List<u8>,
        pub(crate) extras: List<(ContentId, List<u8>)>,
        failure: Option<(TaskFailure, Option<std::string::String>)>,
    }

    struct Capture {
        reverse: bool,
        by_finish: bool,
        rows: List<Row>,
    }
    std::thread_local! {
        static CAPTURE: RefCell<Option<Capture>> = const { RefCell::new(None) };
    }

    pub(crate) fn capture<R>(reverse: bool, by_finish: bool, run: impl FnOnce() -> R) -> (R, List<Row>) {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) { CAPTURE.with(|c| { c.borrow_mut().take(); }); }
        }
        let _reset = Reset;
        CAPTURE.with(|c| *c.borrow_mut() = Some(Capture { reverse, by_finish, rows: List::new() }));
        let value = run();
        let rows = CAPTURE.with(|c| c.borrow_mut().take().expect("the running capture").rows);
        (value, rows)
    }

    pub(super) fn reverse_delivery() -> bool {
        CAPTURE.with(|c| c.borrow().as_ref().is_some_and(|c| c.reverse))
    }

    pub(super) fn finish_order() -> bool {
        CAPTURE.with(|c| c.borrow().as_ref().is_some_and(|c| c.by_finish))
    }

    pub(super) fn merged(task: &EngineTask, made: &Result<work::Made<'_>, Failure<'_>>, done: &Done<'_>, key: Option<Key>, head: Option<&[u8]>) {
        CAPTURE.with(|slot| {
            let mut slot = slot.borrow_mut();
            let Some(capture) = slot.as_mut() else { return };
            let mut row = Row { name: done.name, wave: task.planned.phase.wave, reads: done.reads.to_vec(), defines: done.defines.to_vec(), key, wire: List::new(), extras: List::new(), failure: None };
            match made {
                Ok(record) => {
                    let payload = record.payload_bytes().expect("capture before the put");
                    row.wire.extend_from_slice(head.expect("a made record has its worker's header"));
                    row.wire.extend_from_slice(payload);
                    row.extras.extend(record.extras.records.iter().map(|(key, bytes)| (*key, bytes.to_vec())));
                    row.extras.extend(record.sidecars.iter().map(|(key, bytes)| (*key, bytes.to_vec())));
                    row.extras.sort_unstable_by_key(|(key, _)| *key);
                    row.extras.dedup_by_key(|(key, _)| *key);
                }
                Err(failure) => row.failure = Some((failure.failure, failure.words.map(str::to_owned))),
            }
            capture.rows.push(row);
        });
    }
}

fn refusal(name: Name, what: &'static str) -> Failure<'static> {
    Failure { failure: TaskFailure { name, why: Why::Refused { what, rule: RULE } }, words: None }
}

/// The outline of the checkout file at `path`: by its name, else by the path it was read at.
fn outline_of<'o, 'h>(outlined: &'o [Outlined<'h>], name: Name, path: &str) -> Option<&'o work::Record<SharedAlloc<'h>>> {
    let one = match outlined.binary_search_by(|one| one.name.cmp(&name)) {
        Ok(at) => &outlined[at],
        Err(_) => outlined.iter().find(|one| one.path.as_slice() == path.as_bytes())?,
    };
    one.made.as_ref().ok()
}

/// The Rust (surface-bearing) outline entry and record of the checkout file at `path`: by its
/// name if that record holds a `Surface`, else by its physical path (e.g. a `mod.rs` whose
/// `Name::file` was also listed as a `DATA_FILE` beside the `mod x;` slot outline).
fn surface_outlined<'o, 'h>(outlined: &'o [Outlined<'h>], name: Name, path: &str) -> Option<(&'o Outlined<'h>, &'o work::Record<SharedAlloc<'h>>)> {
    if let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&name)) {
        if let Some(one) = outlined.get(at) {
            if let Ok(record) = &one.made {
                if crate::engine_tasks::surface_of(record).is_some() {
                    return Some((one, record));
                }
            }
        }
    }
    outlined.iter().find_map(|one| {
        if one.path.as_slice() != path.as_bytes() {
            return None;
        }
        let record = one.made.as_ref().ok()?;
        crate::engine_tasks::surface_of(record).map(|_| (one, record))
    })
}

/// The Rust (surface-bearing) outline of the checkout file at `path`.
fn surface_outline_of<'o, 'h>(outlined: &'o [Outlined<'h>], name: Name, path: &str) -> Option<&'o work::Record<SharedAlloc<'h>>> {
    surface_outlined(outlined, name, path).map(|(_, record)| record)
}

/// The crates the crate at `at` reads directly: its dependencies and, for a program crate, the
/// sysroot crates (names/scope.rs `locals`: a toolchain crate is given what its row names).
/// [`edges_of`] over the crate list's rows: the same edges in the same order (the list's deps
/// are the world's, its sysroot the world's; names.rs `list_differences` holds them equal).
pub(crate) fn edges_listed<'l>(list: &'l blaze_world::crate_list::CrateList<'static>, at: usize) -> impl Iterator<Item = usize> + 'l {
    use blaze_world::crate_list::CrateGraph;
    let toolchain = list.toolchain(at);
    let sysroot = list.sysroot().into_iter().flatten().filter(move |&g| !toolchain && g != at);
    CrateGraph::deps(list, at).chain(sysroot)
}

fn edges_of<'w>(krate: &blaze_world::Crate<'w>, all: Sysroot, at: usize) -> impl Iterator<Item = usize> + 'w {
    let toolchain = matches!(krate.origin, blaze_world::Origin::Toolchain(_));
    let sysroot = all.all().into_iter().flatten()
        .map(|id| id.index()).filter(move |&g| !toolchain && g != at);
    krate.input.deps.iter().map(|&(_, g)| g).chain(sysroot)
}

#[derive(Clone, Copy)]
enum Mapped<'w> {
    /// Its exports record, checked whole lazily once on the first dependent worker thread
    /// ([`LazyExports`]): every dependent the slot serves opens the proof in O(1) and checks
    /// nothing again (rule 74). The boolean records whether the dependency's `CrateScope` row
    /// defines the [`EXPORTS`] cell.
    Lazy(&'w LazyExports<'w>, bool),
    Failed,
    Unreadable(&'w str),
}

/// Records a verification check for `krate` in tests (`tests/names_verified_once_tests.rs`).
fn record_checked_test(krate: &str) {
    #[cfg(test)]
    {
        let mut checks = CHECKED.lock();
        if !checks.krate.is_empty() && checks.krate == krate {
            checks.count += 1;
        }
    }
    #[cfg(not(test))]
    let _ = krate;
}

/// Tests: how many times the exports record of the crate a test names was checked
/// ([`checked`]; tests/names_verified_once_tests.rs).
#[cfg(test)]
pub(crate) static CHECKED: blaze_core::lock::Lock<Checks> = blaze_core::lock::Lock::new("names.checked (tests)", Checks { krate: "", count: 0 });

/// The crate a test watches and how many times its exports record was checked.
#[cfg(test)]
pub(crate) struct Checks {
    pub(crate) krate: &'static str,
    pub(crate) count: u32,
}

struct WaveInputs<'w, 'm> {
    crates: &'w [blaze_world::Crate<'w>],
    all: Sysroot,
    names: &'w [Name],
    made: &'w [(Name, Option<(Key, ContentId)>)],
    failed_out: ContentId,
    /// A single coordinator writer. Workers only read their already published slots.
    slots: &'w [OnceLock<Mapped<'m>>],
}

impl WaveInputs<'_, '_> {
    /// In world-index order, as the engine handed the old resolver its additional inputs.
    fn dependencies<'d, 'a>(&self, at: usize, task: Name, alloc: blaze_own::Alloc<'a>) -> Result<Vec<Dependency<'d>, blaze_own::Alloc<'a>>, EngineCheckError> {
        let mut deps = Vec::new_in(alloc);
        let invalid = || EngineCheckError::MissingEntry { task, table: Table::WorldCrates, key: task };
        let mut stack = Vec::from_iter_in(edges_of(self.crates.get(at).ok_or_else(invalid)?, self.all, at), alloc);
        let mut seen = Vec::from_elem_in(false, self.crates.len(), alloc);
        *seen.get_mut(at).ok_or_else(invalid)? = true;
        while let Some(g) = stack.pop() {
            if core::mem::replace(seen.get_mut(g).ok_or_else(invalid)?, true) { continue; }
            let (input, absent) = lookup(self.made, task, *self.names.get(g).ok_or_else(invalid)?, self.failed_out)?;
            deps.push(Dependency { index: g, input, absent, has_exports: false, exports: None });
            stack.extend(edges_of(self.crates.get(g).ok_or_else(invalid)?, self.all, g));
        }
        deps.sort_unstable_by_key(|dep| dep.index);
        Ok(deps)
    }
}

#[cfg(test)]
mod proc_macro_reads_tests {
    use super::{
        API_SHARD, BTreeMap, BodiesPar, Cell, CellId, CliError, ContentId, Dependency, EXPORTS,
        EngineCheckError, ExportRef, Frame, Global, Input, Key, Kind, LazyExports, LazyUncommitted,
        Locate, Name, NamesSidecars, Part, SVec, Sysroot, Tag, Vec, WHOLE, api_summary_bytes,
        cells_of, d189_body_cell, d189_effect_items_cell, dep_input_cell, diff_names_cell_masks,
        effect_items_part_name, encode_d189_sidecar, failure_reads, global, held_bodies_part_name,
        input_cell, macro_module_input, macro_module_of, read_api_summary, tree_record_part_name, work,
    };
    use blaze_world::crate_list::{HEADER_LEN, NONE, ROW, VERSION};

    fn encode_test_list<'a>() -> crate::guarded::Scratch<'a, u8> using alloc: blaze_own::Alloc<'a> {
        let mut str_heap = crate::guarded::Scratch::new();
        let mut put_str = |s: &str| -> [u8; 8] {
            let off = u32::try_from(str_heap.len()).unwrap();
            let len = u32::try_from(s.len()).unwrap();
            with alloc = alloc { str_heap.extend_from_slice(s.as_bytes()); }
            let mut out = [0u8; 8];
            out[..4].copy_from_slice(&off.to_le_bytes());
            out[4..].copy_from_slice(&len.to_le_bytes());
            out
        };
        let specs = [
            (0x11u8, "askama_macros", "askama_macros", "0.15.6", 1u8), // PROC_MACRO = 1
            (0x22u8, "askama", "askama", "0.15.6", 0u8),
        ];
        let mut rows = crate::guarded::Scratch::with_capacity(specs.len() * ROW);
        for &(key_byte, name, pkg, version, flags) in &specs {
            let start = rows.len();
            rows.extend_from_slice(&[key_byte; 32]); // key
            rows.extend_from_slice(&put_str(name)); // name
            rows.extend_from_slice(&put_str("/1/src/lib.rs")); // root
            rows.extend_from_slice(&put_str("/1/")); // shown_from
            rows.extend_from_slice(&0u32.to_le_bytes()); // deps start
            rows.extend_from_slice(&0u32.to_le_bytes()); // deps count
            rows.push(0); // Side::Target
            rows.push(flags);
            rows.extend_from_slice(&[0u8; 34]); // no script
            rows.extend_from_slice(&put_str(name)); // crate_name
            rows.extend_from_slice(&put_str(pkg)); // package
            rows.extend_from_slice(&put_str(version)); // version
            rows.extend_from_slice(&put_str("")); // bin
            rows.extend_from_slice(&put_str("")); // member dir
            rows.extend_from_slice(&[1u8, 0, 0, 0]); // ENV_PACKAGE
            for _ in 0..8 {
                rows.extend_from_slice(&put_str("")); // meta
            }
            rows.extend_from_slice(&put_str("")); // bin_exes
            assert_eq!(rows.len() - start, ROW);
        }
        let mut out = crate::guarded::Scratch::with_capacity(HEADER_LEN + rows.len() + specs.len() * 4 + str_heap.len());
        out.extend_from_slice(b"BZCL");
        out.extend_from_slice(&VERSION.to_le_bytes());
        out.extend_from_slice(&[0, 0]);
        out.extend_from_slice(&u32::try_from(specs.len()).unwrap().to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&u32::try_from(str_heap.len()).unwrap().to_le_bytes());
        for _ in 0..5 {
            out.extend_from_slice(&NONE.to_le_bytes());
        }
        for _ in 0..6 {
            out.extend_from_slice(&0u32.to_le_bytes());
        }
        out.extend_from_slice(&rows);
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&str_heap);
        out
    }

    /// Rule 21: a proc-macro crate's `CrateScope` records its `MacroModule` cell read on BOTH
    /// module success (changing with the module digest) and module failure (`ABSENT`, so a later
    /// compile success wakes `CrateScope`), and proc-macro `CrateScope` sources are distinct from
    /// non-proc-macro sources so pre-fix cached records invalidate cleanly.
    #[test]
    fn macro_module_input_and_proc_macro_source_key_cover_module_state() {
        let heap = blaze_own::testing::heap();
        let bytes = with alloc = heap.alloc() { encode_test_list() };
        let list = blaze_world::crate_list::CrateList::open(bytes.as_slice()).expect("valid test CrateList");
        let mm = Name::new(Kind::MacroModule, crate::macros::subject_of("askama_macros", "0.15.6"));
        let task = Name::new(Kind::CrateScope, ContentId([0x11; 32]));
        let failed_out = work::failed_out();

        assert_eq!(macro_module_of(&list, 0), Some(mm), "proc-macro crate maps to its MacroModule");
        assert_eq!(macro_module_of(&list, 1), None, "non-proc-macro crate has no MacroModule");

        // Non-proc-macro crate never binds a MacroModule read.
        let out_a = ContentId([0xaa; 32]);
        let out_b = ContentId([0xbb; 32]);
        let made_a = [(mm, Some((Key::default(), out_a)))];
        assert!(macro_module_input(&made_a, &list, 1, task, failed_out).expect("non-proc-macro").is_none(), "non-proc-macro crate has no MacroModule input");

        // Unmarked MacroModule refuses premature admission with EngineCheckError::Unseen.
        assert!(
            matches!(
                macro_module_input(&[], &list, 0, task, failed_out),
                Err(EngineCheckError::Unseen { task: t, read: r }) if t == task && r == mm
            ),
            "unsettled MacroModule must be refused as Unseen"
        );

        // Proc-macro crate binds its MacroModule digest; a different module digest moves the cell read.
        let (in_a, absent_a) = macro_module_input(&made_a, &list, 0, task, failed_out).expect("settled").expect("succeeded MacroModule");
        assert!(!absent_a);
        assert_eq!(input_cell(in_a, absent_a), (CellId { of: mm, cell: WHOLE }, out_a));

        let made_b = [(mm, Some((Key::default(), out_b)))];
        let (in_b, absent_b) = macro_module_input(&made_b, &list, 0, task, failed_out).expect("settled").expect("changed MacroModule");
        assert!(!absent_b);
        assert_eq!(input_cell(in_b, absent_b), (CellId { of: mm, cell: WHOLE }, out_b));
        assert_ne!(input_cell(in_a, absent_a), input_cell(in_b, absent_b), "different MacroModule digests must invalidate CrateScope");

        // Failed MacroModule binds ABSENT so a subsequent compile success wakes CrateScope.
        let made_failed = [(mm, None)];
        let (in_fail, absent_fail) = macro_module_input(&made_failed, &list, 0, task, failed_out).expect("settled").expect("failed MacroModule");
        assert!(absent_fail);
        assert_eq!(in_fail.out, failed_out);
        assert_eq!(input_cell(in_fail, absent_fail), (CellId { of: mm, cell: WHOLE }, blaze_drive::key::ABSENT));
        assert_ne!(
            input_cell(in_fail, absent_fail),
            input_cell(in_a, absent_a),
            "transitioning MacroModule from failed (ABSENT) to succeeded must wake CrateScope"
        );

        // Proc-macro `CrateScope` source key differs from non-proc-macro source key for the same crate key.
        let key = blaze_id::CrateItemKey(ContentId([0x11; 32]));
        assert_ne!(
            crate::names::crate_scope_source(key, true),
            crate::names::crate_scope_source(key, false),
            "proc-macro CrateScope source must move off pre-fix cached records"
        );

        // Failed `MacroModule` blocks `CrateScope` (`failure_reads` records `ABSENT` so recovery wakes it).
        let reads_fail = failure_reads(&[], None, None, Some((in_fail, absent_fail)), heap.shared());
        assert_eq!(reads_fail.as_slice(), &[(CellId { of: mm, cell: WHOLE }, blaze_drive::key::ABSENT)]);
    }

    #[cfg(feature = "sandbox")]
    #[test]
    fn proc_module_gate_refuses_unavailable_registered_module_without_text_fallback() {
        use super::{Why, proc_module_gate};
        use blaze_expand::ProcKind;
        use blaze_id::CrateItemKey;
        use blaze_proc_macro::module::{Exported, ModuleError, ModuleRecord};

        let heap = blaze_own::testing::heap();
        let env = crate::proc_runner::TestProcEnv::new(heap);
        let loaded = ModuleRecord {
            key: std::string::String::from("ok"),
            name: std::string::String::from("askama_macros"),
            version: std::string::String::from("0.15.6"),
            wasm_sha256: std::string::String::from("00"),
            macros: std::vec![Exported { index: 0, kind: ProcKind::Derive, name: "Template".into(), helpers: std::vec!["template".into()] }],
            decls: std::string::String::from("_DECLS"),
            dir: std::path::PathBuf::new(),
            compiled: std::path::PathBuf::new(),
        };
        let runner = env.runner(std::vec![
            (0, CrateItemKey(ContentId([1; 32])), "askama_macros", Ok(loaded)),
            (
                1,
                CrateItemKey(ContentId([2; 32])),
                "missing_macros",
                Err(ModuleError::Missing { name: "missing_macros".into(), version: "0.1.0".into(), key: "missing".into() }),
            ),
        ]);

        assert!(proc_module_gate(Some(&runner), 0, "askama_macros", heap.shared()).is_none(), "loaded module passes gate");
        assert!(proc_module_gate(Some(&runner), 9, "regular_crate", heap.shared()).is_none(), "unregistered non-proc-macro crate passes gate");
        assert!(proc_module_gate(None, 0, "askama_macros", heap.shared()).is_none(), "no runner passes gate");

        let (why, words) = proc_module_gate(Some(&runner), 1, "missing_macros", heap.shared())
            .expect("missing registered proc-macro module must be refused at gate");
        assert!(matches!(why, Why::Refused { what: "a proc-macro crate's compiled module is unavailable", .. }));
        let msg = words.expect("refusal message");
        assert!(msg.as_str().contains("missing_macros"), "refusal message must name the crate: {}", msg.as_str());
    }

    /// Pillar #4 + D189: `cells_of` emits `InterfaceCell::{ModNames, ModExports, CrateMeta}`
    /// digests alongside `NameCell` rows in sorted, deduplicated order, and `encode_d189_sidecar`
    /// persists verified `BZHB` v2 `HeldBodiesRecord`, `BZMT` v5 `TreeRecord`, and
    /// `MacroEffect`-enriched `ItemsRecord` blobs under deterministic CAS keys.
    #[test]
    fn cells_of_emits_interface_cells_and_d189_sidecar_roundtrips() {
        use blaze_scope::crate_scope::resolve_crate;
        use blaze_scope::held_bodies_record::{BodySection, HeldBodiesRecord, VerifiedHeldBodies};
        use blaze_scope::names_cells::{InterfaceCell, expand_digest};
        use blaze_scope::prepares::Prepares;
        use blaze_scope::resolve::{CrateInput, SourceTexts};
        use blaze_scope::tree_record::TreeRecord;

        struct MemTexts(&'static str);
        impl<'a> SourceTexts<'a> for MemTexts {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                (path == "/0/src/lib.rs").then_some(self.0)
            }
        }

        let src = "#![no_core]\npub fn outer() { struct Local; let _ = Local; }\npub mod sub { pub struct S; }\n";
        let frame = Frame::with_reserve(16 << 20, Tag::Nameres).expect("d189 test frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let krate_key = blaze_id::CrateItemKey(ContentId::of("d189-test-crate", b"demo"));
        let input = CrateInput {
            key: krate_key,
            name: "demo",
            root: "/0/src/lib.rs",
            shown_from: "/0/",
            edition: blaze_surface::Edition::E2021,
            features: &[],
            deps: &[],
            cfg: &[],
            implicit: blaze_unit_graph::Implicit {
                std: blaze_unit_graph::StdIs::Rust,
                prelude: blaze_unit_graph::Prelude::Rust(edition::Edition::Edition2021),
                proc_macro: false,
                entry: false,
            },
            script: None,
        };
        let prepares = Prepares::new_in(bump);
        let scope = resolve_crate(
            &input,
            &[],
            Sysroot::default(),
            &MemTexts(src),
            0,
            &BodiesPar,
            prepares,
            bump,
        )
        .expect("resolve under BlockScopes::Bodies");

        let sidecar = encode_d189_sidecar(scope.names, alloc).expect("encode D189 sidecar");
        assert!(sidecar.held_count >= 1, "outer() with block-local struct Local must be held");
        let hb_aligned = blaze_scope::resolve::aligned(&sidecar.held_bodies_bytes, bump);
        let verified_hb = VerifiedHeldBodies::check(hb_aligned).expect("valid BZHB v2");
        let hb_rec = HeldBodiesRecord::open(verified_hb);
        assert_eq!(hb_rec.len(), usize::try_from(sidecar.held_count).unwrap_or(0));
        let tree_rec = TreeRecord::read(&sidecar.tree_record_bytes, alloc).expect("valid BZMT v5");
        assert!(!tree_rec.modules.is_empty(), "tree record must contain root module");
        assert!(!sidecar.effect_items_bytes.is_empty(), "MacroEffect items record must be non-empty");

        let body_names = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), scope.names).expect("body names");
        let body_items = blaze_scope::items_record::encode(scope.names, alloc).expect("body items");
        // A Modules solve includes Local, but loses the held body that supplies its D189 row.
        let scope = resolve_crate(
            &input, &[], Sysroot::default(), &MemTexts(src), 0, &blaze_scope::task::Serial, prepares, bump,
        ).expect("resolve under BlockScopes::Modules");
        assert!(scope.names.bodies.is_empty());
        let names_bytes = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), scope.names).expect("names record");
        let items_bytes = blaze_scope::items_record::encode(scope.names, alloc).expect("items record");
        assert_ne!(names_bytes.as_slice(), body_names.as_slice(), "Local must have a block scope");
        assert_ne!(items_bytes.as_slice(), body_items.as_slice(), "Local must have an item row");
        let names_aligned = blaze_scope::resolve::aligned(&names_bytes, bump);
        let names_v = blaze_scope::names_record::Verified::check_header(names_aligned).expect("names header");
        let names_rec = blaze_scope::names_record::NamesRecord::open(names_v);
        let wholes = [
            (blaze_scope::names_cells::Section::Names, names_bytes.as_slice()),
            (blaze_scope::names_cells::Section::Items, items_bytes.as_slice()),
            (blaze_scope::names_cells::Section::Expansions, &[][..]),
        ];
        let cell_table = blaze_scope::names_cells::crate_table(scope.names, &names_bytes, &items_bytes, &wholes, bump)
            .expect("cell table");

        let heap = blaze_own::testing::heap();
        let task = Name::new(Kind::CrateScope, krate_key.0);
        let mut rec = work::Record::new_in(task, heap.shared());
        rec.out = ContentId::of("d189-test-out", b"demo");
        rec.reads.push((Name::new(Kind::Surface, Name::file(b"src/lib.rs").subject), ContentId::of("surf", b"1")));
        rec.parts.push(Part { name: held_bodies_part_name(task), locate: Locate::Source(sidecar.held_bodies_key), place: sidecar.held_count });
        rec.parts.push(Part { name: tree_record_part_name(task), locate: Locate::Source(sidecar.tree_record_key), place: 0 });
        rec.parts.push(Part { name: effect_items_part_name(task), locate: Locate::Source(sidecar.effect_items_key), place: 0 });

        let generation = Key(ContentId::of("Names test generation", b"one"));
        let other = Key(ContentId::of("Names test generation", b"two"));
        let split = global::split_names_api(&scope.record, generation, bump).expect("valid public exports");
        let mut bytes = api_summary_bytes(generation, split.summary);
        let summary = read_api_summary(generation, &bytes).expect("read matching generation");
        assert_eq!(summary, split.summary);
        let reject = |generation, bytes: &[u8]| match read_api_summary(generation, bytes) {
            Err(CliError::Text { what }) => assert_eq!(what, "invalid or mismatched Names API summary for this generation"),
            Err(error) => panic!("unexpected summary failure: {error:?}"),
            Ok(_) => panic!("accepted mismatched Names API summary"),
        };
        reject(other, &bytes);
        bytes[16] ^= 1;
        reject(generation, &bytes);
        let (defines, exports_id) = cells_of(
            task,
            &rec,
            &scope.record,
            &cell_table,
            &names_bytes,
            &items_bytes,
            Some(&sidecar),
            Some(summary.api_digest),
            heap.shared(),
            bump,
        )
        .expect("cells_of succeeds");

        assert_ne!(exports_id, summary.api_digest);
        assert!(defines.contains(&(API_SHARD, summary.api_digest)));
        assert!(defines.contains(&(EXPORTS, exports_id)));
        let mounted = global::mount_upstream_api(summary, |id| {
            assert_eq!(id, split.api.digest());
            Some(split.api.as_bytes())
        }, &frame).expect("mount public exports");
        // No Heads rows, store flush or even a prior Names answer. A dependent
        // must see the sealed generation through the live producer's sidecar.
        let overlay = blaze_engine::Overlay::new_in(
            blaze_engine::Answer::new_in(heap.shared()), blaze_engine::Gen(0),
            blaze_engine::Plant::None, heap.shared(),
        ).expect("empty overlay");
        let view = blaze_engine::View::from_overlay(&overlay);
        let input = Input { name: task, at: generation, out: rec.out };
        let live = blaze_scope::resolve::aligned(&scope.record, bump);
        for order in [[generation, other], [other, generation]] {
            let mut sidecars = NamesSidecars { pending: BTreeMap::new_in(Global), keys: Vec::new_in(&frame) };
            for key in order {
                let sealed = global::split_names_api(&scope.record, key, bump).expect("seal Names before Heads");
                assert_eq!(sealed.api.as_bytes(), split.api.as_bytes());
                assert_eq!(sealed.summary.api_digest, summary.api_digest);
                if key == generation {
                    assert_eq!(api_summary_bytes(key, sealed.summary), api_summary_bytes(key, summary));
                    assert_eq!(sealed.priv_impl.as_bytes(), split.priv_impl.as_bytes());
                } else {
                    assert_ne!(sealed.summary.priv_digest, summary.priv_digest);
                }
                assert!(sidecars.pending.insert(key, sealed).is_none());
                let current = Input { at: key, ..input };
                let (lazy, defined) = sidecars.mapped_exports(current, live, "demo", None, &view);
                assert!(defined);
                let lazy = frame.alloc(lazy);
                assert_eq!(lazy.verify().expect("dependent can read unflushed exports").key(), krate_key);
                let dep = Dependency {
                    index: 0, input: current, absent: false, has_exports: defined,
                    exports: Some(ExportRef::Lazy(lazy)),
                };
                assert_eq!(dep_input_cell(&dep, None), (CellId { of: task, cell: API_SHARD }, summary.api_digest));
            }
        }
        let lazy = frame.alloc(LazyExports::new(mounted.exports, "demo", None));
        lazy.api_digest = Some(mounted.summary.api_digest);
        let mut dep = Dependency { index: 0, input, absent: false, has_exports: true, exports: Some(ExportRef::Lazy(lazy)) };
        assert_eq!(dep_input_cell(&dep, None), (CellId { of: task, cell: API_SHARD }, summary.api_digest));
        let snapshot = frame.alloc(LazyUncommitted::new(0, mounted.exports.len(), "demo", Some(exports_id), Some(summary.api_digest)));
        dep.exports = Some(ExportRef::LazyInSnapshot(snapshot));
        assert_eq!(dep_input_cell(&dep, None), (CellId { of: task, cell: API_SHARD }, summary.api_digest));
        dep.has_exports = false;
        assert_eq!(dep_input_cell(&dep, None), input_cell(input, false));

        // Strictly sorted and unique cells.
        assert!(defines.windows(2).all(|w| w[0].0 < w[1].0), "defines must be strictly sorted and deduplicated");

        // Pillar #4 InterfaceCell::{CrateMeta, ModNames, ModExports} are emitted.
        let meta_cell = Cell(InterfaceCell::CrateMeta { krate: krate_key.prefix() }.key());
        assert!(defines.binary_search_by_key(&meta_cell, |(c, _)| *c).is_ok(), "CrateMeta cell must be emitted");
        let root_mod = names_rec.root_module();
        let mod_names_cell = Cell(InterfaceCell::ModNames { module: root_mod }.key());
        let mod_exports_cell = Cell(InterfaceCell::ModExports { module: root_mod }.key());
        assert!(defines.binary_search_by_key(&mod_names_cell, |(c, _)| *c).is_ok(), "ModNames cell must be emitted");
        assert!(defines.binary_search_by_key(&mod_exports_cell, |(c, _)| *c).is_ok(), "ModExports cell must be emitted");
        let expected_mod_names = blaze_scope::names_cells::mod_names_digest(&names_rec, root_mod).expect("mod_names_digest");
        let mut trunc = [0u8; 16];
        trunc.copy_from_slice(&expected_mod_names.0[..16]);
        let at = defines.binary_search_by_key(&mod_names_cell, |(c, _)| *c).expect("ModNames present");
        assert_eq!(defines[at].1, expand_digest(trunc));

        // D189 BodySection cells are emitted.
        let hb_cell = d189_body_cell(BodySection::HeldBodies);
        let tree_cell = d189_body_cell(BodySection::Tree);
        let fx_cell = d189_effect_items_cell();
        assert_eq!(defines[defines.binary_search_by_key(&hb_cell, |(c, _)| *c).expect("HeldBodies cell")].1, sidecar.held_bodies_digest);
        assert_eq!(defines[defines.binary_search_by_key(&tree_cell, |(c, _)| *c).expect("Tree cell")].1, sidecar.tree_record_digest);
        assert_eq!(defines[defines.binary_search_by_key(&fx_cell, |(c, _)| *c).expect("EffectItems cell")].1, sidecar.effect_items_key);

        // Listed CrateScope drive record preserves D189 part keys for engine_body_plan::d189_parts_of.
        let listed = blaze_drive::record::Listed { parts: &rec.parts, paths: &[], findings: &[] };
        let head = blaze_drive::record::write_listed_head(task, ContentId::of("src", b"1"), rec.out, &rec.reads, &listed, 0, alloc);
        let Ok(head) = head.try_as_slice() else { panic!("encode listed CrateScope record") };
        let Ok(opened) = blaze_drive::record::open(head) else { panic!("open listed CrateScope record") };
        let blaze_drive::record::Stored::Whole(whole) = opened else { panic!("expected whole drive record") };
        let parsed = crate::engine_body_plan::d189_parts_of(task, &whole).expect("d189_parts_of");
        assert_eq!(parsed.held_bodies, Key(sidecar.held_bodies_key));
        assert_eq!(parsed.held_count, sidecar.held_count);
        assert_eq!(parsed.tree_record, Key(sidecar.tree_record_key));
        assert_eq!(parsed.effect_items, Some(Key(sidecar.effect_items_key)));
    }

    #[test]
    fn diff_names_cell_masks_and_dep_module_reads_emit_bloom_masks() {
        use blaze_id::CrateItemKey;
        use blaze_scope::names_cells::{InterfaceCell, name_bloom_bits};
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_surface::{Edition, Namespace};
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct OneFile(&'static str);
        impl<'a> SourceTexts<'a> for OneFile {
            fn read(&self, _: usize, path: &str) -> Option<&'a str> {
                (path == "/0/src/lib.rs").then_some(self.0)
            }
        }

        let frame = Frame::with_reserve(8 << 20, Tag::Nameres).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let heap = blaze_own::testing::heap();
        let krate_key = CrateItemKey(ContentId::of("diff_names_cell_masks test", b"demo"));
        let make_input = || CrateInput {
            name: "demo",
            key: krate_key,
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/0/src/lib.rs",
            shown_from: "/0/",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        // Private items at the crate root normalize to `Visibility::Crate` (visible to submodules
        // and Macros 2.0 def sites, so `is_exported_vis` includes them in `ModExports`), whereas
        // private items in a submodule are `Visibility::Restricted(sub)` and excluded from `ModExports`.
        let src_v1 = "#![no_core]\npub mod sub {\n    pub fn alpha() {}\n    fn priv_one() {}\n}\n";
        let src_v2 = "#![no_core]\npub mod sub {\n    pub fn alpha() {}\n    pub fn beta() {}\n    fn priv_one() {}\n    fn priv_two() {}\n}\n";
        let s1 = resolve_crates(&[make_input()], Sysroot::default(), &OneFile(src_v1), &blaze_scope::task::Serial, bump).expect("s1");
        let s2 = resolve_crates(&[make_input()], Sysroot::default(), &OneFile(src_v2), &blaze_scope::task::Serial, bump).expect("s2");
        let n1 = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), s1.krate(0)).expect("n1");
        let n2 = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), s2.krate(0)).expect("n2");
        let root_mod = s1.krate(0).root;
        let sub_mod = s1.krate(0).done.get(&root_mod).expect("root scope").scope.as_ref().get(Namespace::Types, "sub").expect("sub").def.key;
        let task = Name::new(Kind::CrateScope, krate_key.0);

        let mut masks = SVec::new_in(heap.shared());
        diff_names_cell_masks(task, &n1, &n2, bump, &mut masks);
        let mod_names_id = CellId { of: task, cell: Cell(InterfaceCell::ModNames { module: sub_mod }.key()) };
        let mod_exports_id = CellId { of: task, cell: Cell(InterfaceCell::ModExports { module: sub_mod }.key()) };
        let names_mask = masks.iter().find(|&&(c, _)| c == mod_names_id).map(|&(_, m)| m).expect("ModNames mask");
        let exports_mask = masks.iter().find(|&&(c, _)| c == mod_exports_id).map(|&(_, m)| m).expect("ModExports mask");
        assert_eq!(
            names_mask,
            name_bloom_bits(Namespace::Values, "beta") | name_bloom_bits(Namespace::Values, "priv_two"),
            "ModNames mask must cover both added public and private values"
        );
        assert_eq!(
            exports_mask,
            name_bloom_bits(Namespace::Values, "beta"),
            "ModExports mask must cover ONLY the added public value"
        );
    }
}

#[cfg(test)]
mod kahn_names_pipeline_tests {
    use super::{Frame, Tag, build_names_dag, engine_outlines};
    use super::engine_outlines::{KahnScheduler, OutlineCacheKey, PreparseStats, PreparsedOutlines, reweight_critical_heights};

    const MS: u64 = 1_000_000;

    /// Rule 23 Wavefront-Elimination Causal Test:
    /// Chain `A(10ms) -> B(10ms)` alongside sibling `C(100ms)` at level 0 with 2 workers.
    /// Fixed topological wavefront takes `100 + 10 = 110ms` (`B` waits for `C`).
    /// Kahn forward-wake decrements `remaining_deps[B]` to 0 the exact millisecond `A` completes
    /// at `10ms`, starting `B` BEFORE `C` finishes (`B_start == 10ms < C_end == 100ms`) for total
    /// makespan `100ms`.
    #[test]
    fn kahn_forward_wake_eliminates_fixed_wavefront_barrier_makespan() {
        // Nodes: 0 = A (10ms), 1 = B (10ms, depends on A), 2 = C (100ms, independent root).
        let edges: [&[usize]; 3] = [&[], &[0], &[]];
        let durations: [u64; 3] = [10 * MS, 10 * MS, 100 * MS];
        let mut sched = KahnScheduler::new(
            3,
            |u| edges[u].iter().copied(),
            |u| durations[u] / MS,
        )
        .expect("acyclic graph");
        assert_eq!(sched.remaining_deps(0), 0);
        assert_eq!(sched.remaining_deps(1), 1);
        assert_eq!(sched.remaining_deps(2), 0);
        assert_eq!(sched.dependents_of(0), &[1]);

        let workers = 2usize;
        let mut running: std::vec::Vec<(usize, u64, u64)> = std::vec::Vec::new();
        let mut starts = [u64::MAX; 3];
        let mut ends = [0u64; 3];
        let mut now = 0u64;

        // Dispatch initial ready roots at t = 0.
        while running.len() < workers {
            let Some(u) = sched.pop_ready() else { break };
            starts[u] = now;
            running.push((u, now, now + durations[u]));
        }
        assert_eq!(running.len(), 2, "both roots A and C run immediately at t = 0");
        assert_eq!(sched.max_in_flight(), 2);

        while !running.is_empty() {
            // Advance virtual clock to the earliest completing worker (zero wavefront wait).
            let min_pos = running
                .iter()
                .enumerate()
                .min_by_key(|&(_, &(u, _, end))| (end, u))
                .expect("non-empty running")
                .0;
            let (u, start, end) = running.swap_remove(min_pos);
            now = end;
            ends[u] = end;
            let woken = sched.complete(u, start, end);
            if u == 0 {
                assert_eq!(woken, 1, "finishing A at 10ms must immediately wake dependent B");
                assert_eq!(sched.remaining_deps(1), 0);
            }
            while running.len() < workers {
                let Some(next) = sched.pop_ready() else { break };
                starts[next] = now;
                running.push((next, now, now + durations[next]));
            }
        }

        assert!(sched.is_done());
        assert_eq!(sched.completed(), 3);
        let kahn_makespan = ends.into_iter().max().unwrap_or(0);
        assert_eq!(starts[1], 10 * MS, "B must start at 10ms the instant A finishes");
        assert!(starts[1] < ends[2], "B must start strictly BEFORE slow sibling C finishes (10ms < 100ms)");
        assert_eq!(kahn_makespan, 100 * MS, "Kahn forward-wake makespan must be 100ms");

        // Planted fixed-wavefront control (Rule 23): level 0 waits for max(A=10ms, C=100ms) = 100ms
        // before starting level 1 (B=10ms), yielding 110ms > 100ms.
        let wavefront_level0_end = durations[0].max(durations[2]);
        let wavefront_makespan = wavefront_level0_end + durations[1];
        assert_eq!(wavefront_makespan, 110 * MS);
        assert!(kahn_makespan < wavefront_makespan, "Kahn forward-wake must beat fixed-wavefront barrier");

        let stats = sched.stats(PreparseStats::default());
        assert_eq!(stats.names_max_in_flight, 2);
        assert!((stats.names_avg_parallelism - 1.20).abs() < 0.01, "avg parallelism = (10+10+100)/100 = 1.20x, got {}", stats.names_avg_parallelism);
    }

    /// Critical-Path Longest-Remaining-Chain + LPT source-bytes priority test:
    /// 1. Given `core` (deep chain height 5) vs leaf `tiny` (height 1) both ready at t = 0,
    ///    `core` ALWAYS pops first.
    /// 2. Given equal-depth crates `heavy` (100 KiB) vs `light` (2 KiB) both ready at t = 0,
    ///    `heavy` ALWAYS pops first (LPT).
    #[test]
    fn kahn_critical_path_pops_deep_chain_and_heavy_lpt_first() {
        // 0: tiny (leaf, height 1)
        // 1: core -> 2: alloc -> 3: std -> 4: syn -> 5: app (deep chain height 5)
        // 6: light (leaf, 2 KiB)
        // 7: heavy (leaf, 100 KiB)
        let edges: [&[usize]; 8] = [
            &[],
            &[],
            &[1],
            &[2],
            &[3],
            &[4],
            &[],
            &[],
        ];
        let work_kib: [u64; 8] = [1, 10, 10, 10, 10, 10, 2, 100];
        let mut sched = KahnScheduler::new(
            edges.len(),
            |u| edges[u].iter().copied(),
            |u| work_kib[u],
        )
        .expect("acyclic");

        // Verify Graham/Hu critical heights & chain heights.
        let core_p = sched.priority_of(1).expect("core prio");
        let tiny_p = sched.priority_of(0).expect("tiny prio");
        assert_eq!(core_p.chain_height, 5);
        assert_eq!(tiny_p.chain_height, 1);
        assert_eq!(core_p.critical_height, 50);

        // With equal-work roots (all work = 1), deep chain `core` (height 5) pops strictly before leaf `tiny` (height 1).
        let mut unit_sched = KahnScheduler::new(edges.len(), |u| edges[u].iter().copied(), |_| 1).expect("acyclic");
        assert_eq!(unit_sched.pop_ready(), Some(1), "deep chain root core (height 5) must pop FIRST over leaves");

        // With LPT weights, `heavy` (100 KiB) > `core` (50 KiB chain) > `light` (2 KiB) > `tiny` (1 KiB).
        assert_eq!(sched.pop_ready(), Some(7), "heaviest LPT critical_height pops first");
        assert_eq!(sched.pop_ready(), Some(1), "deep chain core pops ahead of light/tiny leaves");
        assert_eq!(sched.pop_ready(), Some(6), "light (2 KiB) pops ahead of tiny (1 KiB)");
        assert_eq!(sched.pop_ready(), Some(0), "tiny (1 KiB) pops last");
        assert_eq!(sched.pop_ready(), None);

        // Verify `NamesDag` + `reweight_critical_heights` strictly ranks `core > alloc > std > syn > app`
        // and ranks heavier LPT sibling above lighter sibling at the same depth.
        let frame = Frame::with_reserve(1 << 20, Tag::Nameres).expect("dag frame");
        let dag = build_names_dag(edges.len(), |_| true, |u| edges[u].iter().copied(), |_| false, &frame).expect("dag");
        assert_eq!(dag.chain_height(1), 5);
        assert_eq!(dag.chain_height(5), 1);
        let bytes: [u64; 8] = [1024, 64 * 1024, 32 * 1024, 128 * 1024, 48 * 1024, 8 * 1024, 2 * 1024, 200 * 1024];
        let heights = reweight_critical_heights(&dag, &bytes);
        assert!(heights[1] > heights[2] && heights[2] > heights[3] && heights[3] > heights[4] && heights[4] > heights[5]);
        assert!(heights[7] > heights[6], "200 KiB sibling must outrank 2 KiB sibling");
    }

    /// Deterministic Simulation Test (Rule 43): shuffled completion orders across 64 seeds and
    /// worker widths 1..=8 over a 24-node diamond/multi-chain DAG. Verifies zero deadlocks,
    /// zero missed wakes, exact-once execution, topological soundness, and cycle refusal.
    #[test]
    fn kahn_scheduler_shuffled_completions_zero_deadlock_zero_missed_wake_dst() {
        // 24-node realistic diamond + multi-chain crate DAG (strictly acyclic: deps < u).
        let n = 24usize;
        let mut edges: std::vec::Vec<std::vec::Vec<usize>> = std::vec![std::vec::Vec::new(); n];
        // Chain 0 -> 1 -> 2 -> 3 (core -> alloc -> std -> proc_macro)
        edges[1].push(0);
        edges[2].extend_from_slice(&[0, 1]);
        edges[3].extend_from_slice(&[0, 2]);
        // Layer of mid-tier crates depending on combinations of core/alloc/std and earlier crates
        for u in 4..16 {
            edges[u].push(0);
            if u % 2 == 0 {
                edges[u].push(2);
            }
            if u >= 6 {
                edges[u].push(u - 3);
            }
            if u >= 9 {
                edges[u].push(u - 5);
            }
        }
        // Top-tier workspace crates converging from diamonds
        for u in 16..n {
            edges[u].extend_from_slice(&[0, 2, u - 4, u - 8, (u * 3) % 12]);
        }

        for seed in 0u64..64 {
            let mut rng = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(1);
            let mut next_u64 = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };
            let workers = usize::try_from((next_u64() % 8) + 1).unwrap_or(1);
            let mut sched = KahnScheduler::new(
                n,
                |u| edges[u].iter().copied(),
                |u| u64::try_from((u % 7) + 1).unwrap_or(1),
            )
            .expect("acyclic 24-node DAG");

            let mut running: std::vec::Vec<(usize, u64)> = std::vec::Vec::new();
            let mut exec_count = [0u32; 24];
            let mut finish_step = [0u64; 24];
            let mut start_step = [0u64; 24];
            let mut step = 1u64;

            loop {
                while running.len() < workers {
                    let Some(u) = sched.pop_ready() else { break };
                    assert_eq!(exec_count[u], 0, "seed {seed}: node {u} dispatched twice");
                    // Topological invariant: every dependency must already have completed.
                    for &dep in &edges[u] {
                        assert_eq!(exec_count[dep], 1, "seed {seed}: node {u} started before dep {dep} completed");
                        assert!(finish_step[dep] <= step, "seed {seed}: dep {dep} finished after {u} started");
                    }
                    start_step[u] = step;
                    running.push((u, step));
                }
                if running.is_empty() {
                    break;
                }
                // Pick an arbitrary shuffled completion from the in-flight set.
                let pick = usize::try_from(next_u64() % u64::try_from(running.len()).unwrap_or(1)).unwrap_or(0);
                let (done_u, began) = running.swap_remove(pick);
                step = step.saturating_add(1);
                exec_count[done_u] = exec_count[done_u].saturating_add(1);
                finish_step[done_u] = step;
                let _ = sched.complete(done_u, began * MS, step * MS);
            }

            assert!(sched.is_done(), "seed {seed}: scheduler deadlocked ({}/{n} completed)", sched.completed());
            assert_eq!(sched.in_flight(), 0);
            assert_eq!(sched.ready_len(), 0);
            for u in 0..n {
                assert_eq!(exec_count[u], 1, "seed {seed}: node {u} must execute exactly once");
                assert_eq!(sched.remaining_deps(u), 0, "seed {seed}: node {u} must have 0 remaining deps");
                assert!(start_step[u] < finish_step[u]);
            }
        }

        // Cycle refusal including 1-node self-loops (Rule 18).
        let self_loop: [&[usize]; 1] = [&[0]];
        assert!(matches!(KahnScheduler::new(1, |u| self_loop[u].iter().copied(), |_| 1), Err(0)));
        let cyclic: [&[usize]; 3] = [&[2], &[0], &[1]];
        assert!(KahnScheduler::new(3, |u| cyclic[u].iter().copied(), |_| 1).is_err());
    }

    /// Wave-0 `PreparsedOutlines` causal cache-hit test (Rule 21 + Rule 23):
    /// verifies content-addressed hits > 0, zero cross-edition / cross-extension aliasing,
    /// and profile metric formatting (`names_parallel_preparse_ms`, `names_max_in_flight`,
    /// `names_avg_parallelism`).
    #[test]
    fn preparsed_outlines_cache_serves_warm_hits_and_keys_by_content_edition_extensions() {
        let heap = blaze_own::testing::heap();
        let frame = Frame::with_reserve(4 << 20, Tag::Nameres).expect("outline test frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let cache = PreparsedOutlines::new(heap.shared());

        let src_a = "pub fn alpha(x: u32) -> u32 { x + 1 }\npub struct S;\n";
        let src_b = "pub fn beta() {}\n";
        let k_a_2021 = OutlineCacheKey::of(src_a, blaze_surface::Edition::E2021, blaze_zir::Extensions::NONE);
        let k_a_2024 = OutlineCacheKey::of(src_a, blaze_surface::Edition::E2024, blaze_zir::Extensions::NONE);
        let k_a_ext = OutlineCacheKey::of(src_a, blaze_surface::Edition::E2021, blaze_zir::Extensions::ALL_BLAZE);
        let k_b_2021 = OutlineCacheKey::of(src_b, blaze_surface::Edition::E2021, blaze_zir::Extensions::NONE);
        assert_ne!(k_a_2021, k_a_2024, "edition must be part of outline cache key");
        assert_ne!(k_a_2021, k_a_ext, "extensions must be part of outline cache key");
        assert_ne!(k_a_2021, k_b_2021, "source digest must be part of outline cache key");

        // Pre-populate `src_a` under E2021/NONE.
        let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(
            src_a,
            blaze_surface::Edition::E2021,
            blaze_zir::Extensions::NONE,
            heap.shared(),
        );
        cache.insert_key(k_a_2021, parsed);

        // Warm lookup hits with identical item count; mismatched edition misses cleanly.
        let hit = cache
            .get_into(src_a, blaze_surface::Edition::E2021, blaze_zir::Extensions::NONE, alloc)
            .expect("preparsed outline must hit cache");
        assert_eq!(hit.items().len(), 2, "alpha + S items preserved identically");
        assert!(
            cache.get_into(src_a, blaze_surface::Edition::E2024, blaze_zir::Extensions::NONE, alloc).is_none(),
            "different edition must miss cache"
        );
        let stats = cache.stats();
        assert_eq!(stats.hits, 1, "causal hit counter must increment");
        assert_eq!(stats.misses, 1, "causal miss counter must increment");

        let mut pstats = engine_outlines::NamesParallelStats::default();
        pstats.apply_preparse(PreparseStats {
            preparsed_files: 120,
            preparsed_bytes: 512_000,
            preparse_ns: 15 * MS,
            hits: 118,
            misses: 2,
        });
        pstats.note_in_flight(16);
        // Verify start_ns == 0 is preserved even when a later task starts at > 0.
        pstats.record_task(0, 100 * MS);
        pstats.record_task(10 * MS, 20 * MS);
        assert_eq!(pstats.min_start_ns, 0, "start_ns == 0 must not be overwritten by later tasks");
        assert!((pstats.names_avg_parallelism - 1.10).abs() < 0.01, "expected (100+10)/100 = 1.10x, got {}", pstats.names_avg_parallelism);
        let mut line = std::string::String::new();
        pstats.write_profile_line(&mut line);
        assert!(line.contains("names_parallel_preparse_ms=15"), "{line}");
        assert!(line.contains("names_max_in_flight=16"), "{line}");
        assert!(line.contains("names_avg_parallelism=1.10x"), "{line}");
    }
}
