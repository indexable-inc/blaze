//! Code-only replacements against a persisted executable layout. Fixed plans
//! borrow the table and own only the writes and changed rows. Overflow plans
//! additionally own a working copy for hole allocation and GOT redirection.

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol};
use blaze_ids::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_tier::record::RelocKind;

use crate::par::usize_to_u64;
use crate::layout::{
    FreeHole, PatchWrites, apply_patch_writes, RelocationSites, SlotTableView, compute_record_abi_hash, emit_function, emit_got_stub,
    fill_traps, hash_fn_code, hash_raw_record, hash_record_relro, hash_record_unwind,
};
use crate::{
    DeltaRefusal, ExportError, ExportRunner, IncrementalPatchResult, PatchBatch, PatchCommitState,
    PatchSkipReason, PatchSpan, Platform, RecordView, SlotTable, elf, macho, sign,
};

use DeltaRefusal as Refusal;
use IncrementalPatchResult::{Patched, RequiresFullLink};

/// Low 36 bits of a Mach-O chained rebase pointer encode the image-relative target.
const TARGET_MASK: u64 = 0x000F_FFFF_FFFF;

/// One function replacement paired with its expected 32-byte ABI signature digest.
#[derive(Clone, Copy)]
pub struct PatchEdit<'r> {
    pub symbol: Symbol,
    pub record: RecordView<'r>,
    pub abi_hash: [u8; 32],
}

impl<'r> PatchEdit<'r> {
    /// Builds a [`PatchEdit`] whose `abi_hash` is computed from `(symbol, record)` via
    /// [`compute_record_abi_hash`].
    pub fn from_record(symbol: Symbol, record: RecordView<'r>) -> Self {
        Self { symbol, record, abi_hash: compute_record_abi_hash(symbol, record, None) }
    }
}

/// Symbol-order interval in the concatenation of the current records' relocations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelocSpan {
    pub first: u32,
    pub count: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotRecord {
    pub symbol_hash: [u8; 32],
    pub file_offset: u64,
    pub vaddr: u64,
    pub slot_capacity: u32,
    pub code_len: u32,
    pub reloc_span: RelocSpan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeSignatureLayout {
    pub signature_offset: u64,
    pub signature_len: u64,
    pub code_limit: u64,
    pub hash_table_offset: u64,
    pub code_slots: u32,
    pub page_shift: u8,
    pub hash_size: u8,
}

/// Borrow the validated rows directly. No second index or serialization format.
#[derive(Clone, Copy, Debug)]
pub struct SlotDirectory<'a> {
    table: &'a SlotTable<'a>,
}

impl<'a> SlotDirectory<'a> {
    pub fn new(table: &'a SlotTable<'a>) -> Result<Self, RelinkRequired> {
        if table.platform().is_windows() {
            return Err(RelinkRequired::UnsupportedPlatform);
        }
        if !table.has_full_meta() || table.image_len() == 0
            || table.reloc_first(table.slots().len()).is_none()
            || table.text_at.checked_add(table.text_len).map_or(true, |end| {
                end > table.image_len() || table.image_base_vaddr().checked_add(end).is_none()
            })
        {
            return Err(RelinkRequired::IncompleteDirectory);
        }
        Ok(Self { table })
    }

    pub fn lookup(&self, symbol: Symbol) -> Option<SlotRecord> {
        let idx = self.table.slot_index(symbol)?;
        self.record(idx, self.table.reloc_first(idx)?)
    }

    pub fn lookup_hash(&self, hash: [u8; 32]) -> Option<SlotRecord> {
        self.lookup(Symbol(hash))
    }

    fn record(&self, idx: usize, first: u32) -> Option<SlotRecord> {
        let slot = self.table.slots().get(idx)?;
        Some(SlotRecord {
            symbol_hash: slot.symbol.0,
            file_offset: slot.at,
            vaddr: self.table.image_base_vaddr().checked_add(slot.at)?,
            slot_capacity: u32::try_from(slot.slot_cap).ok()?,
            code_len: u32::try_from(slot.code_len).ok()?,
            reloc_span: RelocSpan {
                first,
                count: self.table.slot_meta(idx)?.reloc_count,
            },
        })
    }

    /// One linear pass, in symbol order. Only random lookup needs a prefix query.
    pub fn iter(&self) -> impl Iterator<Item = SlotRecord> + '_ {
        let mut first = 0u32;
        // Full metadata bounds slot widths, and new checked the final relocation prefix.
        (0..self.table.slots().len()).map_while(move |i| {
            let slot = self.record(i, first)?;
            first = first.checked_add(slot.reloc_span.count)?;
            Some(slot)
        })
    }

    pub fn code_signature(&self, image: &[u8]) -> Result<Option<CodeSignatureLayout>, RelinkRequired> {
        inspect_image(image, self.table, true).map_err(RelinkRequired::from)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelinkRequired {
    SlotOverflow { symbol: Symbol, need: u64, have: u64 },
    UnknownSymbol { symbol: Symbol },
    NewExternalSymbol { symbol: Symbol },
    GotEntryRequired { symbol: Symbol },
    UnsupportedReloc,
    RelocationOutOfRange { error: ExportError },
    UnalignedCode { symbol: Symbol, len: u64 },
    AbiMismatch { symbol: Symbol },
    ArchitectureMismatch,
    UnsupportedPlatform,
    UnwindChanged { symbol: Symbol },
    RelroNotSupported { symbol: Symbol },
    SharedFoldedSlot { symbol: Symbol },
    InteriorReference { symbol: Symbol },
    DuplicateEdit { symbol: Symbol },
    ImageMismatch,
    InvalidCodeSignature,
    PatchInProgress,
    DataLayoutChanged,
    TlsLayoutChanged,
    IncompleteDirectory,
    InvalidPatchOp,
    PatchRefused(DeltaRefusal),
    PatchWrite(ExportError),
}

impl From<Refusal> for RelinkRequired {
    fn from(reason: Refusal) -> Self {
        match reason {
            Refusal::SlotOverflow { symbol, need, have } => Self::SlotOverflow { symbol, need, have },
            Refusal::FunctionNotInSlots { symbol } => Self::UnknownSymbol { symbol },
            Refusal::ImportsChanged { symbol } => Self::NewExternalSymbol { symbol },
            Refusal::AbiMismatch { symbol, .. } => Self::AbiMismatch { symbol },
            Refusal::FoldedSlotShared { symbol } => Self::SharedFoldedSlot { symbol },
            Refusal::UnwindChanged { symbol } => Self::UnwindChanged { symbol },
            Refusal::RelroNotSupported { symbol } => Self::RelroNotSupported { symbol },
            Refusal::UnresolvedPosition { .. } | Refusal::RelocLayoutChanged { .. } => Self::UnsupportedReloc,
            Refusal::MachoPatchRefused(PatchSkipReason::SignatureMissing) => Self::InvalidCodeSignature,
            Refusal::ImageMismatch => Self::ImageMismatch,
            Refusal::Relocation { error, .. } => {
                if error.relocation_range().is_some() {
                    Self::RelocationOutOfRange { error }
                } else {
                    Self::PatchRefused(reason)
                }
            }
            Refusal::MachoPatchRefused(_) | Refusal::Integer { .. } | Refusal::GotStub { .. } => Self::PatchRefused(reason),
            Refusal::PatchInProgress => Self::PatchInProgress,
            Refusal::DataLayoutChanged { .. } => Self::DataLayoutChanged,
            Refusal::TlsLayoutChanged { .. } => Self::TlsLayoutChanged,
        }
    }
}

impl core::fmt::Display for RelinkRequired {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::SlotOverflow { symbol, need, have } => write!(f, "{symbol} needs {need} bytes in a {have}-byte slot"),
            Self::UnknownSymbol { symbol } => write!(f, "no function slot for {symbol}"),
            Self::NewExternalSymbol { symbol } => write!(f, "new or stronger import of {symbol}"),
            Self::GotEntryRequired { symbol } => write!(f, "missing GOT entry or call stub for {symbol}"),
            Self::UnsupportedReloc => f.write_str("unsupported relocation or unresolved position"),
            Self::RelocationOutOfRange { error } => write!(f, "relocation target out of range: {error}"),
            Self::UnalignedCode { symbol, len } => write!(f, "invalid code alignment for {symbol} ({len} bytes)"),
            Self::AbiMismatch { symbol } => write!(f, "ABI mismatch for {symbol}"),
            Self::ArchitectureMismatch => f.write_str("record and image architectures differ"),
            Self::UnsupportedPlatform => f.write_str("unsupported executable platform"),
            Self::UnwindChanged { symbol } => write!(f, "unwind coverage changed for {symbol}"),
            Self::RelroNotSupported { symbol } => write!(f, "cannot patch relro for {symbol}"),
            Self::SharedFoldedSlot { symbol } => write!(f, "{symbol} shares a folded slot"),
            Self::InteriorReference { symbol } => write!(f, "reference into the body of {symbol}"),
            Self::DuplicateEdit { symbol } => write!(f, "duplicate edit of {symbol}"),
            Self::ImageMismatch => f.write_str("image or slot state differs from the baseline"),
            Self::InvalidCodeSignature => f.write_str("invalid Mach-O code signature"),
            Self::PatchInProgress => f.write_str("a previous patch is uncommitted"),
            Self::DataLayoutChanged => f.write_str("missing data target"),
            Self::TlsLayoutChanged => f.write_str("missing TLS index"),
            Self::IncompleteDirectory => f.write_str("incomplete or unrepresentable slot metadata"),
            Self::InvalidPatchOp => f.write_str("invalid patch range or generation"),
            Self::PatchRefused(reason) => write!(f, "{reason}"),
            Self::PatchWrite(error) => write!(f, "cannot apply patch writes: {error}"),
        }
    }
}

impl core::error::Error for RelinkRequired {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::PatchRefused(reason) = self {
            Some(reason)
        } else if let Self::RelocationOutOfRange { error } | Self::PatchWrite(error) = self {
            Some(error)
        } else {
            None
        }
    }
}

impl blaze_text::Show for RelinkRequired {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        blaze_text::PutDisplay::put_display(out, self);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotUpdate {
    pub symbol_hash: [u8; 32],
    pub new_code_len: u32,
    pub new_code_digest: [u8; 32],
    pub new_reloc_count: u32,
    record_digest: [u8; 32],
    previous_digest: [u8; 32],
    previous_record: [u8; 32],
    at: u64,
    capacity: u64,
    abi_hash: [u8; 32],
}

// The legacy batch takes ownership of just the writes. Keep the independently
// released fixed-slot sidecar guarded even when the plan is partially moved.
type SlotUpdates<'a> = LinearGuard<(Vec<SlotUpdate>, Alloc<'a>), fn((Vec<SlotUpdate>, Alloc<'a>))>;

fn release_updates(#[blaze::consumes] owned: (Vec<SlotUpdate>, Alloc<'_>)) {
    let (rows, alloc) = owned;
    rows.drop_with(alloc);
}

/// Exact file writes and the corresponding sparse sidecar transaction.
pub struct InPlacePatchOps<'a> {
    writes: PatchWrites<'a>,
    updates: SlotUpdates<'a>,
    identity: [u8; 16],
    platform: Platform,
    text_at: u64,
    text_len: u64,
    signature: Option<CodeSignatureLayout>,
    baseline: [u8; 32],
    image_len: u64,
    generation: u64,
    rehashed_pages: usize,
    next_generation: u64,
}

impl core::fmt::Debug for InPlacePatchOps<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("InPlacePatchOps")
            .field("writes", &self.write_count())
            .field("bytes", &self.total_bytes())
            .field("patched_functions", &self.patched_functions())
            .field("rehashed_pages", &self.rehashed_pages)
            .field("next_generation", &self.next_generation)
            .finish()
    }
}

impl InPlacePatchOps<'_> {
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (u64, &[u8])> + '_ {
        self.writes.iter()
    }

    pub fn write_count(&self) -> usize { self.writes.spans().len() }
    pub fn total_bytes(&self) -> usize { self.writes.bytes().len() }
    pub fn rehashed_pages(&self) -> usize { self.rehashed_pages }
    pub fn patched_functions(&self) -> usize { self.slot_updates().len() }
    pub fn next_generation(&self) -> u64 { self.next_generation }
    pub fn slot_updates(&self) -> &[SlotUpdate] { self.updates.0.as_slice() }

    /// Recheck the inputs used to compute the writes before mutating any byte.
    pub fn apply_to_slice(&self, image: &mut [u8]) -> Result<(), RelinkRequired> {
        if usize_to_u64(image.len()) != self.image_len {
            return Err(RelinkRequired::InvalidPatchOp);
        }
        if !self.slot_updates().is_empty() {
            let signature = inspect_layout(image, self.platform, self.identity, self.text_at, self.text_len, true)?;
            if signature != self.signature || self.baseline_digest(image) != Some(self.baseline) {
                return Err(RelinkRequired::ImageMismatch);
            }
        }
        apply_patch_writes(image, &self.writes, self.image_len).map_err(RelinkRequired::PatchWrite)
    }

    // Hash only the destinations. On Mach-O each hash write also depends on
    // the unchanged bytes of its page, including edits of neighboring slots.
    fn baseline_digest(&self, image: &[u8]) -> Option<[u8; 32]> {
        let mut hash = Hasher::new("blaze-export patch baseline 1");
        let spans = self.writes.spans();
        if let Some(sig) = self.signature {
            let limit = usize::try_from(sig.code_limit).ok()?;
            for span in spans.get(spans.len().checked_sub(self.rehashed_pages)?..)? {
                let index = span.file_offset.checked_sub(sig.hash_table_offset)? / usize_to_u64(sign::HASH);
                let start = usize::try_from(index).ok()?.checked_mul(sign::PAGE)?;
                let page = image.get(start..start.saturating_add(sign::PAGE).min(limit))?;
                let stored = image.get(span.ranges()?.0)?;
                if stored != sign::page_digest(page).as_slice() {
                    return None;
                }
                hash.update(stored);
            }
        } else {
            for span in spans {
                hash.update(image.get(span.ranges()?.0)?);
            }
        }
        Some(hash.finish().0)
    }

    /// Check the entire transaction before changing any slot. Generation and old
    /// digests reject stale plans, including competing edits of the same baseline.
    pub fn apply_slot_updates(&self, table: &mut SlotTable<'_>) -> Result<(), RelinkRequired> {
        if table.commit_state() != PatchCommitState::Clean {
            return Err(RelinkRequired::PatchInProgress);
        }
        if table.binary_uuid() != self.identity || table.image_len() != self.image_len
            || table.platform() != self.platform || table.text_at != self.text_at || table.text_len != self.text_len
            || table.generation() != self.generation || !table.has_full_meta()
        {
            return Err(RelinkRequired::ImageMismatch);
        }
        for update in self.slot_updates() {
            let idx = table.slot_index(Symbol(update.symbol_hash)).ok_or(RelinkRequired::IncompleteDirectory)?;
            let slot = table.slots().get(idx).ok_or(RelinkRequired::IncompleteDirectory)?;
            let meta = table.slot_meta(idx).ok_or(RelinkRequired::IncompleteDirectory)?;
            if slot.at != update.at || slot.slot_cap != update.capacity
                || meta.record_digest != update.previous_record || meta.has_interior_incoming
                || slot.shared_slot || slot.folded
                || slot.code_digest != update.previous_digest || slot.abi_hash != update.abi_hash
            {
                return Err(RelinkRequired::ImageMismatch);
            }
        }
        if !self.slot_updates().is_empty() && !table.bump_generation() {
            return Err(RelinkRequired::InvalidPatchOp);
        }
        for update in self.slot_updates() {
            let idx = table.slot_index(Symbol(update.symbol_hash)).ok_or(RelinkRequired::IncompleteDirectory)?;
            table.update_slot(idx, u64::from(update.new_code_len), update.new_code_digest,
                update.record_digest, update.new_reloc_count);
        }
        Ok(())
    }
}

/// Plan full-slot writes and, on Mach-O, one SHA-256 write per affected page.
/// Apply the writes to the same baseline before committing the sidecar updates.
pub fn plan_inplace_patch<'a>(
    image: &[u8], dir: &SlotDirectory<'_>, edits: &[PatchEdit<'_>], alloc: Alloc<'a>,
) -> Result<InPlacePatchOps<'a>, RelinkRequired> {
    plan_inplace_patch_par(image, dir, edits, alloc, &crate::SequentialExportRunner)
}

/// Parallel version of [`plan_inplace_patch`]. Output order is independent of the runner.
pub fn plan_inplace_patch_par<'a, R: ExportRunner>(
    image: &[u8], dir: &SlotDirectory<'_>, edits: &[PatchEdit<'_>], alloc: Alloc<'a>, runner: &R,
) -> Result<InPlacePatchOps<'a>, RelinkRequired> {
    let result = with alloc = alloc { plan(image, dir.table, edits, PlacementPolicy::FixedSlots, runner) };
    result.map(|plan| plan.ops).map_err(|failure| match failure {
        PlanError::Refused(reason) => reason.fixed,
        PlanError::Export(error) => RelinkRequired::PatchWrite(error),
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PlacementPolicy {
    FixedSlots,
    AllowOverflow,
    ActivateGot,
}

// Keep the legacy refusal (including ABI digests and data targets) intact while
// distinguishing the finer fixed-slot errors at their point of detection.
#[derive(Clone, Copy)]
struct Failure {
    legacy: Refusal,
    fixed: RelinkRequired,
}

impl From<Refusal> for Failure {
    fn from(legacy: Refusal) -> Self {
        Self { legacy, fixed: legacy.into() }
    }
}

impl Failure {
    fn relocation(symbol: Symbol, fixed: RelinkRequired) -> Self {
        Self { legacy: Refusal::RelocLayoutChanged { symbol }, fixed }
    }
}

// A worker failure aborts the export. Only a layout refusal permits a full relink.
enum PlanError {
    Refused(Failure),
    Export(ExportError),
}

impl From<Refusal> for PlanError {
    fn from(reason: Refusal) -> Self {
        Self::Refused(reason.into())
    }
}

impl From<Failure> for PlanError {
    fn from(reason: Failure) -> Self {
        Self::Refused(reason)
    }
}

impl From<ExportError> for PlanError {
    fn from(error: ExportError) -> Self {
        Self::Export(error)
    }
}

struct Planned<'a> {
    ops: InPlacePatchOps<'a>,
    updated: Option<SlotTable<'a>>,
    link_times: crate::ExportLinkTimes,
    relocated: usize,
}

pub(crate) fn image_range(image: &[u8], at: u64, len: u64) -> Option<&[u8]> {
    let start = usize::try_from(at).ok()?;
    let end = usize::try_from(at.checked_add(len)?).ok()?;
    image.get(start..end)
}

fn append_span<'b>(
    batch: &'b mut PatchWrites<'_>,
    at: u64,
    len: u64,
    limit: usize,
    alloc: Alloc<'_>,
) -> Result<&'b mut [u8], PlanError> {
    let (spans, bytes) = batch.buffers_mut();
    let start = bytes.len();
    let data_offset = u32::try_from(start)
        .map_err(|error| Refusal::Integer { what: "patch data offset", error })?;
    let data_len = u32::try_from(len)
        .map_err(|error| Refusal::Integer { what: "patch data length", error })?;
    let end = data_offset.checked_add(data_len).ok_or(Refusal::ImageMismatch)?;
    // Disjoint writes can never consume more bytes than the image. Bound
    // aggregate growth even before the final overlap check.
    if len == 0 || u64::from(end) > usize_to_u64(limit)
        || at.checked_add(len).map_or(true, |end| end > usize_to_u64(limit))
    {
        return Err(Refusal::ImageMismatch.into());
    }
    let end = usize::try_from(end)
        .map_err(|error| Refusal::Integer { what: "patch data end", error })?;
    with alloc = alloc {
        bytes.try_resize(end, 0).map_err(|cause| ExportError::Allocation { what: "patch data", cause })?;
        spans.try_push(PatchSpan { file_offset: at, data_offset, data_len })
            .map_err(|err| ExportError::Allocation { what: "patch spans", cause: err.why })?;
    }
    bytes.as_mut_slice().get_mut(start..end).ok_or(PlanError::from(Refusal::ImageMismatch))
}

fn sort_spans(batch: &mut PatchWrites<'_>) -> Result<(), Refusal> {
    let (spans, _) = batch.buffers_mut();
    spans.sort_unstable_by_key(|span| span.file_offset);
    if spans.iter().zip(spans.iter().skip(1)).any(|(a, b)| {
        a.file_offset.checked_add(u64::from(a.data_len)).map_or(true, |end| end > b.file_offset)
    }) {
        return Err(Refusal::ImageMismatch);
    }
    Ok(())
}

/// Plans disjoint patches while retaining each function's canonical entry and the image identity.
pub fn plan_records_par_incremental_patch<'a, R: ExportRunner>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[(Symbol, RecordView<'_>)],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<IncrementalPatchResult<'a>, ExportError> {
    with alloc = alloc {
        let mut edits = LinearGuard::new(Vec::try_with_capacity(changed.len())
            .map_err(|cause| ExportError::Allocation { what: "patch rows", cause })?, move |v| v.drop_with(alloc));
        for &(symbol, record) in changed {
            edits.push(PatchEdit::from_record(symbol, record));
        }
        plan_records_par_incremental_patch_checked(prev_binary, prev_slots, edits.as_slice(), alloc, runner)
    }
}

/// Plans disjoint patches with explicit per-symbol `abi_hash` verification against `prev_slots`.
pub fn plan_records_par_incremental_patch_checked<'a, R: ExportRunner>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[PatchEdit<'_>],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<IncrementalPatchResult<'a>, ExportError> {
    legacy_plan(prev_binary, prev_slots, changed, PlacementPolicy::AllowOverflow, alloc, runner)
}

/// Plans a minimal patch that promotes any in-slot (`at == home_at`) edited functions onto
/// overflow-relocated GOT trampolines so subsequent `BZOV01` startup overlays redirect every
/// caller purely in memory without touching the executable on disk again.
pub fn plan_records_par_activate_got_stubs<'a, R: ExportRunner>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[PatchEdit<'_>],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<IncrementalPatchResult<'a>, ExportError> {
    legacy_plan(prev_binary, prev_slots, changed, PlacementPolicy::ActivateGot, alloc, runner)
}

fn legacy_plan<'a, R: ExportRunner>(
    image: &[u8],
    previous: &SlotTable<'_>,
    changed: &[PatchEdit<'_>],
    policy: PlacementPolicy,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<IncrementalPatchResult<'a>, ExportError> {
    let result = with alloc = alloc { plan(image, previous, changed, policy, runner) };
    Ok(match result {
        Ok(plan) => Patched(PatchBatch {
            updated_slots: plan.updated.ok_or(ExportError::IncompleteWorker { what: "incremental slots" })?,
            writes: plan.ops.writes,
            patched_atoms: changed.len(),
            relocated_atoms: plan.relocated,
            rehashed_pages: plan.ops.rehashed_pages,
            link_times: plan.link_times,
        }),
        Err(PlanError::Refused(reason)) => RequiresFullLink(reason.legacy),
        Err(PlanError::Export(error)) => return Err(error),
    })
}

fn inspect_image(
    image: &[u8], previous: &SlotTable<'_>, fixed: bool,
) -> Result<Option<CodeSignatureLayout>, Refusal> {
    if previous.commit_state() == PatchCommitState::InProgress {
        return Err(Refusal::PatchInProgress);
    }
    if image.is_empty() || (previous.image_len() != 0 && previous.image_len() != usize_to_u64(image.len())) {
        return Err(Refusal::ImageMismatch);
    }
    inspect_layout(image, previous.platform(), previous.binary_uuid(), previous.text_at, previous.text_len, fixed)
}

fn inspect_layout(
    image: &[u8], platform: Platform, identity: [u8; 16], text_at: u64, text_len: u64, fixed: bool,
) -> Result<Option<CodeSignatureLayout>, Refusal> {
    if platform.is_windows() {
        return Err(Refusal::ImageMismatch);
    }
    if platform == Platform::MacosArm64 {
        let parsed = macho::inspect_macho_for_patch(image, text_at, text_len)
            .map_err(Refusal::MachoPatchRefused)?;
        if parsed.uuid_off.and_then(|at| image.get(at..)?.get(..16)) != Some(identity.as_slice()) {
            return Err(Refusal::ImageMismatch);
        }
        if parsed.page_bytes != sign::PAGE {
            return Err(Refusal::MachoPatchRefused(PatchSkipReason::SignatureMissing));
        }
        Ok(Some(CodeSignatureLayout {
            signature_offset: usize_to_u64(parsed.code_limit),
            signature_len: usize_to_u64(image.len().checked_sub(parsed.code_limit).ok_or(Refusal::ImageMismatch)?),
            code_limit: usize_to_u64(parsed.code_limit),
            hash_table_offset: usize_to_u64(parsed.hash_table_off),
            code_slots: u32::try_from(parsed.n_code_slots)
                .map_err(|error| Refusal::Integer { what: "code signature slot count", error })?,
            page_shift: sign::PAGE_SHIFT,
            hash_size: u8::try_from(sign::HASH)
                .map_err(|error| Refusal::Integer { what: "signature hash size", error })?,
        }))
    } else {
        if !elf::matches_patch_image(image, elf::ElfArch::of_platform(platform), identity) {
            return Err(Refusal::ImageMismatch);
        }
        if fixed && !elf::patch_text_matches(image, text_at, text_len) {
            return Err(Refusal::ImageMismatch);
        }
        Ok(None)
    }
}

// Stable original addresses index both existing holes and slots which may
// retire later in symbol order. Subtree maxima support address-first fit
// and nearest live neighbors without shifting the free list per edit.
struct BatchHoles<'a> {
    rows: &'a mut [(u64, FreeHole)],
    max: &'a mut [u64],
}

impl BatchHoles<'_> {
    fn refresh(max: &mut [u64], node: usize) -> Option<()> {
        let left = node.checked_mul(2)?;
        let cap = (*max.get(left)?).max(*max.get(left.checked_add(1)?)?);
        *max.get_mut(node)? = cap;
        Some(())
    }

    fn update(&mut self, idx: usize, hole: FreeHole) -> Option<()> {
        self.rows.get_mut(idx)?.1 = hole;
        let mut node = (self.max.len() / 2).checked_add(idx)?;
        *self.max.get_mut(node)? = hole.cap;
        while node > 1 {
            node /= 2;
            Self::refresh(self.max, node)?;
        }
        Some(())
    }

    fn descend(&self, mut node: usize, cap: u64, rightmost: bool) -> Option<usize> {
        let leaves = self.max.len() / 2;
        while node < leaves {
            node = 2 * node + usize::from(rightmost);
            if *self.max.get(node)? < cap {
                node ^= 1;
            }
        }
        node.checked_sub(leaves)
    }

    fn neighbor(&self, idx: usize, left: bool) -> Option<Option<usize>> {
        let mut node = (self.max.len() / 2).checked_add(idx)?;
        while node > 1 {
            if (node % 2 == 1) == left && *self.max.get(node ^ 1)? != 0 {
                return self.descend(node ^ 1, 1, left).map(Some);
            }
            node /= 2;
        }
        Some(None)
    }

    fn retire(&mut self, mut at: u64, cap: u64) -> Option<()> {
        let idx = self.rows.binary_search_by_key(&at, |row| row.0).ok()?;
        let mut end = at.checked_add(cap)?;
        if self.rows.get(idx)?.1.cap != 0 || cap == 0 || (at | cap) % 16 != 0 {
            return None;
        }
        if let Some(i) = self.neighbor(idx, true)? {
            let hole = self.rows.get(i)?.1;
            let before = hole.at.checked_add(hole.cap)?;
            if before > at {
                return None;
            }
            if before == at {
                at = hole.at;
                self.update(i, FreeHole { at, cap: 0 })?;
            }
        }
        if let Some(i) = self.neighbor(idx, false)? {
            let hole = self.rows.get(i)?.1;
            if hole.at < end {
                return None;
            }
            if hole.at == end {
                end = end.checked_add(hole.cap)?;
                self.update(i, FreeHole { at: end, cap: 0 })?;
            }
        }
        self.update(idx, FreeHole { at, cap: end.checked_sub(at)? })
    }

    fn take(&mut self, cap: u64) -> Result<Option<(u64, u64)>, Refusal> {
        if *self.max.get(1).ok_or(Refusal::ImageMismatch)? < cap {
            return Ok(None);
        }
        let idx = self.descend(1, cap, false).ok_or(Refusal::ImageMismatch)?;
        let hole = self.rows.get(idx).ok_or(Refusal::ImageMismatch)?.1;
        let remainder = FreeHole {
            at: hole.at.checked_add(cap).ok_or(Refusal::ImageMismatch)?,
            cap: hole.cap.checked_sub(cap).ok_or(Refusal::ImageMismatch)?,
        };
        self.update(idx, remainder).ok_or(Refusal::ImageMismatch)?;
        Ok(Some((hole.at, cap)))
    }
}

fn plan<'a, R: ExportRunner>(
    image: &[u8],
    previous: &SlotTable<'_>,
    changed: &[PatchEdit<'_>],
    policy: PlacementPolicy,
    runner: &R,
) -> Result<Planned<'a>, PlanError> using alloc: Alloc<'a> {
    let fixed = policy == PlacementPolicy::FixedSlots;
    let platform = previous.platform();
    let x86 = platform.is_x86_64();
    let signature = inspect_image(image, previous, fixed)?;
    let limit = match signature {
        Some(sig) => usize::try_from(sig.code_limit)
            .map_err(|error| Refusal::Integer { what: "signature code limit", error })?,
        None => image.len(),
    };
    let mut updated = (!fixed).then(|| previous.clone_in(alloc));
    let mut link_times = crate::ExportLinkTimes::default();
    let release: fn((Vec<SlotUpdate>, Alloc<'a>)) = release_updates;
    let mut ops = InPlacePatchOps {
        writes: PatchWrites::new(alloc),
        updates: LinearGuard::new((Vec::new(), alloc), release),
        identity: previous.binary_uuid(),
        platform,
        text_at: previous.text_at,
        text_len: previous.text_len,
        signature,
        baseline: [0; 32],
        image_len: previous.image_len(),
        generation: previous.generation(),
        next_generation: previous.generation(),
        rehashed_pages: 0,
    };
    if changed.is_empty() {
        return Ok(Planned { ops, updated, link_times, relocated: 0 });
    }
    if fixed {
        ops.updates.0.try_reserve_exact(changed.len())
            .map_err(|cause| ExportError::Allocation { what: "slot updates", cause })?;
    }
    ops.next_generation = previous.generation().checked_add(1).ok_or(Refusal::ImageMismatch)?;
    let batch = &mut ops.writes;
    let mut edits = LinearGuard::new(Vec::try_from_slice(changed)
            .map_err(|cause| ExportError::Allocation { what: "patch edits", cause })?, move |v| v.drop_with(alloc));
    edits.sort_unstable_by_key(|edit| edit.symbol);
    if let Some((left, _)) = edits.iter().zip(edits.iter().skip(1)).find(|(a, b)| a.symbol == b.symbol) {
        let symbol = left.symbol;
        return Err(Failure::relocation(symbol, RelinkRequired::DuplicateEdit { symbol }).into());
    }
    // Install incoming interior references before allocating any moves. An edit
    // earlier in symbol order must also see references added by later edits.
    if let Some(table) = updated.as_mut() {
        for edit in edits.iter() {
            validate_relocations(previous.view(), Some(&mut *table), edit.symbol, edit.record)?;
        }
    }
    let mut holes = LinearGuard::new(Vec::<(u64, FreeHole)>::new(), move |v| v.drop_with(alloc));
    let mut move_count = 0usize;
    if let Some(table) = updated.as_mut() {
        for edit in edits.iter() {
            if let Some(old) = previous.slot_of(edit.symbol) {
                if usize_to_u64(edit.record.code().len()) > old.slot_cap
                    || (policy == PlacementPolicy::ActivateGot && old.at == old.home_at)
                {
                    move_count += 1;
                    if old.at != old.home_at {
                        holes.try_push((old.at, FreeHole { at: old.at, cap: 0 }))
                            .map_err(|err| ExportError::Allocation { what: "retired slots", cause: err.why })?;
                    }
                }
            }
        }
        if move_count != 0 {
            holes.try_reserve_exact(table.free_holes().len())
                .map_err(|cause| ExportError::Allocation { what: "free slots", cause })?;
            for &hole in table.free_holes() {
                holes.push((hole.at, hole));
            }
            holes.sort_unstable_by_key(|row| row.0);
            if holes.iter().zip(holes.iter().skip(1)).any(|(a, b)| a.0 == b.0) {
                return Err(Refusal::ImageMismatch.into());
            }
            // Keep only the unallocated tail in the working table until commit.
            table.replace_free_holes(core::iter::empty());
        }
    }
    let leaves = holes.len().checked_next_power_of_two().ok_or(Refusal::ImageMismatch)?;
    let nodes = leaves.checked_mul(2).ok_or(Refusal::ImageMismatch)?;
    let mut maxima = LinearGuard::new(Vec::<u64>::try_from_elem(0, nodes)
            .map_err(|cause| ExportError::Allocation { what: "free slot index", cause })?, move |v| v.drop_with(alloc));
    for (i, row) in holes.iter().enumerate() {
        *maxima.as_mut_slice().get_mut(leaves + i).ok_or(Refusal::ImageMismatch)? = row.1.cap;
    }
    for i in (1..leaves).rev() {
        BatchHoles::refresh(maxima.as_mut_slice(), i).ok_or(Refusal::ImageMismatch)?;
    }
    let mut free = BatchHoles { rows: holes.as_mut_slice(), max: maxima.as_mut_slice() };
    let mut reloc_total = if previous.has_full_meta() {
        i128::from(previous.reloc_first(previous.slots().len()).ok_or(Refusal::ImageMismatch)?)
    } else {
        0
    };
    let split_count = changed.len().checked_add(1).ok_or(Refusal::ImageMismatch)?;
    let mut splits = LinearGuard::new(Vec::<usize>::try_with_capacity(split_count)
            .map_err(|cause| ExportError::Allocation { what: "patch splits", cause })?, move |v| v.drop_with(alloc));
    splits.push(0);
    let mut placements = LinearGuard::new(Vec::try_with_capacity(changed.len())
            .map_err(|cause| ExportError::Allocation { what: "patch rows", cause })?, move |v| v.drop_with(alloc));
    let mut moves = LinearGuard::new(Vec::<(crate::layout::SlotEntry, u64)>::try_with_capacity(move_count)
        .map_err(|cause| ExportError::Allocation { what: "patch moves", cause })?, move |v| v.drop_with(alloc));
    let text_end = previous.text_at.checked_add(previous.text_len).ok_or(Refusal::ImageMismatch)?;
    let in_text = |at: u64, cap: u64| {
        at >= previous.text_at && at.checked_add(cap).is_some_and(|end| end <= text_end)
    };
    for edit in edits.iter() {
        let (symbol, record) = (edit.symbol, edit.record);
        let idx = previous.slot_index(symbol).ok_or(Refusal::FunctionNotInSlots { symbol })?;
        let old = *previous.slots().get(idx).ok_or(Refusal::ImageMismatch)?;
        let meta = previous.slot_meta(idx);
        let len = usize_to_u64(record.code().len());
        if len == 0 {
            return Err(Failure::relocation(symbol, RelinkRequired::InvalidPatchOp).into());
        }
        let alignment = 1u64.checked_shl(u32::from(record.code_align()))
            .ok_or(Refusal::RelocLayoutChanged { symbol })?;
        if fixed {
            if record.is_x86_64() != x86 {
                return Err(Failure::relocation(symbol, RelinkRequired::ArchitectureMismatch).into());
            }
            if (!x86 && len % 4 != 0) || old.at % alignment != 0 {
                return Err(Failure::relocation(symbol, RelinkRequired::UnalignedCode { symbol, len }).into());
            }
            if len > old.slot_cap {
                return Err(Refusal::SlotOverflow { symbol, need: len, have: old.slot_cap }.into());
            }
        }
        if !in_text(old.at, old.slot_cap) || old.code_len > old.slot_cap {
            return Err(Refusal::ImageMismatch.into());
        }
        if fixed {
            validate_relocations(previous.view(), None, symbol, record)?;
        }
        if let Some(meta) = meta {
            reloc_total += i128::from(usize_to_u64(record.relocs())) - i128::from(meta.reloc_count);
        } else if fixed {
            return Err(Refusal::ImageMismatch.into());
        }
        // Legacy callers depend on ABI mismatch taking precedence. For fixed
        // slots report a changed relro or unwind contract more specifically.
        let abi = (edit.abi_hash != old.abi_hash).then_some(Refusal::AbiMismatch {
            symbol, expected: old.abi_hash, actual: edit.abi_hash,
        });
        if !fixed {
            if let Some(reason) = abi {
                return Err(reason.into());
            }
        }
        if old.shared_slot || (fixed && old.folded) {
            return Err(Refusal::FoldedSlotShared { symbol }.into());
        }
        if updated.as_ref().map_or(meta, |table| table.slot_meta(idx)).map_or(false, |m| m.has_interior_incoming) {
            return Err(Failure::relocation(symbol, RelinkRequired::InteriorReference { symbol }).into());
        }
        if record.position_slots() != 0 {
            return Err(Refusal::UnresolvedPosition { symbol }.into());
        }
        if !record.relro().is_empty() || record.words() != 0
            || meta.map_or(false, |m| m.relro_digest != hash_record_relro(record))
        {
            return Err(Refusal::RelroNotSupported { symbol }.into());
        }
        if !x86 && (len | old.at | old.code_len | old.home_at | old.slot_cap | old.home_cap) % 4 != 0 {
            return Err(Refusal::RelocLayoutChanged { symbol }.into());
        }
        if meta.map_or(false, |m| hash_record_unwind(record) != m.unwind_digest)
            || (record.unwind_frame().is_some() && meta.map_or(true, |m| len > m.baseline_code_len))
        {
            return Err(Refusal::UnwindChanged { symbol }.into());
        }
        if let Some(reason) = abi {
            return Err(reason.into());
        }
        if image_range(image, old.at, old.code_len).map(hash_fn_code) != Some(old.code_digest) {
            return Err(Refusal::ImageMismatch.into());
        }
        let needs_move = len > old.slot_cap || (policy == PlacementPolicy::ActivateGot && old.at == old.home_at);
        let (at, cap) = if !needs_move {
            (old.at, old.slot_cap)
        } else {
            let overflow = Refusal::SlotOverflow { symbol, need: len, have: old.slot_cap };
            let table = updated.as_mut().ok_or(overflow)?;
            if !previous.is_incremental_padded() || old.got_at == 0
                || record.unwind_frame().is_some() || record.unwind_rows() != 0
                || table.slot_meta(idx)
                    .map_or(true, |m| m.has_unwind || m.has_lsda)
            {
                return Err(overflow.into());
            }
            if old.at != old.home_at {
                free.retire(old.at, old.slot_cap).ok_or(Refusal::ImageMismatch)?;
            }
            let need = crate::layout::pow2_capacity(len, old.home_cap)
                .filter(|&n| n <= u64::from(u32::MAX)).ok_or(overflow)?;
            let (at, cap) = free.take(need)?
                .or_else(|| table.alloc_overflow_or_hole(len, old.home_cap)).ok_or(overflow)?;
            if !in_text(at, cap) || !in_text(old.home_at, old.home_cap) {
                return Err(Refusal::ImageMismatch.into());
            }
            moves.push((old, at));
            (at, cap)
        };
        if record.is_x86_64() != x86 || at % alignment != 0 {
            return Err(Refusal::RelocLayoutChanged { symbol }.into());
        }
        let write_len = if fixed || previous.is_incremental_padded() { cap } else { old.code_len.max(len) };
        append_span(batch, at, write_len, limit, alloc)?;
        splits.push(batch.bytes().len());
        placements.push((idx, at, cap));
    }

    if !holes.is_empty() {
        let table = updated.as_mut().ok_or(Refusal::ImageMismatch)?;
        table.replace_free_holes(holes.iter().map(|row| row.1).filter(|hole| hole.cap != 0));
    }
    if u32::try_from(reloc_total).is_err() {
        return Err(Failure { legacy: Refusal::ImageMismatch, fixed: RelinkRequired::IncompleteDirectory }.into());
    }
    // PC-relative relocations use the same address space for the site and every target.
    let base = if fixed { previous.image_base_vaddr() } else { 0 };
    let view = previous.view();
    let mut results = LinearGuard::new(
        Vec::<Option<Result<[u8; 32], Failure>>>::try_from_elem(None, edits.len())
            .map_err(|cause| ExportError::Allocation { what: "patch results", cause })?,
        move |v| v.drop_with(alloc),
    );
    let reloc_started = runner.now_ns();
    let edits = edits.as_slice();
    let placements = placements.as_slice();
    runner.try_map_splits_mut(batch.buffers_mut().1.as_mut_slice(), splits.as_slice(), results.as_mut_slice(), |i, out| {
        let edit = *edits.get(i).ok_or(Refusal::ImageMismatch)?;
        let (symbol, record) = (edit.symbol, edit.record);
        let &(_, at, _) = placements.get(i).ok_or(Refusal::ImageMismatch)?;
        let len = record.code().len();
        let code = out.get_mut(..len).ok_or(Refusal::ImageMismatch)?;
        let address = base.checked_add(at).ok_or(Refusal::ImageMismatch)?;
        let sites = RelocationSites {
            target: &|t| (match t.space {
                Space::Func => view.slot_of(t.symbol).map(|s| s.home_at),
                Space::Static | Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside => view.data_home(t),
            }).and_then(|offset| base.checked_add(offset)),
            got: &|s| view.got_of(s).and_then(|(at, _)| base.checked_add(at)),
            stub: &|s| view.stub_at(s).and_then(|at| base.checked_add(at)),
            tls: &|s| view.tls_index_word_of(s).and_then(|at| base.checked_add(at)),
            veneers: &[],
            is_x86_64: x86,
        };
        emit_function(symbol, record, address, 0, code, &sites)
            .map_err(|error| Refusal::Relocation { symbol, error })?;
        let digest = hash_fn_code(code);
        fill_traps(out.get_mut(len..).ok_or(Refusal::ImageMismatch)?, x86);
        Ok::<[u8; 32], Failure>(digest)
    }).map_err(|error| ExportError::Runner { what: "relocate patch functions", error })?;
    link_times.reloc_ns = runner.now_ns().saturating_sub(reloc_started);
    for ((&(idx, at, cap), edit), result) in placements.iter().zip(edits.iter()).zip(results.iter()) {
        let digest = result.ok_or(ExportError::IncompleteWorker { what: "relocate patch functions" })??;
        let record_digest = hash_raw_record(edit.record.bytes());
        let count = u32::try_from(edit.record.relocs())
            .map_err(|error| Refusal::Integer { what: "patch relocation count", error })?;
        let len = u32::try_from(edit.record.code().len())
            .map_err(|error| Refusal::Integer { what: "patch code length", error })?;
        if let Some(table) = updated.as_mut() {
            let slot = table.slot_mut(idx).ok_or(Refusal::ImageMismatch)?;
            slot.at = at;
            slot.slot_cap = cap;
            table.update_slot(idx, u64::from(len), digest, record_digest, count);
        } else {
            ops.updates.0.push(SlotUpdate {
                symbol_hash: edit.symbol.0,
                new_code_len: len,
                new_code_digest: digest,
                new_reloc_count: count,
                record_digest,
                previous_digest: previous.slots().get(idx).ok_or(Refusal::ImageMismatch)?.code_digest,
                previous_record: previous.slot_meta(idx).ok_or(Refusal::ImageMismatch)?.record_digest,
                at,
                capacity: cap,
                abi_hash: edit.abi_hash,
            });
        }
    }

    // A later allocation can reuse all or part of a slot freed earlier in this batch.
    // Trap only the intersection of each retired slot with the final free list.
    for &(old, at) in moves.iter() {
        if old.at == old.home_at {
            let out = append_span(batch, old.home_at, old.home_cap, limit, alloc)?;
            fill_traps(out, x86);
            emit_got_stub(out, 0, old.home_at, old.got_at, old.symbol, x86)
                .map_err(|error| Refusal::GotStub { symbol: old.symbol, error })?;
        } else {
            let old_end = old.at.checked_add(old.slot_cap).ok_or(Refusal::ImageMismatch)?;
            let holes = updated.as_ref().ok_or(Refusal::ImageMismatch)?.free_holes();
            let first = holes.partition_point(|hole| hole.at.checked_add(hole.cap).map_or(false, |end| end <= old.at));
            for hole in holes.get(first..).ok_or(Refusal::ImageMismatch)?.iter().take_while(|hole| hole.at < old_end) {
                let start = hole.at.max(old.at);
                let len = hole.at.checked_add(hole.cap).and_then(|end| end.min(old_end).checked_sub(start))
                    .ok_or(Refusal::ImageMismatch)?;
                fill_traps(append_span(batch, start, len, limit, alloc)?, x86);
            }
        }
        let (offset, value) = if signature.is_some() {
            let entry = image_range(image, old.got_at, 8).ok_or(Refusal::ImageMismatch)?;
            let word = crate::bytes::rd_u64(entry, 0).ok_or(Refusal::ImageMismatch)?;
            if word & TARGET_MASK != old.at || at & !TARGET_MASK != 0 {
                return Err(Refusal::ImageMismatch.into());
            }
            (old.got_at, (word & !TARGET_MASK) | (at & TARGET_MASK))
        } else {
            let arch = elf::ElfArch::of_platform(platform);
            if old.rela_at == 0 || image_range(image, old.rela_at, 8) != Some(old.got_at.to_le_bytes().as_slice())
                || old.rela_at.checked_add(8).and_then(|offset| image_range(image, offset, 8))
                    != Some(arch.rel_relative().to_le_bytes().as_slice())
                || old.rela_at.checked_add(16).and_then(|offset| image_range(image, offset, 8))
                    != Some(old.at.to_le_bytes().as_slice())
            {
                return Err(Refusal::ImageMismatch.into());
            }
            (old.rela_at.checked_add(16).ok_or(Refusal::ImageMismatch)?, at)
        };
        crate::bytes::put64(append_span(batch, offset, 8, limit, alloc)?, 0, value)
            .ok_or(Refusal::ImageMismatch)?;
    }
    sort_spans(batch)?;
    if let Some(sig) = signature {
        let started = runner.now_ns();
        let mut pages = LinearGuard::new(Vec::<usize>::new(), move |v| v.drop_with(alloc));
        for &span in batch.spans() {
            let (range, _) = span.ranges().ok_or(Refusal::ImageMismatch)?;
            let last = range.end.checked_sub(1).ok_or(Refusal::ImageMismatch)? / sign::PAGE;
            for page in range.start / sign::PAGE..=last {
                if pages.last() != Some(&page) {
                    pages.try_push(page)
                        .map_err(|err| ExportError::Allocation { what: "patch pages", cause: err.why })?;
                }
            }
        }
        let mut digests = LinearGuard::new(Vec::<Option<[u8; sign::HASH]>>::try_from_elem(None, pages.len())
            .map_err(|cause| ExportError::Allocation { what: "page digests", cause })?, move |v| v.drop_with(alloc));
        let payload = image.get(..limit).ok_or(Refusal::ImageMismatch)?;
        sign::hash_pages_with_overlay_par(payload, batch.spans(), batch.bytes(), &pages, &mut digests, runner)?;
        for (&page, digest) in pages.iter().zip(digests.iter()) {
            // The spans are already bounded and disjoint. A missing hash is
            // incomplete worker output, not a reason to retry with a full link.
            let hash = digest.ok_or(ExportError::IncompleteWorker { what: "hash patched code pages" })?;
            let offset = usize_to_u64(page).checked_mul(usize_to_u64(sign::HASH))
                .and_then(|delta| sig.hash_table_offset.checked_add(delta)).ok_or(Refusal::ImageMismatch)?;
            let dst = append_span(batch, offset, usize_to_u64(sign::HASH), image.len(), alloc)?;
            dst.copy_from_slice(&hash);
        }
        ops.rehashed_pages = pages.len();
        link_times.sign_ns = runner.now_ns().saturating_sub(started);
        sort_spans(batch)?;
    }
    // Overflow and GOT activation must also verify the old page hashes.
    // Otherwise signing the new pages would bless unrelated damaged bytes.
    if fixed || signature.is_some() {
        ops.baseline = ops.baseline_digest(image).ok_or(if signature.is_some() {
            Refusal::MachoPatchRefused(PatchSkipReason::SignatureMissing)
        } else {
            Refusal::ImageMismatch
        })?;
    }
    if updated.as_mut().map_or(false, |table| !table.bump_generation()) {
        return Err(Refusal::ImageMismatch.into());
    }
    link_times.aot_in_place_patched_atoms = usize_to_u64(edits.len());
    Ok(Planned { ops, updated, link_times, relocated: moves.len() })
}

pub(crate) fn validate_fixed_relocations(
    previous: &SlotTable<'_>, symbol: Symbol, record: RecordView<'_>,
) -> Result<(), Refusal> {
    validate_relocations(previous.view(), None, symbol, record).map_err(|failure| {
        if let RelinkRequired::GotEntryRequired { symbol } = failure.fixed {
            Refusal::ImportsChanged { symbol }
        } else {
            failure.legacy
        }
    })
}

fn validate_relocations(
    view: SlotTableView<'_>, mut updated: Option<&mut SlotTable<'_>>, symbol: Symbol, record: RecordView<'_>,
) -> Result<(), Failure> {
    // Fixed replacements must preserve the entire import contract, even for
    // declared targets with no live relocation. Check each distinct target once.
    let import_changed = |target: blaze_code::record::Target| {
        view.got_of(target.symbol).map_or(true, |(_, weak)| weak && target.space == Space::Outside)
    };
    if updated.is_none() {
        for index in 0..record.targets() {
            let target = record.target(index);
            if !target.space.is_outside() || !import_changed(target) {
                continue;
            }
            if view.got_of(target.symbol).is_none() && (0..record.relocs()).any(|i| {
                let reloc = record.reloc(i);
                usize::try_from(reloc.target) == Ok(index) && matches!(reloc.kind,
                    RelocKind::GotPc32 | RelocKind::GotPage21 | RelocKind::GotPageOff12)
            }) {
                return Err(Failure::relocation(symbol, RelinkRequired::GotEntryRequired { symbol: target.symbol }));
            }
            return Err(Refusal::ImportsChanged { symbol: target.symbol }.into());
        }
    }
    for i in 0..record.relocs() {
        let reloc = record.reloc(i);
        if reloc.in_relro || reloc.kind == RelocKind::Abs64 || reloc.target == OWN_RELRO {
            return Err(Refusal::RelroNotSupported { symbol }.into());
        }
        if reloc.target == OWN_CODE {
            continue;
        }
        let index = usize::try_from(reloc.target)
            .map_err(|error| Refusal::Integer { what: "patch target index", error })?;
        if index >= record.targets() {
            return Err(Refusal::RelocLayoutChanged { symbol }.into());
        }
        let target = record.target(index);
        match target.space {
            Space::Func => {
                let slot = view.slot_of(target.symbol)
                    .ok_or(Refusal::FunctionNotInSlots { symbol: target.symbol })?;
                let entry_addend = if matches!(reloc.kind, RelocKind::Pc32 | RelocKind::GotPc32) { -4 } else { 0 };
                if reloc.addend != entry_addend {
                    let Some(updated) = updated.as_deref_mut() else {
                        return Err(Failure::relocation(symbol, RelinkRequired::InteriorReference { symbol: target.symbol }));
                    };
                    if slot.at != slot.home_at {
                        return Err(Refusal::RelocLayoutChanged { symbol }.into());
                    }
                    updated.mark_interior_incoming(target.symbol);
                }
            }
            Space::Outside | Space::WeakOutside => {
                if updated.is_some() && import_changed(target) {
                    return Err(Refusal::ImportsChanged { symbol: target.symbol }.into());
                }
                if updated.is_none() && matches!(reloc.kind, RelocKind::Branch26 | RelocKind::Pc32)
                    && view.stub_at(target.symbol).is_none()
                {
                    return Err(Failure::relocation(symbol, RelinkRequired::GotEntryRequired { symbol: target.symbol }));
                }
            }
            Space::Static | Space::Vtable if view.data_home(target).is_none() => {
                return Err(Refusal::DataLayoutChanged { target }.into());
            }
            Space::Tls if view.tls_index_word_of(target.symbol).is_none() => {
                return Err(Refusal::TlsLayoutChanged { symbol: target.symbol }.into());
            }
            Space::Static | Space::Vtable | Space::Tls => {}
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn batch_holes_preserve_first_fit_across_splits_and_two_sided_merges() {
    let mut rows = [(0, FreeHole { at: 0, cap: 0 }), (32, FreeHole { at: 32, cap: 0 }),
        (64, FreeHole { at: 64, cap: 0 }), (96, FreeHole { at: 96, cap: 0 })];
    let mut max = [0; 8];
    let mut free = BatchHoles { rows: &mut rows, max: &mut max };
    assert_eq!(free.retire(64, 32), Some(()));
    assert_eq!(free.retire(0, 32), Some(()));
    assert_eq!(free.take(16), Ok(Some((0, 16))));
    assert_eq!(free.take(64), Ok(None));
    assert_eq!(free.retire(32, 32), Some(()));
    assert_eq!(free.take(64), Ok(Some((16, 64))));
    assert_eq!(free.retire(96, 32), Some(()));
    assert_eq!(free.take(32), Ok(Some((80, 32))));
    assert_eq!(free.take(16), Ok(Some((112, 16))));
    assert_eq!(free.take(16), Ok(None));
}
