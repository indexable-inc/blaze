//! Plans code-only replacements against the persisted executable layout.

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol};
use blaze_own::{AVec, Alloc};
use blaze_tier::record::RelocKind;

use crate::layout::{
    RelocationSites, SlotTableView, compute_record_abi_hash, emit_function, emit_got_stub,
    fill_traps, hash_fn_code, hash_raw_record, hash_record_relro, hash_record_unwind,
};
use crate::{
    DeltaRefusal, ExportError, ExportRunner, IncrementalPatchResult, PatchBatch, PatchCommitState,
    PatchSkipReason, PatchSpan, Platform, RecordView, SlotTable, elf, macho, sign,
};

use DeltaRefusal as Refusal;
use IncrementalPatchResult::{Patched, RequiresFullLink};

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

fn image_range(image: &[u8], at: u64, len: u64) -> Option<&[u8]> {
    let start = usize::try_from(at).ok()?;
    let end = usize::try_from(at.checked_add(len)?).ok()?;
    image.get(start..end)
}

fn append_span<'b>(
    batch: &'b mut PatchBatch<'_>,
    at: u64,
    len: u64,
    limit: usize,
    alloc: Alloc<'_>,
) -> Result<&'b mut [u8], Refusal> {
    let (spans, bytes) = batch.buffers_mut();
    let data_offset = u32::try_from(bytes.len()).map_err(|_| Refusal::ImageMismatch)?;
    let data_len = u32::try_from(len).map_err(|_| Refusal::ImageMismatch)?;
    let end = data_offset.checked_add(data_len).ok_or(Refusal::ImageMismatch)?;
    if len == 0 || at.checked_add(len).is_none_or(|end| end > limit as u64) {
        return Err(Refusal::ImageMismatch);
    }
    with alloc = alloc {
        spans.push(PatchSpan { file_offset: at, data_offset, data_len });
        bytes.resize(end as usize, 0);
    }
    Ok(&mut bytes.as_mut_slice()[data_offset as usize..end as usize])
}

fn sort_spans(batch: &mut PatchBatch<'_>) -> Result<(), Refusal> {
    let (spans, _) = batch.buffers_mut();
    spans.sort_unstable_by_key(|span| span.file_offset);
    if spans.windows(2).any(|p| p[0].file_offset + u64::from(p[0].data_len) > p[1].file_offset) {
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
    let mut edits = AVec::with_capacity_in(changed.len(), alloc);
    for &(symbol, record) in changed {
        edits.push(PatchEdit::from_record(symbol, record));
    }
    plan_records_par_incremental_patch_checked(prev_binary, prev_slots, edits.as_slice(), alloc, runner)
}

/// Plans disjoint patches with explicit per-symbol `abi_hash` verification against `prev_slots`.
pub fn plan_records_par_incremental_patch_checked<'a, R: ExportRunner>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[PatchEdit<'_>],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<IncrementalPatchResult<'a>, ExportError> {
    Ok(match plan(prev_binary, prev_slots, changed, false, alloc, runner) {
        Ok(batch) => Patched(batch),
        Err(reason) => RequiresFullLink(reason),
    })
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
    Ok(match plan(prev_binary, prev_slots, changed, true, alloc, runner) {
        Ok(batch) => Patched(batch),
        Err(reason) => RequiresFullLink(reason),
    })
}

fn plan<'a, R: ExportRunner>(
    image: &[u8],
    previous: &SlotTable<'_>,
    changed: &[PatchEdit<'_>],
    force_got_trampoline: bool,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<PatchBatch<'a>, Refusal> {
    if previous.commit_state() == PatchCommitState::InProgress {
        return Err(Refusal::PatchInProgress);
    }
    if image.is_empty() || (previous.image_len() != 0 && previous.image_len() != image.len() as u64) {
        return Err(Refusal::ImageMismatch);
    }
    let platform = previous.platform();
    if platform.is_windows() {
        return Err(Refusal::ImageMismatch);
    }
    let x86 = platform.is_x86_64();
    let signature = if platform == Platform::MacosArm64 {
        let parsed = macho::inspect_macho_for_patch(image, previous.text_at, previous.text_len)
            .map_err(Refusal::MachoPatchRefused)?;
        if parsed.uuid_off.and_then(|at| image.get(at..at + 16)) != Some(previous.binary_uuid().as_slice()) {
            return Err(Refusal::ImageMismatch);
        }
        if parsed.page_bytes != sign::PAGE {
            return Err(Refusal::MachoPatchRefused(PatchSkipReason::SignatureMissing));
        }
        Some(parsed)
    } else {
        if !elf::matches_patch_image(image, elf::ElfArch::of_platform(platform), previous.binary_uuid()) {
            return Err(Refusal::ImageMismatch);
        }
        None
    };
    let limit = signature.as_ref().map_or(image.len(), |sig| sig.code_limit);
    let mut batch = PatchBatch::new(previous.clone_in(alloc), alloc);
    if changed.is_empty() {
        return Ok(batch);
    }
    let mut edits = AVec::new_in(alloc);
    edits.extend_from_slice(changed);
    edits.sort_unstable_by_key(|edit| edit.symbol);
    if let Some(pair) = edits.windows(2).find(|p| p[0].symbol == p[1].symbol) {
        return Err(Refusal::RelocLayoutChanged { symbol: pair[0].symbol });
    }
    // Install incoming interior references before allocating any moves. An edit
    // earlier in symbol order must also see references added by later edits.
    for edit in edits.iter() {
        validate_relocations(previous.view(), &mut batch.updated_slots, edit.symbol, edit.record)?;
    }

    let mut splits = AVec::new_in(alloc);
    splits.push(0);
    let mut placements = AVec::new_in(alloc);
    let mut moves = AVec::new_in(alloc);
    for edit in edits.iter() {
        let (symbol, record) = (edit.symbol, edit.record);
        let idx = previous.slot_index(symbol).ok_or(Refusal::FunctionNotInSlots { symbol })?;
        let old = previous.slots()[idx];
        let meta = previous.slot_meta(idx);
        let len = record.code().len() as u64;
        if edit.abi_hash != old.abi_hash {
            return Err(Refusal::AbiMismatch {
                symbol,
                expected: old.abi_hash,
                actual: edit.abi_hash,
            });
        }
        if old.shared_slot {
            return Err(Refusal::FoldedSlotShared { symbol });
        }
        if batch.updated_slots.slot_meta(idx).is_some_and(|m| m.has_interior_incoming) {
            return Err(Refusal::RelocLayoutChanged { symbol });
        }
        if record.position_slots() != 0 {
            return Err(Refusal::UnresolvedPosition { symbol });
        }
        if !record.relro().is_empty() || record.words() != 0
            || meta.is_some_and(|m| m.relro_digest != hash_record_relro(record))
        {
            return Err(Refusal::RelroNotSupported { symbol });
        }
        if !x86 && (len | old.at | old.code_len | old.home_at | old.slot_cap | old.home_cap) % 4 != 0 {
            return Err(Refusal::RelocLayoutChanged { symbol });
        }
        if meta.is_some_and(|m| hash_record_unwind(record) != m.unwind_digest)
            || (record.unwind_frame().is_some() && meta.is_none_or(|m| len > m.baseline_code_len))
        {
            return Err(Refusal::UnwindChanged { symbol });
        }
        if image_range(image, old.at, old.code_len).map(hash_fn_code) != Some(old.code_digest) {
            return Err(Refusal::ImageMismatch);
        }
        let needs_move = len > old.slot_cap || (force_got_trampoline && old.at == old.home_at);
        let (at, cap) = if !needs_move {
            (old.at, old.slot_cap)
        } else {
            let overflow = Refusal::SlotOverflow { symbol, need: len, have: old.slot_cap };
            if !previous.is_incremental_padded() || old.got_at == 0
                || record.unwind_frame().is_some() || record.unwind_rows() != 0
                || batch.updated_slots.slot_meta(idx)
                    .is_none_or(|m| m.has_unwind || m.has_lsda)
            {
                return Err(overflow);
            }
            if old.at != old.home_at && !batch.updated_slots.free_relocated_slot(old.at, old.slot_cap) {
                return Err(Refusal::ImageMismatch);
            }
            let (at, cap) = batch.updated_slots.alloc_overflow_or_hole(len, old.home_cap).ok_or(overflow)?;
            moves.push((old, at));
            (at, cap)
        };
        let write_len = if previous.is_incremental_padded() { cap } else { old.code_len.max(len) };
        append_span(&mut batch, at, write_len, limit, alloc)?;
        splits.push(batch.bytes().len());
        placements.push((idx, at, cap));
    }

    let view = previous.view();
    let mut results = AVec::new_in(alloc);
    results.resize(edits.len(), None);
    let reloc_started = runner.now_ns();
    let edits = edits.as_slice();
    let placements = placements.as_slice();
    runner.map_splits_mut(batch.buffers_mut().1.as_mut_slice(), &splits, &mut results, |i, out| {
        let edit = edits[i];
        let (symbol, record) = (edit.symbol, edit.record);
        let (_, at, _) = placements[i];
        let (code, padding) = out.split_at_mut(record.code().len());
        let sites = RelocationSites {
            target: &|t| match t.space {
                Space::Func => view.slot_of(t.symbol).map(|s| s.home_at),
                _ => view.data_home(t),
            },
            got: &|s| view.got_of(s).map(|(at, _)| at),
            stub: &|s| view.stub_at(s),
            tls: &|s| view.tls_index_word_of(s),
            veneers: &[],
            is_x86_64: x86,
        };
        emit_function(symbol, record, at, 0, code, &sites)
            .map_err(|_| Refusal::RelocLayoutChanged { symbol })?;
        fill_traps(padding, x86);
        Ok(hash_fn_code(code))
    });
    batch.link_times.reloc_ns = runner.now_ns().saturating_sub(reloc_started);
    for ((&(idx, at, cap), edit), result) in placements.iter().zip(edits.iter()).zip(results.iter()) {
        let digest = result.ok_or(Refusal::ImageMismatch)??;
        let slot = batch.updated_slots.slot_mut(idx).ok_or(Refusal::ImageMismatch)?;
        slot.at = at;
        slot.slot_cap = cap;
        batch.updated_slots.update_slot(idx, edit.record.code().len() as u64, digest, hash_raw_record(edit.record.bytes()));
    }

    // A later allocation can reuse all or part of a slot freed earlier in this batch.
    // Trap only the intersection of each retired slot with the final free list.
    for &(old, at) in moves.iter() {
        if old.at == old.home_at {
            let out = append_span(&mut batch, old.home_at, old.home_cap, limit, alloc)?;
            fill_traps(out, x86);
            emit_got_stub(out, 0, old.home_at, old.got_at, old.symbol, x86)
                .map_err(|_| Refusal::RelocLayoutChanged { symbol: old.symbol })?;
        } else {
            let old_end = old.at + old.slot_cap;
            let holes = batch.updated_slots.free_holes();
            let first = holes.partition_point(|hole| hole.at + hole.cap <= old.at);
            let mut retired = AVec::new_in(alloc);
            for hole in holes[first..].iter().take_while(|hole| hole.at < old_end) {
                let start = hole.at.max(old.at);
                retired.push((start, (hole.at + hole.cap).min(old_end) - start));
            }
            for &(start, len) in retired.iter() {
                fill_traps(append_span(&mut batch, start, len, limit, alloc)?, x86);
            }
        }
        let (offset, value) = if signature.is_some() {
            const TARGET_MASK: u64 = 0x000F_FFFF_FFFF;
            let word = image_range(image, old.got_at, 8).and_then(|b| b.try_into().ok())
                .map(u64::from_le_bytes).ok_or(Refusal::ImageMismatch)?;
            if word & TARGET_MASK != old.at || at & !TARGET_MASK != 0 {
                return Err(Refusal::ImageMismatch);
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
                return Err(Refusal::ImageMismatch);
            }
            (old.rela_at + 16, at)
        };
        append_span(&mut batch, offset, 8, limit, alloc)?.copy_from_slice(&value.to_le_bytes());
    }
    sort_spans(&mut batch)?;
    if let Some(sig) = signature {
        let started = runner.now_ns();
        let mut pages = AVec::new_in(alloc);
        for &span in batch.spans() {
            let (range, _) = span.ranges().ok_or(Refusal::ImageMismatch)?;
            for page in range.start / sign::PAGE..=(range.end - 1) / sign::PAGE {
                if pages.last() != Some(&page) {
                    pages.push(page);
                }
            }
        }
        let mut digests = AVec::new_in(alloc);
        digests.resize(pages.len(), None);
        sign::hash_pages_with_overlay_par(&image[..limit], batch.spans(), batch.bytes(), &pages, &mut digests, runner);
        for (&page, digest) in pages.iter().zip(digests.iter()) {
            let hash = digest.ok_or(Refusal::ImageMismatch)?;
            let offset = sig.hash_table_off + page * sign::HASH;
            append_span(&mut batch, offset as u64, sign::HASH as u64, image.len(), alloc)?.copy_from_slice(&hash);
        }
        batch.rehashed_pages = pages.len();
        batch.link_times.sign_ns = runner.now_ns().saturating_sub(started);
        sort_spans(&mut batch)?;
    }
    if !batch.updated_slots.bump_generation() {
        return Err(Refusal::ImageMismatch);
    }
    batch.patched_atoms = edits.len();
    batch.relocated_atoms = moves.len();
    batch.link_times.aot_in_place_patched_atoms = batch.patched_atoms as u64;
    Ok(batch)
}

fn validate_relocations(
    view: SlotTableView<'_>, updated: &mut SlotTable<'_>, symbol: Symbol, record: RecordView<'_>,
) -> Result<(), Refusal> {
    for i in 0..record.relocs() {
        let reloc = record.reloc(i);
        if reloc.in_relro || reloc.kind == RelocKind::Abs64 || reloc.target == OWN_RELRO {
            return Err(Refusal::RelroNotSupported { symbol });
        }
        if reloc.target == OWN_CODE {
            continue;
        }
        let target = record.target(reloc.target as usize);
        match target.space {
            Space::Func => {
                let slot = view.slot_of(target.symbol)
                    .ok_or(Refusal::FunctionNotInSlots { symbol: target.symbol })?;
                let entry_addend = if matches!(reloc.kind, RelocKind::Pc32 | RelocKind::GotPc32) { -4 } else { 0 };
                if reloc.addend != entry_addend {
                    if slot.at != slot.home_at {
                        return Err(Refusal::RelocLayoutChanged { symbol });
                    }
                    updated.mark_interior_incoming(target.symbol);
                }
            }
            Space::Outside | Space::WeakOutside => {
                if view.got_of(target.symbol).is_none_or(|(_, weak)| weak && target.space == Space::Outside) {
                    return Err(Refusal::ImportsChanged { symbol: target.symbol });
                }
            }
            Space::Static | Space::Vtable if view.data_home(target).is_none() => {
                return Err(Refusal::DataLayoutChanged { target });
            }
            Space::Tls if view.tls_index_word_of(target.symbol).is_none() => {
                return Err(Refusal::TlsLayoutChanged { symbol: target.symbol });
            }
            _ => {}
        }
    }
    Ok(())
}
