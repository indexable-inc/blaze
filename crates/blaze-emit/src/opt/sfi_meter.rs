//! Insert instruction charges after SFI lowering and branch relaxation.

use blaze_lir::tenant_cert::SpectrePolicy;
use blaze_own::{Alloc, Vec};
use blaze_sfi_verify::{SfiVerifyPolicy, constants_gen};
use blaze_tier::{TierError, TierName};

use super::{SfiEmitConfig, mfunc::{EncodedMFunc, MBlock, MEncodeError, MOp}};
use crate::{aarch64_spectre::SpectreMitigationMode, enc};

#[derive(Clone, Copy)]
pub(super) struct Metering {
    pub(super) policy: SfiVerifyPolicy,
    pub(super) entry_words: usize,
    pub(super) bounds_trap: Option<MBlock>,
}

pub(super) fn verify_policy(config: SfiEmitConfig) -> Result<SfiVerifyPolicy, TierError> {
    if config.fuel_reg != constants_gen::FUEL_REG
        || config.hostcall_reg != constants_gen::HOSTCALL_TABLE_REG
        || config.slice_base_reg != constants_gen::SLICE_BASE_REG
        || config.slice_len_reg != constants_gen::SLICE_LEN_REG
        || config.slice_mask_reg != constants_gen::SLICE_MASK_REG
    {
        return Err(TierError::Refused { tier: TierName::Optimizer, inst: None, what: "instruction metering requires the Tier-1 SFI register ABI" });
    }
    match (config.policy, config.spectre_mode) {
        (SpectrePolicy::Off, SpectreMitigationMode::Uxtw4GiB) => Ok(SfiVerifyPolicy::Uxtw4GiB),
        (SpectrePolicy::Off, SpectreMitigationMode::AndMaskPht) => Ok(SfiVerifyPolicy::AndMaskPht),
        (SpectrePolicy::Off, SpectreMitigationMode::CselSlh) => Ok(SfiVerifyPolicy::Basic),
        (SpectrePolicy::Slh, SpectreMitigationMode::CselSlh) => Ok(SfiVerifyPolicy::Slh),
        (SpectrePolicy::Strict, SpectreMitigationMode::CselSlh) => Ok(SfiVerifyPolicy::Strict),
        (SpectrePolicy::Slh | SpectrePolicy::Strict, SpectreMitigationMode::AndMaskPht | SpectreMitigationMode::Uxtw4GiB) => {
            Err(TierError::Refused { tier: TierName::Optimizer, inst: None, what: "instruction metering requires a supported Tier-1 SFI policy" })
        }
    }
}

/// A relative transfer's immediate width and least significant bit.
fn branch_field(word: u32) -> Option<(u32, u32)> {
    match word {
        w if w & 0xfc00_0000 == 0x1400_0000 => Some((26, 0)),
        w if w & 0xff00_0010 == 0x5400_0000 || w & 0x7e00_0000 == 0x3400_0000 => Some((19, 5)),
        w if w & 0x7e00_0000 == 0x3600_0000 => Some((14, 5)),
        _ => None,
    }
}

fn branch_target(word: u32, at: usize, len: usize, width: u32, shift: u32) -> Option<usize> {
    let left = 32 - width;
    let delta = ((word >> shift) << left).cast_signed() >> left;
    let target = at.checked_add_signed(isize::try_from(delta).ok()?)?;
    (target < len).then_some(target)
}

fn patch_branch(word: u32, from: usize, to: usize, width: u32, shift: u32) -> Result<u32, MEncodeError> {
    let delta = i64::try_from(to).map_err(|_| MEncodeError::CodeTooLarge)?
        - i64::try_from(from).map_err(|_| MEncodeError::CodeTooLarge)?;
    let limit = 1i64 << (width - 1);
    if !(-limit..limit).contains(&delta) {
        return Err(refuse(from, "metered SFI branch out of range"));
    }
    let mask = (1 << width) - 1;
    let signed = i32::try_from(delta).map_err(|_| MEncodeError::CodeTooLarge)?;
    Ok((word & !(mask << shift)) | ((signed.cast_unsigned() & mask) << shift))
}

fn refuse(at: usize, what: &'static str) -> MEncodeError {
    match u32::try_from(at) {
        Ok(word) => MEncodeError::SfiMetering { word, what },
        Err(_) => MEncodeError::CodeTooLarge,
    }
}

pub(super) fn insert<'a>(
    encoded: &mut EncodedMFunc<'a>,
    ops: &[MOp],
    inst_word_off: &[u32],
    metering: Metering,
    alloc: Alloc<'a>,
) -> Result<(), MEncodeError> {
    let old = &encoded.words;
    let entry = metering.entry_words;
    if entry >= old.len() || !encoded.reloc_byte_offs.is_empty() || !encoded.table_adr_word_idxs.is_empty() {
        return Err(refuse(entry, "metered SFI requires an entry payload and local direct transfers"));
    }
    let index = |value: u32| usize::try_from(value).map_err(|_| MEncodeError::CodeTooLarge);
    let bounds = if let Some(block) = metering.bounds_trap {
        let &offset = encoded.block_word_off.get(index(block.0)?)
            .ok_or_else(|| refuse(entry, "missing metered SFI bounds trap block"))?;
        let at = index(offset)?;
        if at >= old.len() {
            return Err(refuse(at, "metered SFI bounds trap outside function"));
        }
        Some(at)
    } else {
        None
    };

    let mut starts = Vec::with_capacity_in(old.len(), alloc);
    starts.resize(old.len(), false);
    starts[entry] = true;
    for (at, &word) in old.iter().enumerate() {
        let terminal = if let Some((width, shift)) = branch_field(word) {
            let target = branch_target(word, at, old.len(), width, shift)
                .ok_or_else(|| refuse(at, "metered SFI branch leaves the function"))?;
            if Some(target) == bounds && word & 0xff00_001f == 0x5400_0002 {
                // The SLH bounds branch must stay adjacent to its CSEL and CSDB.
                false
            } else {
                starts[if target == 0 { entry } else { target }] = true;
                true
            }
        } else {
            enc_terminal(word)
        };
        if terminal {
            if let Some(next) = starts.get_mut(at + 1) {
                *next = true;
            }
        }
    }
    if let Some(bounds) = bounds {
        starts[bounds] = false;
    }

    // SUBS replaces NZCV. A region must define its own flags before consuming them.
    // Walk by final word order because machine block layout can reorder the ops.
    let mut flags = Vec::with_capacity_in(old.len(), alloc);
    flags.resize(old.len(), (false, false));
    for (op, &offset) in ops.iter().zip(inst_word_off) {
        if op.reads_flags() || op.writes_flags() {
            let at = index(offset)?;
            let slot = flags.get_mut(at)
                .ok_or_else(|| refuse(at, "metered SFI flag access outside function"))?;
            slot.0 |= op.reads_flags();
            slot.1 |= op.writes_flags();
        }
    }
    let mut flags_defined = false;
    for (at, &(reads, writes)) in flags.iter().enumerate() {
        if starts[at] {
            flags_defined = false;
        }
        if reads && !flags_defined {
            return Err(refuse(at, "metered SFI region reads NZCV from its predecessor"));
        }
        flags_defined |= writes;
    }

    let mut words = Vec::with_capacity_in(old.len(), alloc);
    let mut targets = Vec::with_capacity_in(old.len(), alloc);
    let mut payload = Vec::with_capacity_in(old.len(), alloc);
    let mut guards = Vec::new_in(alloc);
    let fuel = u32::from(constants_gen::FUEL_REG);
    for (at, &word) in old.iter().enumerate() {
        targets.push(words.len());
        if starts[at] {
            let end = (at + 1..old.len())
                .find(|&next| starts[next] || Some(next) == bounds)
                .unwrap_or(old.len());
            let mut cost = end - if at == entry { 0 } else { at };
            while cost != 0 {
                let part = cost.min(4095);
                let imm = u32::try_from(part).map_err(|_| MEncodeError::CodeTooLarge)?;
                words.push(enc::subs_imm(fuel, fuel, imm, false));
                guards.push(words.len());
                words.push(enc::b_cond(enc::Cond::Lo, 0));
                cost -= part;
            }
        }
        payload.push(words.len());
        words.push(word);
    }
    let trap = words.len();
    words.push(enc::brk(blaze_code::trap::OUT_OF_FUEL));
    for &at in &guards {
        words[at] = patch_branch(words[at], at, trap, 19, 5)?;
    }
    for (at, &word) in old.iter().enumerate() {
        if let Some((width, shift)) = branch_field(word) {
            let target = branch_target(word, at, old.len(), width, shift)
                .ok_or_else(|| refuse(at, "metered SFI branch leaves the function"))?;
            let from = payload[at];
            words[from] = patch_branch(word, from, targets[target], width, shift)?;
        }
    }
    blaze_sfi_verify::verify_aarch64_metered_blob(&words, metering.policy)
        .map_err(|error| refuse(error.word_index(), error.reason()))?;

    let byte_offset = |old: u32| {
        let at = index(old / 4)?;
        if old & 3 != 0 {
            return Err(refuse(at, "misaligned metered SFI note"));
        }
        let &word = payload.get(at)
            .ok_or_else(|| refuse(at, "metered SFI note outside function"))?;
        u32::try_from(word).map_err(|_| MEncodeError::CodeTooLarge)?
            .checked_mul(4).ok_or(MEncodeError::CodeTooLarge)
    };
    for site in &mut encoded.trap_byte_offs {
        site.byte_off = byte_offset(site.byte_off)?;
    }
    for site in &mut encoded.unwind_byte_offs {
        site.byte_off = byte_offset(site.byte_off)?;
    }
    for offset in &mut encoded.block_word_off {
        let at = index(*offset)?;
        // An empty final block can point just past the original payload.
        let target = if at == old.len() {
            trap
        } else {
            *targets.get(at).ok_or_else(|| refuse(at, "metered SFI block outside function"))?
        };
        *offset = u32::try_from(target).map_err(|_| MEncodeError::CodeTooLarge)?;
    }
    encoded.words = words;
    Ok(())
}

fn enc_terminal(word: u32) -> bool {
    word & constants_gen::AARCH64_RET_MASK == constants_gen::AARCH64_RET_BITS
        || word & constants_gen::AARCH64_BRK_MASK == constants_gen::AARCH64_BRK_BITS
        || word == constants_gen::AARCH64_HOSTCALL_BLR
}
