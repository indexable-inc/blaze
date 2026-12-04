//! Relocatable object & remark ingestion: Mach-O / ELF bytes (parsed via
//! `blaze_native::object::read`) + YAML optimization remarks -> `Emitted<'a>` ->
//! `blaze_tier::record::seal` (`bzcode10`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit `Alloc`. Every unsupported
//! section, relocation kind, unwind encoding, or unknown symbol is refused by name (Rule 3).

#![blaze::sans_io]

use blaze_code::{
    record::{
        LEAST_CODE_ALIGN, LEAST_RELRO_ALIGN, MOST_PART_ALIGN, OWN_CODE, OWN_RELRO, PositionField, PositionPart,
        PositionRow, Space, Symbol, Target, Word,
    },
    unwind::Frame,
};
use blaze_lir::{func::PositionField as LirPositionField, legalize::SoftFloat};
use blaze_native::{
    Platform,
    object::{self, Def, ReadError, RelocKind as ObjRelocKind, RelocTo, SectionKind},
};
use blaze_own::{AVec, Alloc, Vec, planted::Planted};
use blaze_run::{parent::Read, tier::Inlined};
use blaze_tier::{
    Arch, Emitted, Machine, Named, Names, Os, Outside, Reloc, RelocKind,
    record::{FormError, Sealed, seal},
};

use crate::{
    lower::{BindingKind, LowerMap},
    plant::OptPlant,
    remarks::{OfferedEntry, RemarksError, parse_inlined_remarks_planted},
};

/// Output of one optimizing compile: an [`Emitted`] code record ready for sealing, optional
/// simplified LLVM bitcode for downstream offer sets, and the sorted inlined callee list.
pub struct CompileOutput<'a> {
    pub emitted: Emitted<'a>,
    pub bitcode: AVec<'a, u8>,
    pub inlined: AVec<'a, Inlined>,
}

/// Why object or remark ingestion was refused (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IngestError {
    UnsupportedMachine(Machine),
    Object(ReadError),
    Remarks(RemarksError),
    MissingRootSymbol,
    RootNotInCode,
    RootNotAtZero { offset: u64 },
    ForbiddenSection { kind: SectionKind },
    AlignmentTooLarge { align_log2: u8 },
    PartTooLarge { part: &'static str },
    UnsupportedReloc { kind: ObjRelocKind, at: u32 },
    UnsupportedRelroReloc { kind: ObjRelocKind, at: u32 },
    MisalignedRelroWord { at: u32 },
    UnsupportedSymbolDef,
    UnknownSymbol,
    MissingName(Outside),
    InvalidCNameTarget(Outside),
    UnsupportedUnwind { encoding: u32 },
    MissingDataPositionSymbol { data_row: u32 },
    BadPositionSlot { data_row: u32, offset: u32 },
    Seal(FormError),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    None,
    Code,
    Relro,
}

#[derive(Clone, Copy)]
struct PlacedSection {
    part: Part,
    offset: u32,
}

/// Ingests `obj_bytes` (Mach-O or ELF) and `remarks_bytes` (YAML) using `map` and `names`,
/// returning a [`CompileOutput`] whose `emitted` is ready for [`blaze_tier::record::seal`].
pub fn ingest_object<'a>(
    machine: Machine,
    obj_bytes: &[u8],
    remarks_bytes: &[u8],
    bitcode_bytes: &[u8],
    map: &LowerMap<'_>,
    names: &dyn Names,
    alloc: Alloc<'a>,
) -> Result<CompileOutput<'a>, IngestError> {
    ingest_object_planted(
        machine,
        obj_bytes,
        remarks_bytes,
        bitcode_bytes,
        map,
        names,
        blaze_own::planted::NoPlant,
        alloc,
    )
}

/// Planted-bug seam of [`ingest_object`] for stale-code controls.
#[allow(clippy::too_many_arguments)]
pub fn ingest_object_planted<'a, P: Planted<OptPlant>>(
    machine: Machine,
    obj_bytes: &[u8],
    remarks_bytes: &[u8],
    bitcode_bytes: &[u8],
    map: &LowerMap<'_>,
    names: &dyn Names,
    plant: P,
    alloc: Alloc<'a>,
) -> Result<CompileOutput<'a>, IngestError> {
    let platform = match (machine.arch, machine.os) {
        (Arch::Arm64, Os::MacOs) => Platform::MacosArm64,
        (Arch::Arm64, Os::Linux) => Platform::LinuxArm64,
        (Arch::X86_64, Os::Linux) => Platform::LinuxX86_64,
        _ => return Err(IngestError::UnsupportedMachine(machine)),
    };

    let obj = object::read(platform, obj_bytes, alloc).map_err(IngestError::Object)?;

    // 1. Locate root function symbol (`__bz_root`, with leading `_` on Mach-O).
    let (root_sec, root_off) = find_defined_symbol(&obj, machine.os, map.root_symbol.as_bytes())
        .ok_or(IngestError::MissingRootSymbol)?;
    if obj.sections.get(root_sec as usize).map(|s| s.kind) != Some(SectionKind::Code) {
        return Err(IngestError::RootNotInCode);
    }
    if root_off != 0 {
        return Err(IngestError::RootNotAtZero { offset: root_off });
    }

    let mut emitted = Emitted::new_in(alloc);
    emitted.code_align = LEAST_CODE_ALIGN;
    emitted.relro_align = LEAST_RELRO_ALIGN;

    let mut placed: AVec<'a, PlacedSection> =
        Vec::from_elem_in(PlacedSection { part: Part::None, offset: 0 }, obj.sections.len(), alloc);

    // 2. Place root's code section first at offset 0.
    place_section(&obj, root_sec as usize, Part::Code, &mut emitted, &mut placed)?;

    // 3. Classify and place remaining sections deterministically in section index order.
    for (sec_idx, sec) in obj.sections.iter().enumerate() {
        if sec_idx == root_sec as usize {
            continue;
        }
        match sec.kind {
            SectionKind::Code => {
                place_section(&obj, sec_idx, Part::Code, &mut emitted, &mut placed)?;
            }
            SectionKind::ReadOnly | SectionKind::CStrings => {
                let rstart = sec.relocs.start as usize;
                let rend = sec.relocs.end as usize;
                let has_abs64 = obj.relocs[rstart..rend].iter().any(|r| r.kind == ObjRelocKind::Abs64);
                let part = if has_abs64 { Part::Relro } else { Part::Code };
                place_section(&obj, sec_idx, part, &mut emitted, &mut placed)?;
            }
            SectionKind::CompactUnwind | SectionKind::EhFrame | SectionKind::ExceptTable | SectionKind::Skip => {}
            other => {
                if sec.size > 0 {
                    return Err(IngestError::ForbiddenSection { kind: other });
                }
            }
        }
    }

    // 4. Translate relocations for all placed sections.
    let mut surviving_func_places: AVec<'a, u32> = Vec::new_in(alloc);
    for (sec_idx, sec) in obj.sections.iter().enumerate() {
        let place = placed[sec_idx];
        if place.part == Part::None {
            continue;
        }
        let rstart = sec.relocs.start as usize;
        let rend = sec.relocs.end as usize;
        for reloc in &obj.relocs[rstart..rend] {
            let at = place.offset.checked_add(reloc.offset).ok_or(IngestError::PartTooLarge { part: "reloc offset" })?;
            let (target_idx, addend) = resolve_reloc_target(
                &obj,
                machine.os,
                reloc.to,
                reloc.addend,
                placed.as_slice(),
                map,
                names,
                &mut emitted,
                &mut surviving_func_places,
            )?;

            match place.part {
                Part::Code => {
                    let kind = map_code_reloc_kind(reloc.kind, at)?;
                    emitted.relocs.push(Reloc { at, in_relro: false, kind, target: target_idx, addend });
                }
                Part::Relro => {
                    if reloc.kind != ObjRelocKind::Abs64 {
                        return Err(IngestError::UnsupportedRelroReloc { kind: reloc.kind, at });
                    }
                    if at % 8 != 0 {
                        return Err(IngestError::MisalignedRelroWord { at });
                    }
                    emitted.words.push(Word { at, target: target_idx, addend });
                }
                Part::None => {}
            }
        }
    }
    // `blaze_tier::record::seal` requires `relocs` sorted by `(at, in_relro)`.
    emitted.relocs.sort_unstable_by_key(|r| (r.at, r.in_relro));

    // 5. Map LIR `data_positions` into `Emitted::position_slots`.
    for dp in map.data_positions.iter() {
        let mut sym_name = Vec::new_in(alloc);
        sym_name.extend_from_slice(b"__bz_d");
        push_u32_ascii(&mut sym_name, dp.data_row);
        let Some((sec_idx, sym_off)) = find_defined_symbol(&obj, machine.os, sym_name.as_slice()) else {
            return Err(IngestError::MissingDataPositionSymbol { data_row: dp.data_row });
        };
        let place = placed[sec_idx as usize];
        let part = match place.part {
            Part::Code => PositionPart::Code,
            Part::Relro => PositionPart::Relro,
            Part::None => return Err(IngestError::MissingDataPositionSymbol { data_row: dp.data_row }),
        };
        let sym_off32 = u32::try_from(sym_off).map_err(|_| IngestError::PartTooLarge { part: "data symbol" })?;
        let slot_at = place
            .offset
            .checked_add(sym_off32)
            .and_then(|v| v.checked_add(dp.rec.offset))
            .ok_or(IngestError::BadPositionSlot { data_row: dp.data_row, offset: dp.rec.offset })?;
        let bytes = match part {
            PositionPart::Code => emitted.code.as_slice(),
            PositionPart::Relro => emitted.relro.as_slice(),
        };
        if slot_at % 4 != 0 || bytes.get(slot_at as usize..slot_at as usize + 4) != Some(&[0; 4]) {
            return Err(IngestError::BadPositionSlot { data_row: dp.data_row, offset: dp.rec.offset });
        }
        let field = match LirPositionField::from_word(dp.rec.field) {
            Some(LirPositionField::Line) => PositionField::Line,
            Some(LirPositionField::Col) => PositionField::Col,
            None => return Err(IngestError::BadPositionSlot { data_row: dp.data_row, offset: dp.rec.offset }),
        };
        emitted.position_slots.push(PositionRow {
            part,
            at: slot_at,
            item: dp.rec.item_key(),
            site: dp.rec.site,
            field,
        });
    }

    // 6. Decode compact unwind frame (Mach-O ARM64).
    if platform == Platform::MacosArm64 {
        for row in obj.unwind.iter() {
            if row.function.section == root_sec && row.function.offset == root_off {
                emitted.unwind_frame = decode_macho_arm64_unwind(row.encoding)?;
                break;
            }
        }
    }

    // 7. Parse YAML optimization remarks strictly and build exact `Emitted::reads`.
    let mut offered_entries: AVec<'a, OfferedEntry<'_>> = Vec::with_capacity_in(map.offered.len(), alloc);
    for meta in map.offered.iter() {
        offered_entries.push(OfferedEntry {
            instance: meta.instance,
            code: meta.code,
            symbol: meta.symbol.as_str(),
        });
    }
    let parsed_remarks = parse_inlined_remarks_planted(remarks_bytes, offered_entries.as_slice(), plant, alloc)
        .map_err(IngestError::Remarks)?;

    let mut reads = parsed_remarks.reads;
    for &place in surviving_func_places.iter() {
        if let Some(&(_, cf)) = map.callee_facts.iter().find(|&&(p, _)| p == place) {
            reads.push(Read { fact: cf.fact_id, digest: cf.fact_digest });
        }
    }
    reads.sort_unstable();
    reads.dedup();
    emitted.reads = reads;

    let bitcode = Vec::from_slice_in(bitcode_bytes, alloc);
    Ok(CompileOutput { emitted, bitcode, inlined: parsed_remarks.inlined })
}

/// Convenience helper: ingests and seals straight into a `bzcode10` [`Sealed`] record.
#[allow(clippy::too_many_arguments)]
pub fn ingest_and_seal<'a>(
    machine: Machine,
    obj_bytes: &[u8],
    remarks_bytes: &[u8],
    bitcode_bytes: &[u8],
    map: &LowerMap<'_>,
    names: &dyn Names,
    alloc: Alloc<'a>,
) -> Result<(Sealed<'a>, AVec<'a, u8>, AVec<'a, Inlined>), IngestError> {
    let out = ingest_object(machine, obj_bytes, remarks_bytes, bitcode_bytes, map, names, alloc)?;
    let sealed = seal(out.emitted).map_err(IngestError::Seal)?;
    Ok((sealed, out.bitcode, out.inlined))
}

fn place_section(
    obj: &object::Object<'_>,
    sec_idx: usize,
    part: Part,
    emitted: &mut Emitted<'_>,
    placed: &mut [PlacedSection],
) -> Result<(), IngestError> {
    let sec = &obj.sections[sec_idx];
    if sec.align_log2 > MOST_PART_ALIGN {
        return Err(IngestError::AlignmentTooLarge { align_log2: sec.align_log2 });
    }
    let align = 1usize << usize::from(sec.align_log2);
    let (buf, part_align, part_name) = match part {
        Part::Code => (&mut emitted.code, &mut emitted.code_align, "code"),
        Part::Relro => (&mut emitted.relro, &mut emitted.relro_align, "relro"),
        Part::None => return Ok(()),
    };
    if sec.align_log2 > *part_align {
        *part_align = sec.align_log2;
    }
    let padded = align_up(buf.len(), align).ok_or(IngestError::PartTooLarge { part: part_name })?;
    let pad_bytes = padded - buf.len();
    for _ in 0..pad_bytes {
        buf.push(0);
    }
    let offset = u32::try_from(buf.len()).map_err(|_| IngestError::PartTooLarge { part: part_name })?;
    buf.extend_from_slice(sec.bytes);
    if (sec.bytes.len() as u64) < sec.size {
        let extra = usize::try_from(sec.size - sec.bytes.len() as u64)
            .map_err(|_| IngestError::PartTooLarge { part: part_name })?;
        for _ in 0..extra {
            buf.push(0);
        }
    }
    placed[sec_idx] = PlacedSection { part, offset };
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn resolve_reloc_target(
    obj: &object::Object<'_>,
    os: Os,
    to: RelocTo,
    addend: i64,
    placed: &[PlacedSection],
    map: &LowerMap<'_>,
    names: &dyn Names,
    emitted: &mut Emitted<'_>,
    surviving_func_places: &mut AVec<'_, u32>,
) -> Result<(u32, i64), IngestError> {
    match to {
        RelocTo::Section(sec_idx) => {
            let place = placed.get(sec_idx as usize).copied().ok_or(IngestError::UnknownSymbol)?;
            let own = match place.part {
                Part::Code => OWN_CODE,
                Part::Relro => OWN_RELRO,
                Part::None => return Err(IngestError::UnknownSymbol),
            };
            Ok((own, i64::from(place.offset).wrapping_add(addend)))
        }
        RelocTo::Symbol(sym_idx) => {
            let sym = obj.symbols.get(sym_idx as usize).ok_or(IngestError::UnknownSymbol)?;
            match sym.def {
                Def::In { section, offset } => {
                    let place = placed.get(section as usize).copied().ok_or(IngestError::UnknownSymbol)?;
                    let own = match place.part {
                        Part::Code => OWN_CODE,
                        Part::Relro => OWN_RELRO,
                        Part::None => return Err(IngestError::UnknownSymbol),
                    };
                    let total = i64::from(place.offset)
                        .wrapping_add(offset as i64)
                        .wrapping_add(addend);
                    Ok((own, total))
                }
                Def::Undefined => {
                    let logical = strip_platform_prefix(os, sym.name);
                    let target = resolve_external_symbol(logical, map, names, emitted, surviving_func_places)?;
                    let idx = push_target(emitted, target);
                    Ok((idx, addend))
                }
                Def::Common { .. } | Def::Absolute(_) => Err(IngestError::UnsupportedSymbolDef),
            }
        }
    }
}

fn resolve_external_symbol(
    logical: &[u8],
    map: &LowerMap<'_>,
    names: &dyn Names,
    emitted: &mut Emitted<'_>,
    surviving_func_places: &mut AVec<'_, u32>,
) -> Result<Target, IngestError> {
    let name_str = core::str::from_utf8(logical).map_err(|_| IngestError::UnknownSymbol)?;

    // 1. Check `LowerMap` bindings first (exact deterministic mapping).
    if let Some(binding) = map.bindings.iter().find(|b| b.ir_name.as_str() == name_str) {
        return match binding.kind {
            BindingKind::Outside(of) => {
                if let Outside::Func(place) = of {
                    surviving_func_places.push(place);
                }
                resolve_outside(of, names, emitted)
            }
            BindingKind::Offered { func_place, .. } => {
                surviving_func_places.push(func_place);
                resolve_outside(Outside::Func(func_place), names, emitted)
            }
            BindingKind::CSymbol(cname) => Ok(record_c_target(emitted, cname, false)),
            BindingKind::Personality => Ok(record_c_target(emitted, "rust_eh_personality", false)),
            BindingKind::OwnData(_) => Err(IngestError::UnknownSymbol),
        };
    }

    // 2. Soft-float compiler_builtins routines introduced by LLVM (`__addtf3`, etc.).
    let routines = names.routines();
    for sf in SoftFloat::ALL {
        if sf.symbol() == name_str {
            if let Some(place) = routines.place(sf) {
                return resolve_outside(Outside::Func(place), names, emitted);
            }
            return Err(IngestError::UnknownSymbol);
        }
    }

    // 3. Standard C library intrinsics LLVM codegen may lower bulk ops to.
    if matches!(name_str, "memcpy" | "memmove" | "memset" | "memcmp" | "bzero" | "bcmp" | "__bzero") {
        return Ok(record_c_target(emitted, name_str, false));
    }

    Err(IngestError::UnknownSymbol)
}

fn resolve_outside(of: Outside, names: &dyn Names, emitted: &mut Emitted<'_>) -> Result<Target, IngestError> {
    let named = names.name(of).ok_or(IngestError::MissingName(of))?;
    match named {
        Named::Symbol(symbol) => {
            let space = match of {
                Outside::Func(_) | Outside::TlsGetter => Space::Func,
                Outside::Static(_) | Outside::TlsDesc => Space::Static,
                Outside::Vtable(_) => Space::Vtable,
                Outside::Tls(_) => Space::Tls,
            };
            Ok(Target { space, symbol })
        }
        Named::C(cname) => {
            if !matches!(of, Outside::Func(_) | Outside::Static(_) | Outside::TlsGetter | Outside::TlsDesc) {
                return Err(IngestError::InvalidCNameTarget(of));
            }
            Ok(record_c_target(emitted, cname, false))
        }
        Named::WeakC(cname) => {
            if !matches!(of, Outside::Func(_) | Outside::Static(_)) {
                return Err(IngestError::InvalidCNameTarget(of));
            }
            Ok(record_c_target(emitted, cname, true))
        }
    }
}

fn record_c_target(emitted: &mut Emitted<'_>, cname: &str, weak: bool) -> Target {
    let symbol = Symbol::of_name(cname);
    if !emitted.names.iter().any(|&(s, _, _)| s == symbol) {
        let start = emitted.text.len() as u32;
        emitted.text.extend_from_slice(cname.as_bytes());
        emitted.names.push((symbol, start, cname.len() as u32));
    }
    let space = if weak { Space::WeakOutside } else { Space::Outside };
    Target { space, symbol }
}

fn push_target(emitted: &mut Emitted<'_>, target: Target) -> u32 {
    if let Some(pos) = emitted.targets.iter().position(|&t| t == target) {
        return pos as u32;
    }
    let idx = emitted.targets.len() as u32;
    emitted.targets.push(target);
    idx
}

fn map_code_reloc_kind(kind: ObjRelocKind, at: u32) -> Result<RelocKind, IngestError> {
    match kind {
        ObjRelocKind::Branch26 => Ok(RelocKind::Branch26),
        ObjRelocKind::Page21 => Ok(RelocKind::Page21),
        ObjRelocKind::PageOff12 { scale_log2 } => Ok(RelocKind::PageOff12 { scale: scale_log2 }),
        ObjRelocKind::GotPage21 => Ok(RelocKind::GotPage21),
        ObjRelocKind::GotPageOff12 => Ok(RelocKind::GotPageOff12),
        ObjRelocKind::Plt32 | ObjRelocKind::Rel32 => Ok(RelocKind::Pc32),
        ObjRelocKind::GotPcRel32 => Ok(RelocKind::GotPc32),
        other => Err(IngestError::UnsupportedReloc { kind: other, at }),
    }
}

/// Decodes Mach-O ARM64 `__LD,__compact_unwind` encoding into `blaze_code::unwind::Frame`.
fn decode_macho_arm64_unwind(encoding: u32) -> Result<Option<Frame>, IngestError> {
    const MODE_MASK: u32 = 0x0f00_0000;
    const MODE_FRAMELESS: u32 = 0x0200_0000;
    const MODE_DWARF: u32 = 0x0300_0000;
    const MODE_FRAME: u32 = 0x0400_0000;

    if encoding == 0 {
        return Ok(None);
    }
    match encoding & MODE_MASK {
        MODE_FRAME => Ok(Some(Frame {
            x_pairs: (encoding & 0x1f) as u8,
            d_pairs: ((encoding >> 8) & 0xf) as u8,
        })),
        MODE_FRAMELESS => Ok(None),
        MODE_DWARF | _ => Err(IngestError::UnsupportedUnwind { encoding }),
    }
}

fn find_defined_symbol(obj: &object::Object<'_>, os: Os, logical: &[u8]) -> Option<(u32, u64)> {
    for sym in obj.symbols.iter() {
        if strip_platform_prefix(os, sym.name) == logical {
            if let Def::In { section, offset } = sym.def {
                return Some((section, offset));
            }
        }
    }
    None
}

fn strip_platform_prefix(os: Os, name: &[u8]) -> &[u8] {
    match os {
        Os::MacOs => name.strip_prefix(b"_").unwrap_or(name),
        Os::Linux | Os::Device => name,
    }
}

fn align_up(v: usize, align: usize) -> Option<usize> {
    let rem = v % align;
    if rem == 0 { Some(v) } else { v.checked_add(align - rem) }
}

fn push_u32_ascii(out: &mut AVec<'_, u8>, mut v: u32) {
    if v == 0 {
        out.push(b'0');
        return;
    }
    let mut buf = [0u8; 10];
    let mut i = buf.len();
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    out.extend_from_slice(&buf[i..]);
}
