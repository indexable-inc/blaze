//! Shared LIR operand-traversal, type-classification, and scratch-register-order helpers
//! used across the AArch64 (`misel`), x86-64 (`x86_64`), and module (`mod`/`module`) backends.

use blaze_code::record::{
    MOST_PART_ALIGN, OWN_RELRO, PositionField, PositionPart, PositionRow, Space, Symbol, Target,
    Word,
};
use blaze_lir::func::{DataId, RefId, RefKind};
use blaze_lir::{Ty, View};
use blaze_own::{Alloc, Vec};
use blaze_tier::{Emitted, Named, Names, Outside, TierError, TierName};

/// Preferred caller-saved scratch allocation order for interprocedural register-avoidance
/// coloring (from [`super::abi::CustomCallPlan::scratch_gpr_order`] and
/// [`super::abi::CustomCallPlan::scratch_fp_order`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScratchOrder {
    pub gpr: [u8; 16],
    pub fp: [u8; 24],
}

impl ScratchOrder {
    /// Default caller-saved allocation order matching AArch64 caller-saved pools
    /// (with permanently reserved FP scratch `V29..=V31` trailing and filtered out during coloring).
    pub const DEFAULT: Self = Self {
        gpr: [9, 10, 11, 12, 13, 14, 15, 8, 0, 1, 2, 3, 4, 5, 6, 7],
        fp: [
            16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
            0, 1, 2, 3, 4, 5, 6, 7,
            29, 30, 31,
        ],
    };
}

#[inline]
fn idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(0)
}

/// Whether `ty` is a supported scalar float (`Some(false)` for `f32`, `Some(true)` for `f64`).
#[inline]
pub(crate) fn is_fp_ty(ty: Ty) -> Option<bool> {
    if ty == Ty::F32 {
        Some(false)
    } else if ty == Ty::F64 {
        Some(true)
    } else {
        None
    }
}

/// Whether `ty` is a supported 128-bit fixed SIMD vector (`<16 x i8>`, `<8 x i16>`, `<4 x i32>`,
/// `<2 x i64>`, `<4 x f32>`, `<2 x f64>`). Returns `Some((elem_size_log2, is_fp))`.
#[inline]
pub(crate) fn is_vec128_ty(ty: Ty) -> Option<(u32, bool)> {
    is_vec_bits_ty(ty, 128)
}

/// Whether `ty` is a supported 256-bit fixed SIMD vector (`<32 x i8>`, `<16 x i16>`, `<8 x i32>`,
/// `<4 x i64>`, `<8 x f32>`, `<4 x f64>`). Returns `Some((elem_size_log2, is_fp))`.
#[inline]
pub(crate) fn is_vec256_ty(ty: Ty) -> Option<(u32, bool)> {
    is_vec_bits_ty(ty, 256)
}

/// Whether `ty` is a supported 512-bit AVX-512 fixed SIMD vector (`<64 x i8>`, `<32 x i16>`,
/// `<16 x i32>`, `<8 x i64>`, `<16 x f32>`, `<8 x f64>`). Returns `Some((elem_size_log2, is_fp))`.
#[inline]
pub(crate) fn is_vec512_ty(ty: Ty) -> Option<(u32, bool)> {
    is_vec_bits_ty(ty, 512)
}

#[inline]
fn is_vec_bits_ty(ty: Ty, total_bits: u32) -> Option<(u32, bool)> {
    if ty.form() != blaze_lir::ty::Form::Vector {
        return None;
    }
    let elem = ty.elem();
    let lanes = ty.lanes();
    let ebits = elem.bits(64);
    if ebits.saturating_mul(lanes) != total_bits {
        return None;
    }
    if elem.is_float() {
        match ebits {
            32 => Some((2, true)),
            64 => Some((3, true)),
            _ => None,
        }
    } else if elem.is_int() {
        match ebits {
            8 => Some((0, false)),
            16 => Some((1, false)),
            32 => Some((2, false)),
            64 => Some((3, false)),
            _ => None,
        }
    } else {
        None
    }
}

/// Whether `ty` is a vector lane mask (`<lanes x i1>` for `lanes in {2, 4, 8, 16, 32, 64}`).
#[inline]
pub(crate) fn is_vec_mask_ty(ty: Ty) -> Option<u32> {
    if ty.form() != blaze_lir::ty::Form::Vector {
        return None;
    }
    if ty.elem() != blaze_lir::Scalar::I1 {
        return None;
    }
    let lanes = ty.lanes();
    if matches!(lanes, 2 | 4 | 8 | 16 | 32 | 64) { Some(lanes) } else { None }
}

/// Visits every value operand read by `inst` (including block-edge arguments).
pub(crate) fn for_each_use(view: &View<'_>, inst: usize, mut f: impl FnMut(u32)) {
    use blaze_lir::op::{Field, Layout, Word as Operand, walk};
    match view.op(inst).info().layout {
        Layout::None => {}
        Layout::Data(field) => {
            if field == Field::Value && let Some(&value) = view.data.get(inst) {
                f(value);
            }
        }
        Layout::Extra(fields) => {
            let (Some(&start), Some(&ty)) = (view.data.get(inst), view.tys.get(inst)) else {
                return;
            };
            let Some(words) = view.extra.get(idx(start)..) else {
                return;
            };
            // Selection uses verified LIR. Like cfg::for_each_succ, stop at a malformed
            // operand if given a truncated view. The visitor itself never fails.
            let _ = walk::<()>(words, fields, Ty(ty), view.tys, &mut |word| {
                if let Operand::Value(value) = word {
                    f(value);
                }
                Ok(())
            });
        }
    }
}

/// Adapts LIR successor IDs to the selector and layout's slice indices.
#[inline]
pub(super) fn for_each_succ(view: &View<'_>, block: usize, mut f: impl FnMut(usize)) {
    if let Ok(src) = u32::try_from(block) {
        blaze_lir::cfg::for_each_succ(view, src, |dst| f(idx(dst)));
    }
}

/// Visits every CFG edge target `(target_block, args_start, args_len)` of terminator `inst`.
pub(crate) fn for_each_edge(view: &View<'_>, inst: usize, mut f: impl FnMut(u32, usize, usize)) {
    use blaze_lir::op::{Field, Layout};
    let op = view.op(inst);
    let Layout::Extra(fields) = op.info().layout else {
        return;
    };
    let words = view.extra;
    let Some(&data_at) = view.data.get(inst) else {
        return;
    };
    let mut at = idx(data_at);
    let mut scrutinee = None;
    for &field in fields {
        match field {
            Field::Value => {
                let Some(&w) = words.get(at) else {
                    return;
                };
                scrutinee = Some(w);
                at += 1;
            }
            Field::Block => {
                let Some(&w) = words.get(at) else {
                    return;
                };
                f(w, 0, 0);
                at += 1;
            }
            Field::Imm
            | Field::Offset
            | Field::IntCond
            | Field::FloatCond
            | Field::Rmw
            | Field::Ref
            | Field::Sig
            | Field::Slot
            | Field::Intrinsic
            | Field::Asm => at += 1,
            Field::Target => {
                let (Some(&block), Some(&n_raw)) = (words.get(at), words.get(at + 1)) else {
                    return;
                };
                let n = idx(n_raw);
                f(block, at + 2, n);
                at += 2 + n;
            }
            Field::Values | Field::Blocks | Field::Mask => {
                let Some(&n_raw) = words.get(at) else {
                    return;
                };
                let n = idx(n_raw);
                if field == Field::Blocks {
                    let Some(labels) = words.get(at + 1..at + 1 + n) else {
                        return;
                    };
                    for &label in labels {
                        f(label, 0, 0);
                    }
                }
                at += 1 + n;
            }
            Field::Const => {
                let Some(&ty_raw) = view.tys.get(inst) else {
                    return;
                };
                at += idx(Ty(ty_raw).const_words());
            }
            Field::Cases => {
                let width = scrutinee
                    .and_then(|it: u32| view.tys.get(idx(it)).copied())
                    .map_or(0, |ty_raw| idx(Ty(ty_raw).const_words()));
                let Some(&n_raw) = words.get(at) else {
                    return;
                };
                let n = idx(n_raw);
                at += 1;
                for _ in 0..n {
                    at += width;
                    let (Some(&block), Some(&n_raw)) = (words.get(at), words.get(at + 1)) else {
                        return;
                    };
                    let n = idx(n_raw);
                    f(block, at + 2, n);
                    at += 2 + n;
                }
            }
        }
    }
}

/// Resolves an external symbol reference into `out.targets` (and `out.text`/`out.names` for C names).
pub(super) fn resolve_outside_emitted<'a>(
    names: &dyn Names,
    of: Outside,
    space: Space,
    allow_c_name: bool,
    out: &mut Emitted<'a>,
    inst: usize,
) -> Result<u32, TierError> {
    const TIER: TierName = TierName::Optimizer;
    let u32_of = |v: usize| u32::try_from(v).unwrap_or(u32::MAX);
    match names.name(of) {
        Some(Named::Symbol(symbol)) => {
            let idx = u32_of(out.targets.len());
            out.targets.push(Target { space, symbol });
            Ok(idx)
        }
        Some(Named::C(name)) => {
            if !allow_c_name {
                return Err(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "C name for non-func/static",
                });
            }
            let sym = Symbol::of_name(name);
            let start = u32_of(out.text.len());
            out.text.extend_from_slice(name.as_bytes());
            out.names.push((sym, start, u32_of(name.len())));
            let idx = u32_of(out.targets.len());
            out.targets.push(Target { space: Space::Outside, symbol: sym });
            Ok(idx)
        }
        Some(Named::WeakC(name)) => {
            if !allow_c_name {
                return Err(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "C name for non-func/static",
                });
            }
            let sym = Symbol::of_name(name);
            let start = u32_of(out.text.len());
            out.text.extend_from_slice(name.as_bytes());
            out.names.push((sym, start, u32_of(name.len())));
            let idx = u32_of(out.targets.len());
            out.targets.push(Target { space: Space::WeakOutside, symbol: sym });
            Ok(idx)
        }
        None => Err(TierError::NoName { tier: TIER, of }),
    }
}

/// Emitted records append targets directly. Both selectors intern them, but the direct
/// sink preserves the builder's packed bytes, including empty rows and slot contents.
pub(super) enum DataOutput<'b, 'a> {
    Emitted(&'b mut Emitted<'a>),
    Selected(&'b mut super::misel::RelroData<'a>, &'b mut super::misel::TargetTable<'a>),
    Direct(&'b mut super::misel::RelroData<'a>, &'b mut super::misel::TargetTable<'a>),
}

impl DataOutput<'_, '_> {
    fn place_positions(
        &mut self,
        tables: &blaze_lir::LirTablesView<'_>,
        row: DataId,
        start: u32,
    ) -> Result<(), DataError> {
        let (bytes, positions, direct) = match self {
            Self::Emitted(o) => (&mut o.relro, &mut o.position_slots, false),
            Self::Selected(o, _) => (&mut o.relro, &mut o.position_slots, false),
            Self::Direct(o, _) => (&mut o.relro, &mut o.position_slots, true),
        };
        for p in tables.data_positions_of(row) {
            let field = match blaze_lir::PositionField::from_word(p.field) {
                Some(blaze_lir::PositionField::Line) => PositionField::Line,
                Some(blaze_lir::PositionField::Col) => PositionField::Col,
                None if direct => continue,
                None => return Err(DataError::Unsupported("unknown data position field")),
            };
            let at = if direct {
                start.saturating_add(p.offset)
            } else {
                let at = start.checked_add(p.offset).ok_or_else(|| data_too_large("relro position offset"))?;
                let begin = usize::try_from(at).map_err(|_| data_too_large("relro position offset"))?;
                let slot = bytes.get_mut(begin..begin.saturating_add(4))
                    .ok_or(DataError::Unsupported("data position past row end"))?;
                slot.fill(0);
                at
            };
            positions.push(PositionRow {
                part: PositionPart::Relro,
                at,
                item: p.item_key(),
                site: p.site,
                field,
            });
        }
        Ok(())
    }

    fn push_word(&mut self, word: Word) {
        match self {
            Self::Emitted(out) => out.words.push(word),
            Self::Selected(out, _) | Self::Direct(out, _) => out.words.push(word),
        }
    }
}

/// Keep a malformed input distinct from a target-resolution failure, even when the
/// latter is itself a tier refusal (for example a C name for a vtable).
pub(super) enum DataError {
    Unsupported(&'static str),
    Tier(TierError),
}

fn data_too_large(what: &'static str) -> DataError {
    DataError::Tier(TierError::TooLarge { tier: TierName::Optimizer, what })
}

impl DataError {
    pub(super) fn into_tier(self, inst: usize) -> TierError {
        match self {
            Self::Unsupported(what) => TierError::Refused {
                tier: TierName::Optimizer,
                inst: u32::try_from(inst).ok(),
                what,
            },
            Self::Tier(err) => err,
        }
    }
}

pub(super) fn place_data_row<'a>(
    root_row: u32,
    view: &View<'_>,
    names: &dyn Names,
    offsets: &mut [Option<u32>],
    out: &mut Emitted<'a>,
    inst: usize,
    alloc: Alloc<'a>,
) -> Result<u32, TierError> {
    place_data_rows(root_row, &view.tables(), names, offsets, DataOutput::Emitted(out), inst, alloc)
        .map_err(|err| err.into_tier(inst))
}

/// Publish each row's offset before queuing its outgoing edges so cycles terminate.
/// Internal pointer words follow all outside words, in discovery order.
pub(super) fn place_data_rows<'a>(
    root: u32,
    tables: &blaze_lir::LirTablesView<'_>,
    names: &dyn Names,
    offsets: &mut [Option<u32>],
    mut out: DataOutput<'_, 'a>,
    inst: usize,
    alloc: Alloc<'a>,
) -> Result<u32, DataError> {
    use DataError::{Tier, Unsupported};
    use DataOutput::{Direct, Emitted, Selected};

    let direct = matches!(&out, Direct(..));
    let root = DataId(root);
    if let Some(off) = offsets.get(root.index()).copied().flatten() {
        return Ok(off);
    }
    let mut queue: Vec<DataId, Alloc<'a>> = Vec::new_in(alloc);
    let mut pending: Vec<(u32, DataId, i64), Alloc<'a>> = Vec::new_in(alloc);
    queue.push(root);
    let mut cursor = 0usize;
    while let Some(&row) = queue.get(cursor) {
        cursor += 1;
        let data = tables.datas.get(row.index()).ok_or(Unsupported("missing data row"))?;
        let slot = offsets.get_mut(row.index()).ok_or(Unsupported("missing data relro offset"))?;
        if slot.is_some() {
            continue;
        }
        let Some(pow) = u8::try_from(data.align).ok().filter(|&a| a <= MOST_PART_ALIGN) else {
            return Err(Unsupported("data align > 4 KiB"));
        };
        let (bytes, align_pow) = match &mut out {
            Emitted(o) => (&mut o.relro, &mut o.relro_align),
            Selected(o, _) | Direct(o, _) => (&mut o.relro, &mut o.relro_align),
        };
        let align = 1u32 << u32::from(pow);
        let align = if direct { align } else { align.max(8) };
        let relocs = tables.data_relocs_of(row);
        let size_error = if direct { "relro" } else { "relro bytes" };
        let cur = u32::try_from(bytes.len()).map_err(|_| data_too_large(size_error))?;
        let mut start = super::misel::align_up_u32(cur, align).ok_or_else(|| data_too_large(size_error))?;
        // Word.at must be 8-aligned. A packed row can put the first pointer
        // at a nonzero byte offset, so align the pointer, preserving row alignment.
        if direct && let Some(first) = relocs.first() {
            let at = start.checked_add(first.offset).ok_or_else(|| data_too_large("relro word offset"))?;
            let padding = (8 - at % 8) % 8;
            if padding % align != 0 {
                return Err(Unsupported("invalid data reloc offset"));
            }
            start = start.checked_add(padding).ok_or_else(|| data_too_large(size_error))?;
        }
        for _ in cur..start {
            bytes.push(0);
        }
        *align_pow = (*align_pow).max(pow);
        let payload = tables.data_bytes_of(row);
        if !direct && payload.is_empty() {
            bytes.extend_from_slice(&[0; 8]);
        } else {
            bytes.extend_from_slice(payload);
        }
        *slot = Some(start);

        if !direct {
            out.place_positions(tables, row, start)?;
        }
        for r in relocs {
            let at = start.checked_add(r.offset).ok_or_else(|| data_too_large("relro word offset"))?;
            if at % 8 != 0 || u64::from(r.offset) + 8 > u64::from(data.bytes_len) {
                return Err(Unsupported("invalid data reloc offset"));
            }
            if !direct {
                let begin = usize::try_from(at).map_err(|_| data_too_large("relro word offset"))?;
                let bytes = match &mut out {
                    Emitted(o) => &mut o.relro,
                    Selected(o, _) | Direct(o, _) => &mut o.relro,
                };
                let slot = bytes.get_mut(begin..begin.saturating_add(8))
                    .ok_or(Unsupported("invalid data reloc offset"))?;
                slot.fill(0);
            }
            let target = tables.refs.get(RefId(r.target).index())
                .ok_or(Unsupported("data reloc target out of bounds"))?;
            let place = target.place;
            let (of, space, allow_c) = match RefKind::from_word(target.kind) {
                Some(RefKind::Static) => (Outside::Static(place), Space::Static, true),
                Some(RefKind::Vtable) => (Outside::Vtable(place), Space::Vtable, false),
                Some(RefKind::Func) => (Outside::Func(place), Space::Func, true),
                Some(RefKind::Data) => {
                    let next = DataId(place);
                    if offsets.get(next.index()).copied().flatten().is_none() {
                        queue.push(next);
                    }
                    pending.push((at, next, r.addend));
                    continue;
                }
                Some(RefKind::Tls) | None => {
                    let what = if direct { "unsupported reloc in data row" } else { "tls reloc in data" };
                    return Err(Unsupported(what));
                }
            };
            let target = match &mut out {
                Emitted(o) => resolve_outside_emitted(names, of, space, allow_c, o, inst),
                Selected(_, targets) | Direct(_, targets) => {
                    targets.intern_outside(of, space, allow_c, names, inst)
                }
            }.map_err(Tier)?;
            out.push_word(Word { at, target, addend: r.addend });
        }
        if direct {
            out.place_positions(tables, row, start)?;
        }
    }
    for &(at, row, addend) in pending.iter() {
        let off = offsets.get(row.index()).copied().flatten()
            .ok_or(Unsupported("missing data relro offset"))?;
        // Match the record placer's wrapping address arithmetic in every tier.
        let addend = i64::from(off).wrapping_add(addend);
        out.push_word(Word { at, target: OWN_RELRO, addend });
    }
    offsets.get(root.index()).copied().flatten().ok_or(Unsupported(
        if direct { "data placement failed" } else { "missing root data relro offset" },
    ))
}
