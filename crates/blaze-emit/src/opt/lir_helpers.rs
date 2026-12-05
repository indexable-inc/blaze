//! Shared LIR operand-traversal, type-classification, and scratch-register-order helpers
//! used across the AArch64 (`misel`), x86-64 (`x86_64`), and module (`mod`/`module`) backends.

use blaze_lir::{Ty, View};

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
    use blaze_lir::op::{Field, Layout};
    let op = view.op(inst);
    match op.info().layout {
        Layout::None => {}
        Layout::Data(Field::Value) => {
            if let Some(&v) = view.data.get(inst) {
                f(v);
            }
        }
        Layout::Data(_) => {}
        Layout::Extra(fields) => {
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
                        f(w);
                        at += 1;
                    }
                    Field::Block
                    | Field::Imm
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
                        let Some(&n_raw) = words.get(at + 1) else {
                            return;
                        };
                        let n = idx(n_raw);
                        if let Some(args) = words.get(at + 2..at + 2 + n) {
                            for &v in args {
                                f(v);
                            }
                        }
                        at += 2 + n;
                    }
                    Field::Values => {
                        let Some(&n_raw) = words.get(at) else {
                            return;
                        };
                        let n = idx(n_raw);
                        if let Some(vals) = words.get(at + 1..at + 1 + n) {
                            for &v in vals {
                                f(v);
                            }
                        }
                        at += 1 + n;
                    }
                    Field::Blocks | Field::Mask => {
                        let Some(&n_raw) = words.get(at) else {
                            return;
                        };
                        let n = idx(n_raw);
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
                            let Some(&argc_raw) = words.get(at + 1) else {
                                return;
                            };
                            let argc = idx(argc_raw);
                            if let Some(args) = words.get(at + 2..at + 2 + argc) {
                                for &v in args {
                                    f(v);
                                }
                            }
                            at += 2 + argc;
                        }
                    }
                }
            }
        }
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
fn resolve_outside_emitted<'a>(
    names: &dyn crate::Names,
    of: crate::Outside,
    space: blaze_code::record::Space,
    allow_c_name: bool,
    out: &mut crate::Emitted<'a>,
    inst: usize,
) -> Result<u32, crate::TierError> {
    use blaze_code::record::{Space, Symbol, Target};
    use crate::{Named, TierError, TierName};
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

/// Places a `Data` row (and any transitively referenced `Data` rows) into `out.relro`, recording
/// internal `Word` relocations (`Static`/`Vtable`/`Func`/`Data`) and `PositionRow` source-position slots.
pub(super) fn place_data_row<'a>(
    root_row: u32,
    view: &View<'_>,
    names: &dyn crate::Names,
    data_relro_off: &mut [Option<u32>],
    out: &mut crate::Emitted<'a>,
    inst: usize,
    alloc: blaze_own::Alloc<'a>,
) -> Result<u32, crate::TierError> {
    use blaze_code::record::{
        MOST_PART_ALIGN, OWN_RELRO, PositionField, PositionPart, PositionRow, Space, Word,
    };
    use blaze_lir::{DataId, RefId, RefKind};
    use blaze_own::Vec;
    use crate::{Outside, TierError, TierName};

    const TIER: TierName = TierName::Optimizer;
    let u32_of = |v: usize| u32::try_from(v).unwrap_or(u32::MAX);
    let to_idx = |v: u32| usize::try_from(v).unwrap_or(0);

    if let Some(off) = data_relro_off.get(to_idx(root_row)).copied().flatten() {
        return Ok(off);
    }
    let mut queue: Vec<u32, blaze_own::Alloc<'a>> = Vec::new_in(alloc);
    let mut pending_data_words: Vec<(u32, u32, i64), blaze_own::Alloc<'a>> = Vec::new_in(alloc);
    queue.push(root_row);
    let mut q_idx = 0usize;
    while let Some(&row) = queue.get(q_idx) {
        q_idx += 1;
        if data_relro_off.get(to_idx(row)).copied().flatten().is_some() {
            continue;
        }
        let Some(&data) = view.datas.get(to_idx(row)) else {
            return Err(TierError::Refused {
                tier: TIER,
                inst: Some(u32_of(inst)),
                what: "missing data row",
            });
        };
        if data.align > u32::from(MOST_PART_ALIGN) {
            return Err(TierError::Refused {
                tier: TIER,
                inst: Some(u32_of(inst)),
                what: "data align > 4 KiB",
            });
        }
        let align_pow = u8::try_from(data.align).unwrap_or(0);
        let align = 8usize.max(1usize << u32::from(align_pow));
        out.relro_align = out.relro_align.max(align_pow);
        while out.relro.len() % align != 0 {
            out.relro.push(0);
        }
        let start = u32_of(out.relro.len());
        let bytes = view.data_bytes_of(DataId(row));
        if bytes.is_empty() {
            out.relro.extend_from_slice(&[0; 8]);
        } else {
            out.relro.extend_from_slice(bytes);
        }
        if let Some(slot) = data_relro_off.get_mut(to_idx(row)) {
            *slot = Some(start);
        }

        for p in view.data_positions_of(DataId(row)) {
            let field = match blaze_lir::PositionField::from_word(p.field) {
                Some(blaze_lir::PositionField::Line) => PositionField::Line,
                Some(blaze_lir::PositionField::Col) => PositionField::Col,
                None => {
                    return Err(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unknown data position field",
                    });
                }
            };
            let at = start + p.offset;
            let slot_end = to_idx(at).checked_add(4).unwrap_or(usize::MAX);
            if slot_end > out.relro.len() {
                return Err(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "data position past row end",
                });
            }
            if let Some(slot) = out.relro.get_mut(to_idx(at)..slot_end) {
                slot.fill(0);
            }
            out.position_slots.push(PositionRow {
                part: PositionPart::Relro,
                at,
                item: p.item_key(),
                site: p.site,
                field,
            });
        }

        for r in view.data_relocs_of(DataId(row)) {
            if r.offset % 8 != 0 || u64::from(r.offset) + 8 > u64::from(data.bytes_len) {
                return Err(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "invalid data reloc offset",
                });
            }
            let word = start + r.offset;
            if let Some(slot) = out.relro.get_mut(to_idx(word)..to_idx(word) + 8) {
                slot.fill(0);
            }
            let target_ref = view.reference(RefId(r.target));
            match RefKind::from_word(target_ref.kind) {
                Some(RefKind::Static) => {
                    let t = resolve_outside_emitted(
                        names,
                        Outside::Static(target_ref.place),
                        Space::Static,
                        true,
                        out,
                        inst,
                    )?;
                    out.words.push(Word { at: word, target: t, addend: r.addend });
                }
                Some(RefKind::Vtable) => {
                    let t = resolve_outside_emitted(
                        names,
                        Outside::Vtable(target_ref.place),
                        Space::Vtable,
                        false,
                        out,
                        inst,
                    )?;
                    out.words.push(Word { at: word, target: t, addend: r.addend });
                }
                Some(RefKind::Func) => {
                    let t = resolve_outside_emitted(
                        names,
                        Outside::Func(target_ref.place),
                        Space::Func,
                        true,
                        out,
                        inst,
                    )?;
                    out.words.push(Word { at: word, target: t, addend: r.addend });
                }
                Some(RefKind::Data) => {
                    if data_relro_off.get(to_idx(target_ref.place)).copied().flatten().is_none() {
                        queue.push(target_ref.place);
                    }
                    pending_data_words.push((word, target_ref.place, r.addend));
                }
                Some(RefKind::Tls) | None => {
                    return Err(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "tls reloc in data",
                    });
                }
            }
        }
    }
    for &(word, target_row, addend) in pending_data_words.iter() {
        let off = data_relro_off.get(to_idx(target_row)).copied().flatten().ok_or(
            TierError::Refused {
                tier: TIER,
                inst: Some(u32_of(inst)),
                what: "missing data relro offset",
            },
        )?;
        out.words.push(Word { at: word, target: OWN_RELRO, addend: i64::from(off) + addend });
    }
    data_relro_off.get(to_idx(root_row)).copied().flatten().ok_or(TierError::Refused {
        tier: TIER,
        inst: Some(u32_of(inst)),
        what: "missing root data relro offset",
    })
}
