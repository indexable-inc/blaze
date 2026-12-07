//! Ground layout and reference resolution for verified AIR lowering.

use core::alloc::Allocator;

use blaze_air::lower_stage_b::{
    CoroutinePlan, DropState, DropTarget, EnumTag, FieldLayout, LayoutKind, NeedsDrop, StageBAsm,
    StageBError, StageBLowerCx, StageBOpts, TypeLayout, VerifiedStageB, WitnessPlan,
};
use blaze_air::tys::{
    AirBodyView, AirTy, AssertKind, BinOp, Callee, CalleeId, LocalKind, Operand, PortableTy,
    PortableTys, Proj, StmtKind, Unwind, VerifiedAirBody,
};
use blaze_lir::Ty;
use blaze_lir::builder::{AsmOperand, AsmPiece, FuncSink, RegKind};
use blaze_lir::func::{AsmOperandKind, AsmPieceRec, AsmRec, Conv, Ext, RefKind};
use blaze_own::Alloc;
use blaze_typeck::{ItemKey, LangItem, PNode, PTy};

use crate::air_drop::{self, DropAnalysis};
use crate::air_lower::LoweredAir;
use crate::layout::{Fields, LayoutCx, LayoutId, Layouts, TagEncoding, Tail, Variants};
use crate::{Abi, Adts, BuildError, Built, FnTrait, Instance, List, PanicConst, Subst};

/// A split plan for AIR whose entry ABI includes a coroutine state pointer.
#[derive(Clone, Copy, Debug)]
pub struct AirCoroutine {
    pub ty: AirTy,
    pub plan: CoroutinePlan,
}

/// A verified target function and its function reference directory.
pub struct AirStageB<'a, A: Allocator> {
    pub lir: VerifiedStageB<'a>,
    pub refs: Vec<Instance, A>,
}

/// Resolve layout, moves and references for checked AIR. The output can feed either
/// backend sink. Its function reference places index the returned directory.
pub fn build_air_stage_b<'a, A: Allocator + Copy>(
    air: &LoweredAir<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    coroutine: Option<AirCoroutine>,
    output: Alloc<'a>,
    alloc: A,
) -> Result<AirStageB<'a, A>, BuildError> {
    let mut cx = LowerCx::new(air, subst, adts, coroutine, alloc)?;
    cx.check_boundary()?;
    let body = cx.body;
    let opts = cx.stage_opts();
    let result = blaze_air::lower_stage_b::lower_stage_a_to_b_in(&body, &mut cx, opts, output);
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let lir = result.map_err(BuildError::AirStageB)?;
    for reference in lir.view().refs {
        if reference.kind != RefKind::Func as u32 || reference.place as usize >= cx.refs.len() {
            return Err(BuildError::Malformed {
                what: "an AIR reference without a resolved directory row",
            });
        }
    }
    Ok(AirStageB { lir, refs: cx.refs })
}

pub(crate) fn build_pre_split_machine<A: Allocator + Copy>(
    air: &LoweredAir<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    coroutine: AirCoroutine,
    alloc: A,
) -> Result<(blaze_lir::Func<A>, blaze_lir::coroutine_machine::MachineShape), BuildError> {
    let erased = blaze_own::Erased::new(alloc);
    let scratch = erased.handle();
    let mut cx = LowerCx::new(air, subst, adts, Some(coroutine), alloc)?;
    cx.check_boundary()?;
    let body = cx.body;
    let opts = cx.stage_opts();
    let result =
        blaze_air::lower_stage_b::lower_do_machine_to_lir_in(&body, &mut cx, opts, scratch);
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let (func, shape) = result.map_err(BuildError::AirStageB)?;
    if !cx.refs.is_empty() {
        return Err(BuildError::UnsupportedSig {
            what: "a .do machine with function references at the pre-split API",
        });
    }
    let func = blaze_air::AirToSink::emit_verified_lir(
        func.verified(),
        FuncSink::new_in(alloc),
        alloc,
        scratch,
    )
    .map_err(BuildError::AirSink)?;
    Ok((func, shape))
}

pub(crate) fn build_from_stage_b<A: Allocator + Copy>(
    lir: blaze_lir::Verified<'_>,
    refs: Vec<Instance, A>,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let func =
        blaze_air::AirToSink::emit_verified_lir(lir, FuncSink::new_in(alloc), alloc, scratch)
            .map_err(BuildError::AirSink)?;
    Ok(Built {
        func: blaze_lir::VerifiedFunc::new(func).map_err(BuildError::Verify)?,
        refs,
        statics: Vec::new_in(alloc),
        thread_locals: Vec::new_in(alloc),
        vtables: Vec::new_in(alloc),
        traps: Vec::new_in(alloc),
        copy_insts: 0,
    })
}

struct LowerCx<'b, 'g, 't, A: Allocator + Copy> {
    body: VerifiedAirBody<'b>,
    entry: Option<Instance>,
    ground_types: &'b [PTy],
    callees: &'b [Option<Instance>],
    layout_cx: LayoutCx<'g, 't>,
    layouts: Layouts<A>,
    drops: DropAnalysis<A>,
    adts: &'g dyn Adts,
    coroutine: Option<AirCoroutine>,
    refs: Vec<Instance, A>,
    field_types: Vec<PTy, A>,
    fields: Vec<FieldLayout, A>,
    variants: Vec<core::ops::Range<usize>, A>,
    tags: Vec<u128, A>,
    discriminants: Vec<u128, A>,
    failure: Option<BuildError>,
}

impl<'b, 'g, 't, A: Allocator + Copy> LowerCx<'b, 'g, 't, A> {
    fn new(
        air: &'b LoweredAir<A>,
        subst: &'g mut Subst<'_, 't>,
        adts: &'g dyn Adts,
        coroutine: Option<AirCoroutine>,
        alloc: A,
    ) -> Result<Self, BuildError> {
        let body = air.body.verify().map_err(BuildError::AirBody)?;
        let drops = air_drop::analyze(body, alloc)?;
        let scratch = subst.scratch;
        Ok(Self {
            body,
            entry: air.entry,
            ground_types: &air.ground_types,
            callees: &air.callees,
            layout_cx: LayoutCx { ground: subst.ground, facts: adts.facts(), scratch },
            layouts: Layouts::new_in(alloc),
            drops,
            adts,
            coroutine,
            refs: Vec::new_in(alloc),
            field_types: Vec::new_in(alloc),
            fields: Vec::new_in(alloc),
            variants: Vec::new_in(alloc),
            tags: Vec::new_in(alloc),
            discriminants: Vec::new_in(alloc),
            failure: None,
        })
    }

    fn stage_opts(&self) -> StageBOpts {
        StageBOpts {
            ptr_bits: u32::from(self.layouts.ptr_bytes()) * 8,
            conv: Conv::C,
            coroutine_ty: self.coroutine.map(|coroutine| coroutine.ty),
        }
    }

    fn ground_ty(&self, ty: AirTy) -> Option<PTy> {
        self.ground_types.get(ty.index()).copied()
    }

    fn layout_id(&mut self, ty: AirTy) -> Result<LayoutId, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        self.layouts.of(ground, &mut self.layout_cx).map_err(|error| {
            self.failure = Some(crate::shims::layout_error(error));
            StageBError::Layout { ty }
        })
    }

    fn require_pass(&mut self, ty: AirTy) -> Result<(), BuildError> {
        let id = self
            .layout_id(ty)
            .map_err(|error| self.failure.take().unwrap_or(BuildError::AirStageB(error)))?;
        let layout = self.layouts.get(id);
        match layout.rust_pass(self.layout_cx.ground.view()) {
            Ok(crate::abi::Pass::Ignore) => Ok(()),
            Ok(crate::abi::Pass::Scalar { ext: Ext::None, agg: false, .. })
                if self.body.tys().get(ty) != Some(PortableTy::Bool) =>
            {
                Ok(())
            }
            _ => Err(BuildError::UnsupportedSig {
                what: "an AIR ABI value requiring a nontrivial call layout",
            }),
        }
    }

    fn check_boundary(&mut self) -> Result<(), BuildError> {
        if let Some(entry) = self.entry {
            let abi = self.adts.abi(entry.item).ok_or(BuildError::NoAbi { item: entry.item })?;
            // Stage B uses the C register convention for fixed scalars. Each
            // argument and the return type must still pass require_pass below.
            if !matches!(abi, Abi::Rust | Abi::C)
                || self.adts.c_variadic(entry.item).is_some()
                || self.adts.track_caller(entry, self.layout_cx.ground)? == Some(true)
            {
                return Err(BuildError::UnsupportedSig {
                    what: "an AIR function outside the fixed scalar entry ABI",
                });
            }
        }
        let view = self.body.view();
        for place in view.places {
            let (Some(Proj::Deref | Proj::DerefBox), Some(parent)) =
                (place.projection, place.parent)
            else {
                continue;
            };
            let ty = view.places[parent.index()].ty;
            let id = self
                .layout_id(ty)
                .map_err(|error| self.failure.take().unwrap_or(BuildError::AirStageB(error)))?;
            let layout = self.layouts.get(id);
            if layout.fields != Fields::Primitive
                || !layout
                    .scalar
                    .is_some_and(|scalar| matches!(scalar.prim, crate::layout::Prim::Ptr))
            {
                return Err(BuildError::UnsupportedSig {
                    what: "an AIR dereference without a thin scalar pointer representation",
                });
            }
        }
        let is_machine =
            self.coroutine.is_some_and(|coroutine| coroutine.plan.do_machine.is_some());
        for local in view.locals {
            if matches!(local.kind, LocalKind::Param(_))
                || !is_machine && local.kind == LocalKind::Return
            {
                self.require_pass(local.ty)?;
            }
        }
        for (statement, row) in view.statements.iter().enumerate() {
            if matches!(row.kind, StmtKind::Intrinsic { .. }) {
                return Err(BuildError::AirStageB(StageBError::Unsupported {
                    statement: statement as u32,
                    operation: "AIR intrinsic emission",
                }));
            }
            let StmtKind::CallPoly { callee, args, using_args, witness_args, dest, .. } = row.kind
            else {
                continue;
            };
            if !witness_args.is_empty() || !using_args.is_empty() {
                return Err(BuildError::UnsupportedSig {
                    what: "AIR calls with hidden witness or using arguments",
                });
            }
            if matches!(view.callees[callee.index()], Callee::Intrinsic { .. }) {
                return Err(BuildError::AirStageB(StageBError::Unsupported {
                    statement: statement as u32,
                    operation: "AIR intrinsic with using arguments",
                }));
            }
            if let Some(instance) = self.callees.get(callee.index()).copied().flatten() {
                self.require_direct_abi(instance)?;
            } else if let Callee::Value(value) = view.callees[callee.index()] {
                let ty = self
                    .ground_ty(operand_ty(view, value))
                    .ok_or(BuildError::Malformed { what: "an AIR callee without a ground type" })?;
                let node = self.layout_cx.ground.view().node(ty).map_err(|_| {
                    BuildError::Malformed { what: "an AIR callee type outside the ground table" }
                })?;
                if !matches!(node, PNode::FnPtr(_, header)
                    if header.abi == blaze_typeck::FnPtrHeader::RUST.abi && !header.c_variadic)
                {
                    return Err(BuildError::UnsupportedSig {
                        what: "an indirect AIR call outside the fixed Rust ABI",
                    });
                }
            }
            for &operand in &view.operands[args.range()] {
                self.require_pass(operand_ty(view, operand))?;
            }
            if let Some(place) = dest {
                self.require_pass(view.places[place.index()].ty)?;
            }
        }
        Ok(())
    }

    fn require_direct_abi(&mut self, instance: Instance) -> Result<(), BuildError> {
        let item = instance.item;
        if item == crate::MONO_OUTLINE_ITEM {
            return Ok(());
        }
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let ground = self.layout_cx.ground.view();
        let self_ty = ground
            .list(instance.args)
            .map_err(|_| BuildError::Malformed {
                what: "an AIR callee with invalid type arguments",
            })?
            .first()
            .copied();
        let closure = self_ty.is_some_and(|ty| crate::closure_of(ground, ty).is_some());
        let closure_entry = abi == Abi::RustCall
            && closure
            && [FnTrait::Fn, FnTrait::FnMut, FnTrait::FnOnce]
                .into_iter()
                .any(|which| self.adts.fn_trait_method(which) == Some(item));
        if self_ty.is_some_and(|ty| matches!(ground.node(ty), Ok(PNode::Dynamic(_)))) {
            return Err(BuildError::UnsupportedSig {
                what: "a dynamic AIR call without a vtable dispatch plan",
            });
        }
        if (!matches!(abi, Abi::Rust | Abi::C) && !closure_entry)
            || self.adts.c_variadic(item).is_some()
            || self.adts.track_caller(instance, self.layout_cx.ground)? == Some(true)
        {
            return Err(BuildError::UnsupportedSig {
                what: "an AIR call outside the fixed scalar ABI",
            });
        }
        Ok(())
    }

    fn reference(&mut self, instance: Instance) -> u32 {
        if let Some(index) = self.refs.iter().position(|&row| row == instance) {
            return index as u32;
        }
        let reference = self.refs.len() as u32;
        self.refs.push(instance);
        reference
    }

    fn field_rows(
        &mut self,
        id: LayoutId,
        first: usize,
        count: usize,
        owner: AirTy,
    ) -> Result<(), StageBError> {
        let end = first.checked_add(count).ok_or(StageBError::Layout { ty: owner })?;
        let field_types =
            self.field_types.get(first..end).ok_or(StageBError::Layout { ty: owner })?;
        for (index, &ty) in field_types.iter().enumerate() {
            let field = self
                .ground_types
                .iter()
                .position(|&row| row == ty)
                .ok_or(StageBError::Layout { ty: owner })?;
            let offset = self
                .layouts
                .field_offset(id, index as u32)
                .ok_or(StageBError::Layout { ty: owner })?;
            self.fields.push(FieldLayout { ty: AirTy(field as u32), offset });
        }
        Ok(())
    }

    fn lang_target(&mut self, name: &'static str, args: List) -> Result<DropTarget, BuildError> {
        let item = self.adts.lang_fn(name).ok_or(BuildError::NoLangFn { expr: None, name })?;
        let instance = Instance { item, args };
        if self.adts.track_caller(instance, self.layout_cx.ground)? == Some(true) {
            return Err(BuildError::TrackCaller {
                expr: None,
                item,
                why: "the AIR panic or drop target requires a caller location",
                gap: None,
            });
        }
        Ok(DropTarget { reference: self.reference(instance), conv: Conv::C })
    }
}

fn operand_ty(body: AirBodyView<'_>, operand: Operand) -> AirTy {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => body.places[place.index()].ty,
        Operand::Const(value) => body.consts[value.index()].ty,
    }
}

impl<A: Allocator + Copy> StageBLowerCx for LowerCx<'_, '_, '_, A> {
    fn inline_asm(
        &mut self,
        builder: &mut blaze_lir::Builder<Alloc<'_>>,
        asm: StageBAsm<'_>,
    ) -> Result<(), StageBError> {
        let StageBAsm { tables, descriptor, inputs, statement, has_next, unwind } = asm;
        let unsupported = |operation| StageBError::Unsupported { statement, operation };
        let row = *tables
            .asms
            .get(descriptor as usize)
            .ok_or_else(|| unsupported("inline assembly without a descriptor"))?;
        if row.options & AsmRec::MAY_UNWIND != 0 || unwind != Unwind::Unreachable {
            return Err(unsupported("inline assembly with an unwind edge"));
        }
        if (row.options & AsmRec::NORETURN != 0) == has_next {
            return Err(unsupported("inline assembly with inconsistent noreturn control flow"));
        }
        let text = |first: u32, len: u32| {
            core::str::from_utf8(asm_rows(tables.asm_text, first, len)?).ok()
        };
        let mut pieces = Vec::new_in(self.layout_cx.scratch);
        for &piece in asm_rows(tables.asm_pieces, row.pieces_first, row.pieces_len)
            .ok_or_else(|| unsupported("inline assembly template range"))?
        {
            pieces.push(match piece.kind {
                AsmPieceRec::TEXT => AsmPiece::Text(
                    text(piece.a, piece.b)
                        .ok_or_else(|| unsupported("inline assembly template text"))?,
                ),
                AsmPieceRec::OPERAND if piece.a < row.operands_len => AsmPiece::Operand {
                    index: piece.a,
                    modifier: if piece.b == 0 {
                        None
                    } else {
                        Some(
                            char::from_u32(piece.b)
                                .ok_or_else(|| unsupported("inline assembly modifier"))?,
                        )
                    },
                },
                _ => return Err(unsupported("inline assembly template operand")),
            });
        }
        let mut operands = Vec::new_in(self.layout_cx.scratch);
        for &operand in asm_rows(tables.asm_operands, row.operands_first, row.operands_len)
            .ok_or_else(|| unsupported("inline assembly operand descriptor range"))?
        {
            if operand.kind != AsmOperandKind::In as u8 || operand.class > 1 {
                return Err(unsupported("inline assembly operand other than a register input"));
            }
            operands.push(AsmOperand {
                kind: AsmOperandKind::In,
                reg_kind: if operand.class == 0 { RegKind::Reg } else { RegKind::Class },
                reg: text(operand.reg_first, operand.reg_len)
                    .ok_or_else(|| unsupported("inline assembly register"))?,
                aux: operand.aux,
            });
        }
        if operands.len() != inputs.len() {
            return Err(unsupported("inline assembly operand count"));
        }
        let clobbers = text(row.clobbers_first, row.clobbers_len)
            .ok_or_else(|| unsupported("inline assembly clobber list"))?;
        let id = builder.asm_block(&pieces, &operands, row.options, clobbers);
        builder.asm(id, Ty::NONE, inputs);
        Ok(())
    }

    fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        let id = self.layout_id(ty)?;
        let row = *self.layouts.get(id);
        if row.tail != Tail::Sized {
            return Err(StageBError::Layout { ty });
        }
        self.fields.clear();
        self.field_types.clear();
        self.variants.clear();
        self.tags.clear();
        self.discriminants.clear();
        let align = row.align_bytes();
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        let kind = match row.variants {
            Variants::Multiple { tag, tag_offset, encoding, count, .. } => {
                if encoding == TagEncoding::TbiTopByte {
                    return Err(StageBError::Layout { ty });
                }
                self.layouts
                    .field_types(row.ty, &mut self.layout_cx, &mut self.field_types)
                    .map_err(|error| {
                        self.failure = Some(crate::shims::layout_error(error));
                        StageBError::Layout { ty }
                    })?;
                let mut first = 0;
                for variant in 0..count {
                    let variant_id =
                        self.layouts.variant(id, variant).ok_or(StageBError::Layout { ty })?;
                    let len = match self.layouts.get(variant_id).fields {
                        Fields::Struct { len, .. } => len,
                        Fields::Primitive => 0,
                        _ => return Err(StageBError::Layout { ty }),
                    };
                    let start = self.fields.len();
                    self.field_rows(variant_id, first, len as usize, ty)?;
                    self.variants.push(start..self.fields.len());
                    first += len as usize;
                    let logical =
                        self.layouts.discriminant(id, variant).ok_or(StageBError::Layout { ty })?;
                    self.discriminants.push(logical as u128);
                    let bits = match (encoding, self.layouts.tag_write(id, variant)) {
                        (_, Some(write)) => write.value,
                        (TagEncoding::Niche { untagged, .. }, None) if variant == untagged => 0,
                        _ => return Err(StageBError::Layout { ty }),
                    };
                    self.tags.push(bits);
                }
                let (tag_ty, signed) = crate::intrinsics::lir(tag.prim);
                let tag = match encoding {
                    TagEncoding::Direct => EnumTag::Explicit {
                        offset: tag_offset,
                        ty: tag_ty,
                        signed,
                        values: &self.tags,
                    },
                    TagEncoding::Niche { untagged, .. } => EnumTag::Niche {
                        offset: tag_offset,
                        ty: tag_ty,
                        data_variant: untagged,
                        values: &self.tags,
                        discriminants: &self.discriminants,
                    },
                    TagEncoding::TbiTopByte => return Err(StageBError::Layout { ty }),
                };
                LayoutKind::FlatEnum { tag, variants: &self.variants }
            }
            Variants::Single { .. } => match row.fields {
                Fields::Primitive => match row.scalar {
                    Some(_) if portable == PortableTy::Bool => LayoutKind::Scalar(Ty::I1),
                    Some(scalar) => LayoutKind::Scalar(crate::intrinsics::lir(scalar.prim).0),
                    None => LayoutKind::Aggregate,
                },
                Fields::Array { elem, stride, count } => {
                    let elem = self.layouts.get(elem).ty;
                    let Some(field) = self.ground_types.iter().position(|&ty| ty == elem) else {
                        return Err(StageBError::Layout { ty });
                    };
                    let count = usize::try_from(count).map_err(|_| StageBError::Layout { ty })?;
                    // Index address calculation only needs the element stride. Expand rows only
                    // for arrays which are built by a literal in this body.
                    if self.body.view().statements.iter().any(|stmt| matches!(
                        stmt.kind,
                        StmtKind::Assign { value: blaze_air::tys::Value::Aggregate {
                            kind: blaze_air::tys::AggregateKind::Array, ty: array, .. }, .. } if array == ty
                    )) {
                        for index in 0..count {
                            self.fields.push(FieldLayout { ty: AirTy(field as u32), offset: (index as u64) * stride });
                        }
                    }
                    LayoutKind::Aggregate
                }
                Fields::Struct { len, .. } | Fields::Union { count: len } => {
                    if !matches!(
                        portable,
                        PortableTy::SharedRef(_)
                            | PortableTy::MutRef(_)
                            | PortableTy::OutRef(_)
                            | PortableTy::RawConst(_)
                            | PortableTy::RawMut(_)
                    ) {
                        self.layouts
                            .field_types(row.ty, &mut self.layout_cx, &mut self.field_types)
                            .map_err(|error| {
                                self.failure = Some(crate::shims::layout_error(error));
                                StageBError::Layout { ty }
                            })?;
                        self.field_rows(id, 0, len as usize, ty)?;
                    }
                    LayoutKind::Aggregate
                }
            },
        };
        Ok(TypeLayout { size: row.size, align, stride: row.size, kind, fields: &self.fields })
    }

    fn needs_drop(&mut self, ty: AirTy, _: &PortableTys) -> NeedsDrop {
        let Some(ground) = self.ground_ty(ty) else {
            self.failure =
                Some(BuildError::Malformed { what: "a drop without an AIR ground type" });
            return NeedsDrop::MaybePoly;
        };
        match crate::drop_facts::needs_drop(
            ground,
            self.layout_cx.ground,
            self.layout_cx.facts,
            self.adts.lang_adt(LangItem::ManuallyDrop),
            &mut |ty, ground| self.adts.drop_impl(ty, ground),
            self.layout_cx.scratch,
        ) {
            Ok(true) => NeedsDrop::Yes,
            Ok(false) => NeedsDrop::No,
            Err(error) => {
                self.failure = Some(crate::shims::needs_drop_error(error));
                NeedsDrop::MaybePoly
            }
        }
    }

    fn witness_for(&mut self, callee: CalleeId, _: &PortableTys) -> WitnessPlan {
        if let Some(instance) = self.callees.get(callee.index()).copied().flatten() {
            WitnessPlan::Monomorphic {
                reference: self.reference(instance),
                pass_witnesses: false,
                conv: Conv::C,
            }
        } else {
            match self.body.view().callees[callee.index()] {
                Callee::Value(_) => WitnessPlan::Indirect { conv: Conv::C },
                Callee::WitnessMethod { method, .. } => {
                    match crate::vtable::PolyWitness::method_offset(method) {
                        Ok(offset) => WitnessPlan::ErasedMethod {
                            method_offset: offset as u32,
                            conv: Conv::C,
                        },
                        Err(error) => {
                            self.failure = Some(error);
                            WitnessPlan::Unavailable
                        }
                    }
                }
                _ => WitnessPlan::Unavailable,
            }
        }
    }

    fn coroutine_layout(
        &mut self,
        ty: AirTy,
        _: &PortableTys,
    ) -> Result<CoroutinePlan, StageBError> {
        self.coroutine
            .filter(|row| row.ty == ty)
            .map(|row| row.plan)
            .ok_or(StageBError::CoroutineLayout)
    }

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        if self.coroutine.is_some_and(|coroutine| {
            coroutine.plan.do_machine.is_some()
                && self
                    .body
                    .view()
                    .blocks
                    .get(coroutine.plan.unresumed.index())
                    .is_some_and(|block| block.stmts.range().contains(&(statement as usize)))
        }) {
            // This entry is reached by the external cancellation dispatcher before body entry.
            // Its state pointer refers to the initialized argument prefix.
            return Ok(DropState::Init);
        }
        self.drops.state(statement)
    }

    fn drop_target(
        &mut self,
        ty: AirTy,
        context: Option<AirTy>,
        _: &PortableTys,
    ) -> Result<DropTarget, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::MissingDropTarget { ty })?;
        if let Some(context) = context {
            let context_ground =
                self.ground_ty(context).ok_or(StageBError::MissingDropTarget { ty })?;
            let target = self
                .require_pass(ty)
                .and_then(|()| self.require_pass(context))
                .and_then(|()| {
                    self.adts.drop_with_impl(ground, context_ground, self.layout_cx.ground)
                })
                .and_then(|instance| {
                    self.require_direct_abi(instance)?;
                    Ok(DropTarget { reference: self.reference(instance), conv: Conv::C })
                });
            return target.map_err(|error| {
                self.failure = Some(error);
                StageBError::MissingDropTarget { ty }
            });
        }
        let args = self
            .layout_cx
            .ground
            .intern_list(&[ground])
            .map_err(|_| StageBError::MissingDropTarget { ty })?;
        self.lang_target("drop_in_place", args).map_err(|error| {
            self.failure = Some(error);
            StageBError::MissingDropTarget { ty }
        })
    }

    fn assert_target(&mut self, statement: u32) -> Result<DropTarget, StageBError> {
        let bad = StageBError::Unsupported { statement, operation: "AIR assertion panic target" };
        let StmtKind::Assert { kind, .. } = self.body.view().statements[statement as usize].kind
        else {
            return Err(bad);
        };
        let name = match kind {
            AssertKind::Bounds => "panic_bounds_check",
            AssertKind::DivisionByZero => PanicConst::DivByZero.lang(),
            AssertKind::RemainderByZero => PanicConst::RemByZero.lang(),
            AssertKind::OverflowNeg => PanicConst::NegOverflow.lang(),
            AssertKind::Overflow(op) => match op {
                BinOp::Add => PanicConst::AddOverflow,
                BinOp::Sub => PanicConst::SubOverflow,
                BinOp::Mul => PanicConst::MulOverflow,
                BinOp::Div => PanicConst::DivOverflow,
                BinOp::Rem => PanicConst::RemOverflow,
                BinOp::Shl => PanicConst::ShlOverflow,
                BinOp::Shr => PanicConst::ShrOverflow,
                _ => return Err(bad),
            }
            .lang(),
            _ => return Err(bad),
        };
        let args =
            self.layout_cx.ground.intern_list(&[]).map_err(|_| StageBError::Unsupported {
                statement,
                operation: "AIR assertion generic argument table",
            })?;
        self.lang_target(name, args).map_err(|error| {
            self.failure = Some(error);
            bad
        })
    }
}

fn asm_rows<T>(rows: &[T], first: u32, len: u32) -> Option<&[T]> {
    let end = first.checked_add(len)?;
    rows.get(first as usize..end as usize)
}
