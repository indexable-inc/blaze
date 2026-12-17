//! Concrete ABI entry for a function compiled with erased value witnesses.

use super::{
    Abi, AdtKind, Adts, Allocator, BlockKind, BuildError, Built, CapVec, Conv, Ext, Flags, FnSig,
    Instance, IntCond, ItemKey, LayoutId, MemAttrs, Op, PNode, PTy, Pass, RefKind, ShimCx, SlotKind,
    Subst, Tail, TrapKind, Ty, Value, Variadic, VtableRef, abi, ground, read_discriminant,
    scratch_vec, shim_scratch,
};
use crate::layout::ReprAttrs;
use blaze_lir::func::{FnAttrs, ParamKind};
use blaze_typeck::PTys;

const POINTER: Pass = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };

#[derive(Clone, Copy)]
struct Payload {
    size: u32,
    align: u8,
    offset: i32,
}

#[derive(Clone, Copy)]
struct EnumBridge {
    layout: LayoutId,
    payloads: [Payload; 2],
    offset: i32,
    size: u32,
    align: u8,
}

#[derive(Clone, Copy)]
enum Adapt {
    Unchanged,
    Indirect,
    Enum(EnumBridge),
}

impl Adapt {
    fn body_pass(self, concrete: Pass) -> Pass {
        match self {
            Self::Unchanged => concrete,
            Self::Indirect | Self::Enum(_) => Pass::Ref,
        }
    }
}

impl<A: Allocator + Copy> ShimCx<'_, '_, '_, A> {
    fn adapt_pass(
        &mut self,
        types: PTys<'_>,
        ty: PTy,
        concrete: PTy,
        erased_args: &[PTy],
    ) -> Result<Adapt, BuildError> {
        let erased = ground(
            types,
            ty,
            erased_args,
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )?;
        if concrete == erased {
            return Ok(Adapt::Unchanged);
        }
        let is_witness = |node| matches!(node, PNode::Foreign(key) if crate::vtable::witness_byval_param_index(key).is_some());
        let erased_node = self.node(erased)?;
        if is_witness(erased_node) {
            return Ok(Adapt::Indirect);
        }
        let PNode::Adt(key, args) = erased_node else {
            return self.witness_same_layout(concrete, erased);
        };
        let adts = self.adts;
        let adt = adts.adt(key).ok_or(BuildError::NoAdt { adt: key })?;
        let [a, b] = adt.variants else { return self.witness_same_layout(concrete, erased) };
        if adt.kind != AdtKind::Enum {
            return self.witness_same_layout(concrete, erased);
        }
        let mut erased_args = scratch_vec(CapVec::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            erased_args.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(args)
                    .map_err(BuildError::Erasure)?,
            );
        }
        let mut payload_info = [(false, false, None); 2];
        for (variant, (witness, empty, field_type)) in [a, b].into_iter().zip(&mut payload_info) {
            let fields = crate::checked_lookup::list(adt.fields, variant.fields)
                .ok_or(self.malformed("enum fields past their ADT"))?;
            match fields {
                [] => *empty = true,
                [field] => {
                    *field_type = Some(field.ty);
                    let ty = ground(
                        adt.types,
                        field.ty,
                        &erased_args,
                        self.subst.ground,
                        self.subst.scratch,
                        self.adts.facts(),
                    )?;
                    *witness = is_witness(self.node(ty)?);
                    if !*witness {
                        let id = self.layout(ty)?;
                        let layout = *self.layouts.get(id);
                        if layout.tail != Tail::Sized || layout.uninhabited {
                            return Err(BuildError::UnsupportedSig {
                                what: "an unwitnessed enum payload without an inhabited sized layout",
                            });
                        }
                        *empty =
                            layout.size == 0 && layout.align == 0 && !self.needs_drop_of(ty)?;
                    }
                }
                _ => return self.witness_same_layout(concrete, erased),
            }
        }
        let [(a_witness, a_empty, _), (b_witness, b_empty, _)] = payload_info;
        if !a_witness && !b_witness {
            return self.witness_same_layout(concrete, erased);
        }
        let repr = self
            .adts
            .facts()
            .repr(key)
            .map_err(|missing| BuildError::NoAdt { adt: missing.item })?;
        if repr != ReprAttrs::RUST || self.adts.drop_impl(erased, self.subst.ground)?.is_some() {
            return Err(BuildError::UnsupportedSig {
                what: "a witness enum with a custom representation or destructor",
            });
        }
        for variant in 0..2 {
            let tag = self
                .adts
                .facts()
                .discriminant(key, variant)
                .map_err(|missing| BuildError::MissingRecord { item: missing.item })?;
            if matches!(tag, Some(tag) if tag != i128::from(variant)) {
                return Err(BuildError::UnsupportedSig {
                    what: "a witness enum with a custom discriminant",
                });
            }
        }
        if (a_witness && b_empty) || (a_empty && b_witness) {
            return Ok(Adapt::Indirect);
        }
        let PNode::Adt(_, args) = self.node(concrete)? else {
            return Err(self.malformed("a witness enum without a concrete ADT"));
        };
        let mut concrete_args = scratch_vec(CapVec::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            concrete_args.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(args)
                    .map_err(BuildError::Erasure)?,
            );
        }
        let layout = self.layout(concrete)?;
        let mut payloads = [Payload { size: 0, align: 0, offset: 0 }; 2];
        for (index, ((_, _, field), payload)) in (0u32..).zip(payload_info.into_iter().zip(&mut payloads)) {
            let Some(field) = field else { continue };
            let ty = ground(
                adt.types,
                field,
                &concrete_args,
                self.subst.ground,
                self.subst.scratch,
                self.adts.facts(),
            )?;
            let id = self.layout(ty)?;
            let row = self.layouts.get(id);
            let size = u32::try_from(row.size)
                .map_err(|_| self.malformed("a witness enum field past 4 GiB"))?;
            let offset = if size == 0 {
                0
            } else {
                self.layouts
                    .variant(layout, index)
                    .and_then(|id| self.layouts.field_offset(id, 0))
                    .and_then(|off| i32::try_from(off).ok())
                    .ok_or(self.malformed("a witness enum field without a usable offset"))?
            };
            *payload = Payload { size, align: row.align, offset };
        }
        let [left, right] = payloads;
        let align = left.align.max(right.align);
        let alignment = 1u32
            .checked_shl(u32::from(align))
            .ok_or(self.malformed("witness enum alignment past 4 GiB"))?;
        let size = left
            .size
            .max(right.size)
            .checked_add(alignment)
            .and_then(|size| size.checked_add(alignment - 1))
            .ok_or(self.malformed("witness enum size past 4 GiB"))?
            & !(alignment - 1);
        let offset = i32::try_from(alignment)
            .map_err(|_| self.malformed("a witness enum payload past 2 GiB"))?;
        Ok(Adapt::Enum(EnumBridge { layout, payloads, offset, size, align }))
    }

    fn witness_same_layout(&mut self, concrete: PTy, erased: PTy) -> Result<Adapt, BuildError> {
        let abi_agrees = self.pass_of(concrete)? == self.pass_of(erased)?;
        let from = self.layout(concrete)?;
        let to = self.layout(erased)?;
        let from = self.layouts.get(from);
        let to = self.layouts.get(to);
        // This covers pointer leaves. Equal size and alignment alone would not prove aggregate
        // compatibility because different fields or niche encodings can occupy those bytes.
        if !abi_agrees
            || from.size != to.size
            || from.align != to.align
            || from.tail != to.tail
            || from.scalar != to.scalar
            || from.pair != to.pair
            || (from.scalar.is_none() && from.pair.is_none() && from.size != 0)
        {
            return Err(BuildError::UnsupportedSig {
                what: "a witness argument with no representation conversion",
            });
        }
        Ok(Adapt::Unchanged)
    }

    fn copy_witness_enum(
        &mut self,
        bridge: EnumBridge,
        concrete: Value,
        erased: Value,
        to_erased: bool,
    ) -> Result<(), BuildError> {
        let tag = if to_erased {
            read_discriminant(
                &mut self.b,
                &self.layouts,
                bridge.layout,
                Some((concrete, 0)),
                Ty::I64,
            )
            .ok_or(self.malformed("a witness enum without a readable concrete discriminant"))?
        } else {
            self.b.load(Ty::I8, Flags::NONE, erased, 0, MemAttrs::aligned(0))
        };
        let zero = self.b.iconst(self.b.ty(tag), 0);
        let first = self.b.icmp(IntCond::Eq, tag, zero);
        let variants =
            [self.b.create_block(BlockKind::Normal), self.b.create_block(BlockKind::Normal)];
        let done = self.b.create_block(BlockKind::Normal);
        let [left, right] = variants;
        self.b.br(Flags::NONE, first, (left, &[]), (right, &[]));
        for (index, (block, field)) in (0u32..).zip(variants.into_iter().zip(bridge.payloads)) {
            self.b.begin(block);
            if field.size != 0 {
                let concrete_field = self.offset_addr(concrete, field.offset);
                let erased_field = self.offset_addr(erased, bridge.offset);
                let (dst, src) = if to_erased {
                    (erased_field, concrete_field)
                } else {
                    (concrete_field, erased_field)
                };
                let size = self.b.iconst(Ty::I64, u128::from(field.size));
                let mut attrs = MemAttrs::aligned(field.align);
                attrs.src_align = field.align;
                self.b.bulk(Op::Memcpy, Flags::NONE, dst, src, size, attrs);
            }
            if to_erased {
                let tag = self.b.iconst(Ty::I8, u128::from(index));
                self.b.store(Flags::NONE, tag, erased, 0, MemAttrs::aligned(0));
            } else {
                self.write_tag(bridge.layout, index, concrete)?;
            }
            self.b.jump((done, &[]));
        }
        self.b.begin(done);
        Ok(())
    }

    fn witness_enum_buffer(&mut self, bridge: EnumBridge) -> Value {
        let slot = self.b.slot(bridge.size, bridge.align, SlotKind::Temp);
        self.b.slot_addr(slot)
    }

    fn witness_table(&mut self, table: VtableRef) -> Result<Value, BuildError> {
        let hash = crate::instance::hash_vtable_ref(table);
        let place = if let Some(place) = self.vtable_slots.find_by(&self.vtables, hash, |&old| old == table) {
            place
        } else {
            let place = self.vtables.len();
            self.vtables.push(table);
            self.vtable_slots.record_push(&self.vtables, place, hash, |&old| {
                crate::instance::hash_vtable_ref(old)
            });
            place
        };
        let place = u32::try_from(place)
            .map_err(|_| self.malformed("too many witness-table references"))?;
        let reference = self.b.reference(RefKind::Vtable, place);
        Ok(self.b.data_addr(reference))
    }

    fn run_witness_trampoline(
        &mut self,
        owner: ItemKey,
        sig: &FnSig<'_>,
        target: Instance,
        tables: &[VtableRef],
    ) -> Result<(), BuildError> {
        let erased = crate::witness_body_of(target, self.subst.ground.view())
            .ok_or(self.malformed("a witness trampoline without a witness body target"))?;
        if erased.owner != owner || erased.bounds().len() != tables.len() {
            return Err(
                self.malformed("a witness trampoline with mismatched owner or witness tables")
            );
        }
        if sig.c_variadic
            || self.adts.abi(owner).ok_or(BuildError::NoAbi { item: owner })? != Abi::Rust
        {
            return Err(BuildError::UnsupportedSig {
                what: "a non-Rust or variadic witness trampoline",
            });
        }
        let mut erased_args = scratch_vec(CapVec::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            erased_args.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(erased.erased_args)
                    .map_err(BuildError::Erasure)?,
            );
        }
        let mut inputs = shim_scratch(sig.inputs.len(), self.subst.scratch);
        let mut own_passes = shim_scratch(sig.inputs.len() + 1, self.subst.scratch);
        let mut callee_passes = shim_scratch(sig.inputs.len() + 1 + tables.len(), self.subst.scratch);
        for ty in sig.call_inputs() {
            let concrete = self.ground_sig(sig.types, ty)?;
            let layout = self.layout(concrete)?;
            let pass = self.pass_of(concrete)?;
            let adapt = self.adapt_pass(sig.types, ty, concrete, &erased_args)?;
            with alloc = self.subst.scratch {
                inputs.push((layout, pass, adapt));
                own_passes.push(pass);
                callee_passes.push(adapt.body_pass(pass));
            }
        }
        let output = self.ground_sig(sig.types, sig.output)?;
        let output_layout = self.layout(output)?;
        let output_pass = self.pass_of(output)?;
        let output_adapt = self.adapt_pass(sig.types, sig.output, output, &erased_args)?;
        let args = self
            .subst
            .ground
            .intern_list(self.subst.args)
            .map_err(BuildError::Erasure)?;
        let tracked = sig.tracks_caller()
            || self.adts.using_caps(Instance { item: owner, args }, self.subst.ground)?.tracks_caller();
        if tracked {
            with alloc = self.subst.scratch {
                own_passes.push(POINTER);
                callee_passes.push(POINTER);
            }
        }
        with alloc = self.subst.scratch { callee_passes.extend_from_iter(tables.iter().map(|_| POINTER)); }
        let (callee_params, callee_rets) =
            abi::sig_scratch(&callee_passes, &[], output_adapt.body_pass(output_pass), self.subst.scratch);
        let registers = self.begin_signature(&own_passes, output_pass);
        let mut values = registers.0.iter().copied();
        let mut attrs = self.adts.fn_attrs(owner);
        if self.adts.nounwind(owner) == Some(true) {
            attrs.0 |= FnAttrs::NOUNWIND;
        }
        if let Some(proof) = self.adts.pure_proof(owner) {
            if proof.item() == owner && proof.authorizes_lir_pure() {
                attrs = attrs.with_pure();
            }
        }
        self.b.set_attrs(attrs);
        let caller_sret = if matches!(output_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(
                values
                    .next()
                    .ok_or(self.malformed("a witness trampoline missing its result pointer"))?,
            )
        } else {
            None
        };
        let concrete_result = match (output_adapt, caller_sret) {
            (Adapt::Unchanged, _) | (_, Some(_)) => caller_sret,
            (Adapt::Indirect | Adapt::Enum(_), None) => {
                let slot = self.new_slot(output_layout, SlotKind::Temp)?;
                Some(self.b.slot_addr(slot))
            }
        };
        let erased_result = match output_adapt {
            Adapt::Enum(bridge) => Some(self.witness_enum_buffer(bridge)),
            Adapt::Indirect | Adapt::Unchanged => concrete_result,
        };
        let mut call_args = shim_scratch(callee_params.0.len(), self.subst.scratch);
        with alloc = self.subst.scratch { call_args.extend_from_iter(erased_result); }
        let mut needs_frame = caller_sret != erased_result;
        for &(layout, pass, adapt) in inputs.iter() {
            if matches!(adapt, Adapt::Unchanged) {
                let words = match pass {
                    Pass::Ignore => 0,
                    Pass::Scalar { .. } | Pass::Ref | Pass::Memory { .. } => 1,
                    Pass::Wide { .. } => 2,
                    Pass::Words { size } => Pass::word_count(size),
                    Pass::Hfa { count, .. } => u32::from(count),
                };
                for _ in 0..words {
                    with alloc = self.subst.scratch {
                        call_args.push(values.next().ok_or(
                            self.malformed("a witness trampoline missing a passthrough argument"),
                        )?);
                    }
                }
            } else {
                let value = self.take_param(layout, pass, &mut values)?;
                let (ptr, offset) = self.in_memory(value, layout)?;
                let concrete = self.offset_addr(ptr, offset);
                let erased = match adapt {
                    Adapt::Enum(bridge) => {
                        let erased = self.witness_enum_buffer(bridge);
                        self.copy_witness_enum(bridge, concrete, erased, true)?;
                        erased
                    }
                    Adapt::Indirect | Adapt::Unchanged => concrete,
                };
                with alloc = self.subst.scratch { call_args.push(erased); }
                needs_frame |=
                    !matches!(pass, Pass::Ref | Pass::Memory { .. }) || erased != concrete;
            }
        }
        if tracked {
            with alloc = self.subst.scratch {
                call_args.push(values.next().ok_or(
                    self.malformed("a tracked witness trampoline without its location parameter"),
                )?);
            }
        }
        if values.next().is_some() {
            return Err(self.malformed("unused witness trampoline parameters"));
        }
        for &table in tables {
            with alloc = self.subst.scratch { call_args.push(self.witness_table(table)?); }
        }
        let callee_sig = self.b.sig(Conv::C, Variadic::No, &callee_params.0, &callee_rets.0);
        let callee_ref = self.func_ref(target)?;
        let (mut integer_words, mut float_words) = (0usize, 0usize);
        for param in callee_params.0.iter() {
            if param.kind == ParamKind::Sret {
                continue;
            }
            needs_frame |= param.kind == ParamKind::Byval;
            match param.ty {
                Ty::I128 => integer_words += 2,
                Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR => integer_words += 1,
                Ty::F16 | Ty::F32 | Ty::F64 | Ty::F128 => float_words += 1,
                _ => needs_frame = true,
            }
        }
        if !needs_frame && integer_words <= 8 && float_words <= 8 {
            self.b.tail_call(Flags::NONE, callee_ref, callee_sig, &call_args);
            return Ok(());
        }
        let result = self.b.call(Flags::NONE, callee_ref, callee_sig, &call_args);
        if self.node(output)? == PNode::Never {
            self.trap(TrapKind::AfterDivergingCall)?;
            return Ok(());
        }
        let result = if matches!(output_adapt, Adapt::Unchanged) {
            self.unpack_call_result(result, output_layout, output_pass, caller_sret)?
        } else {
            let concrete = concrete_result
                .ok_or(self.malformed("a witness result without its concrete buffer"))?;
            if let Adapt::Enum(bridge) = output_adapt {
                let erased = erased_result
                    .ok_or(self.malformed("a witness enum result without its erased buffer"))?;
                self.copy_witness_enum(bridge, concrete, erased, false)?;
            }
            self.load_at(concrete, 0, output_layout)?
        };
        if caller_sret.is_some() {
            self.b.ret(&[]);
            Ok(())
        } else {
            self.ret_value(result, output_layout, output_pass, None)
        }
    }
}

/// Builds the concrete entry that adapts value arguments and passes witness tables.
pub fn build_witness_trampoline<A: Allocator + Copy>(
    owner: ItemKey,
    sig: &FnSig<'_>,
    witness_target: Instance,
    tables: &[VtableRef],
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_witness_trampoline(owner, sig, witness_target, tables)?;
    cx.finish()
}
