//! Plan representations before emitting, so layout order and backedges cannot affect them.

use crate::op::Target;

use super::{LegalizeError, Op, Out, Scalar, Ty, View, vector};

/// Selector capabilities. A candidate result may be narrower for a lane-independent op.
pub trait VectorTarget {
    fn native(&self, ty: Ty) -> bool;
    fn supports(&self, view: &View<'_>, inst: usize) -> bool;

    /// Can scalar lanes construct this register? Compare-only masks cannot be built by insert.
    fn packable(&self, ty: Ty) -> bool {
        self.native(ty)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Part {
    ty: Ty,
    keep: bool,
    pack: bool,
    scalar_edge: bool,
}

fn partition(target: &dyn VectorTarget, ty: Ty) -> Ty {
    if !ty.is_vector() || target.native(ty) {
        return ty;
    }
    let mut lanes = ty.lanes() / 2;
    while lanes > 1 {
        if let Some(part) = Ty::vector(ty.elem(), lanes) {
            if target.packable(part) {
                return part;
            }
        }
        lanes /= 2;
    }
    ty.lane()
}

impl Out<'_, '_, '_> {
    pub(super) fn plan(&mut self, target: &dyn VectorTarget) {
        let view = self.view;
        if self.parts.try_reserve_exact(view.len()).is_err() {
            self.bad_layout = Some("unable to reserve the vector partition plan");
            return;
        }
        // Borrow the empty output type column to query the actual selector with
        // candidate operand AND result types. No speculative instructions or copies.
        for &bits in view.tys {
            let ty = partition(target, Ty(bits));
            self.func.tys.push(ty.0);
        }
        let projected = View { tys: &self.func.tys, ..view };
        for (i, (&bits, &part_bits)) in view.tys.iter().zip(projected.tys).enumerate() {
            let ty = Ty(bits);
            let part = Ty(part_bits);
            let op = view.op(i);
            let kind = vector::lowering(op);
            let keep = if part != ty {
                part.is_vector()
                    && if op == Op::Insert {
                        target.packable(part)
                    } else {
                        (matches!(kind, vector::Lowering::Each | vector::Lowering::Bitcast)
                            || matches!(op, Op::Splat | Op::Load | Op::Uninit | Op::Param))
                            && target.supports(&projected, i)
                    }
            } else if matches!(kind, vector::Lowering::Reduce(_) | vector::Lowering::Seeded(_)) {
                target.supports(&projected, i)
            } else {
                target.supports(&view, i)
            };
            let ty = if part.is_vector() && !keep && !target.packable(part) { part.lane() } else { part };
            self.parts.push(Part { ty, keep, pack: false, scalar_edge: false });
        }
        self.func.tys.clear();
        // Check operand shapes separately. In particular a scalar reduction may consume
        // several registers, and a select may read a mask that cannot live in a register.
        for (i, &bits) in view.tys.iter().enumerate() {
            let op = view.op(i);
            let ty = Ty(bits);
            let part = self.part(i);
            let mut keep = self.kept(i);
            view.each_value(i, |v| {
                let src = self.ty_of(v);
                if !src.is_vector() {
                    return;
                }
                let input = self.part(crate::index(v));
                if part != ty {
                    keep &= src.lanes() / input.lanes() == ty.lanes() / part.lanes();
                } else if op != Op::Store
                    && !matches!(vector::lowering(op), vector::Lowering::Reduce(_) | vector::Lowering::Seeded(_))
                {
                    keep &= src == input;
                }
                keep &= input.is_vector() && (target.packable(input) || self.kept(crate::index(v)));
            });
            let Some(plan) = self.parts.get_mut(i) else {
                self.bad_layout = Some("missing instruction in the vector partition plan");
                return;
            };
            plan.keep = keep;
            if matches!(op, Op::Jump | Op::Br | Op::Switch) {
                let mut operands = view.operands(i);
                if op == Op::Jump {
                    self.plan_edge(operands.target());
                } else {
                    let cond = operands.value();
                    self.plan_edge(operands.target());
                    if op == Op::Br {
                        self.plan_edge(operands.target());
                    } else {
                        for (_, edge) in operands.cases(cond) {
                            self.plan_edge(edge);
                        }
                    }
                }
            } else if keep {
                view.each_value(i, |v| {
                    let Some(p) = self.parts.get_mut(crate::index(v)) else {
                        self.bad_layout = Some("missing operand in the vector partition plan");
                        return;
                    };
                    if p.ty.is_vector() && target.packable(p.ty) {
                        p.pack = true;
                    }
                });
            }
        }
    }

    pub(super) fn kept(&self, inst: usize) -> bool {
        self.parts.get(inst).is_some_and(|p| p.keep)
    }

    pub(super) fn part(&self, inst: usize) -> Ty {
        self.parts.get(inst).map_or_else(
            || self.view.tys.get(inst).copied().map_or(Ty::NONE, |bits| Ty(bits).lane()),
            |p| p.ty,
        )
    }

    /// One producer can feed both register and scalar parameters on different edges.
    fn plan_edge(&mut self, edge: Target<'_>) {
        let first = self.view.block(edge.block).start;
        for (index, &value) in edge.args.0.iter().enumerate() {
            let Some(at) = first.checked_add(index).filter(|&at| at < self.parts.len()) else {
                self.bad_layout = Some("missing block parameter in the vector partition plan");
                return;
            };
            let (param, _) = self.param_layout(at);
            let Some(src) = self.parts.get_mut(crate::index(value)) else {
                self.bad_layout = Some("missing edge argument in the vector partition plan");
                return;
            };
            if param.is_vector() {
                src.pack = true;
            } else if src.keep && src.ty.is_vector() {
                src.scalar_edge = true;
            }
        }
    }

    /// The block prefix and every incoming edge must agree on both type and arity.
    /// A rejected vector parameter may still have a packable register type for local uses.
    pub(super) fn param_layout(&self, inst: usize) -> (Ty, u32) {
        let ty = self.view.tys.get(inst).copied().map_or(Ty::NONE, Ty);
        if !ty.is_vector() {
            return (ty, 1);
        }
        let part = if self.kept(inst) { self.part(inst) } else { ty.lane() };
        (part, ty.lanes() / part.lanes())
    }

    pub(super) fn edge_slots(&self, value: u32, param: usize) -> Result<(u32, u32), LegalizeError> {
        let lanes = self.ty_of(value).lanes();
        let (width, count) = self.param_layout(param);
        let registers = self.kept(crate::index(value));
        if width.is_vector() {
            if self.part(crate::index(value)) != width {
                return Err(self.refuse(param, "an incoming value cannot form the parameter's register type"));
            }
            Ok((if registers { 0 } else { lanes }, count))
        } else {
            let start = if registers { lanes / self.part(crate::index(value)).lanes() } else { 0 };
            Ok((start, count))
        }
    }

    pub(super) fn native_inst(&mut self, inst: usize, op: Op, ty: Ty) -> Result<(), LegalizeError> {
        let part = self.part(inst);
        if op == Op::Store {
            let src = self.word(inst, 0);
            let input = self.part(crate::index(src));
            if input != self.ty_of(src) {
                return self.store(inst, self.view.flags(inst).0, input);
            }
        }
        if !ty.is_vector() {
            let kind = vector::lowering(op);
            if let vector::Lowering::Reduce(each) = kind {
                let src = self.word(inst, 0);
                let count = self.ty_of(src).lanes() / self.part(crate::index(src)).lanes();
                if count > 1 {
                    let mut acc = self.copy_part(inst, op, ty, 0)?;
                    for k in 1..count {
                        let next = self.copy_part(inst, op, ty, k)?;
                        acc = self.emit(each, 0, ty, 0, &[acc, next]);
                    }
                    self.set(inst, acc);
                    return Ok(());
                }
            } else if let vector::Lowering::Seeded(_) = kind {
                let src = self.word(inst, 1);
                let count = self.ty_of(src).lanes() / self.part(crate::index(src)).lanes();
                if count > 1 {
                    let mut acc = self.get(self.word(inst, 0), 0);
                    for k in 0..count {
                        let next = self.piece(src, k);
                        acc = self.emit(op, self.view.flags(inst).0, ty, 0, &[acc, next]);
                    }
                    self.set(inst, acc);
                    return Ok(());
                }
            }
            return self.copy(inst, op, ty);
        }
        if op == Op::Load && part != ty {
            return self.load(inst, self.view.flags(inst).0, ty, part);
        }
        self.start_parts(inst);
        if op == Op::Insert && part != ty {
            let lane = self.word(inst, 2);
            let scalar = self.get(self.word(inst, 1), 0);
            for k in 0..ty.lanes() / part.lanes() {
                let mut value = self.piece(self.word(inst, 0), k);
                if k == lane / part.lanes() {
                    value = self.emit(op, 0, part, 0, &[value, scalar, lane % part.lanes()]);
                }
                self.push_lane(value);
            }
            return Ok(());
        }
        for k in 0..ty.lanes() / part.lanes() {
            let value = self.copy_part(inst, op, part, k)?;
            self.push_lane(value);
        }
        Ok(())
    }

    /// A scalar producer keeps its lanes for scalar users. Only if needed, append the
    /// register representation immediately after them, dominating every native use.
    pub(super) fn pack_result(&mut self, inst: usize) {
        let Some(&Part { ty, keep, pack, scalar_edge }) = self.parts.get(inst) else { return };
        let (Ok(old), Some(&bits)) = (u32::try_from(inst), self.view.tys.get(inst)) else {
            self.bad_layout = Some("unrepresentable vector result instruction");
            return;
        };
        let result = Ty(bits);
        // Edge lists are contiguous in extra. Emit scalar arguments at the
        // definition, before writing any branch, even for a forward reference.
        if keep && scalar_edge {
            for lane in 0..result.lanes() {
                let scalar = self.extract_lane(old, lane, result);
                self.push_lane(scalar);
            }
        }
        if keep || !pack {
            return;
        }
        for k in 0..result.lanes() / ty.lanes() {
            let mut value = self.raw(Op::Uninit, 0, ty, 0, 0);
            for lane in 0..ty.lanes() {
                let scalar = self.slot(old, k * ty.lanes() + lane);
                value = self.emit(Op::Insert, 0, ty, 0, &[value, scalar, lane]);
            }
            self.push_lane(value);
        }
    }

    pub(super) fn piece(&mut self, old: u32, k: u32) -> u32 {
        let start = if self.kept(crate::index(old)) { 0 } else { self.ty_of(old).lanes() };
        self.slot(old, start + k)
    }

    pub(super) fn operand(&mut self, inst: usize, old: u32, k: u32) -> Result<u32, LegalizeError> {
        if !self.ty_of(old).is_vector() {
            return Ok(self.slot(old, 0));
        }
        if !self.kept(inst) {
            return Err(self.refuse(inst, "a vector operand that cannot cross the instruction's ABI"));
        }
        Ok(self.piece(old, k))
    }

    pub(super) fn extract_lane(&mut self, old: u32, lane: u32, ty: Ty) -> u32 {
        let i = crate::index(old);
        // Compare masks have no insert/extract representation. Materialize just the
        // requested comparison from its data operands, retaining the native mask users.
        if ty.elem() == Scalar::I1 && self.view.op(i) == Op::Icmp {
            // Reuse shared subexpressions only within the emitting block. A lane
            // materialized for one successor need not dominate a sibling.
            if let Some(&value) = self.mask_lanes.get(&(old, lane)) {
                if self.func.block_starts.last().is_some_and(|&start| value >= start) {
                    return value;
                }
            }
            let a = self.get(self.word(i, 1), lane);
            let b = self.get(self.word(i, 2), lane);
            let value = self.emit(Op::Icmp, self.view.flags(i).0, Ty::I1, self.word(i, 0), &[a, b]);
            let _previous_block = self.mask_lanes.insert((old, lane), value);
            return value;
        }
        let width = self.part(i).lanes();
        let value = self.piece(old, lane / width);
        self.emit(Op::Extract, 0, ty.lane(), 0, &[value, lane % width])
    }
}
