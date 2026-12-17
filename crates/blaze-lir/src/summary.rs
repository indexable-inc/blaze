//! ThinLTO function summaries ([`FnSummary`]): compact, deterministic, single-pass metadata
//! computed over a LIR [`View`] to drive cost-model inlining, specialization scoring, and
//! incremental ThinLTO early cutoff.

use core::alloc::Allocator;
use core::convert::Infallible;

use blaze_own::{Erased, cap::Vec};

use crate::{
    Block, Flags, Op, Ty, View, guard_vec, index,
    func::{FnAttrs, Inline, RefId, RefKind},
    op::{Field, Layout, Word, walk},
};

/// Compact, deterministic summary of a LIR function body, computed in a single linear pass.
///
/// Used by [`crate::inline`] to avoid repeatedly rescanning callees or re-running cycle checks
/// across multiple call sites, and by [`crate::lto`] for ThinLTO early cutoff via
/// [`FnSummary::summary_hash`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FnSummary {
    /// Total number of instructions in the function.
    pub insts: u32,
    /// Total number of basic blocks in the function.
    pub blocks: u32,
    /// Whether the function's CFG contains a cycle (any loop).
    pub has_loops: bool,
    /// Whether the function contains an operation that cannot be spliced (`tail_call`,
    /// `tail_call_indirect`, `suspend`, `cancelled`, `asm`, `asm_br`, `frame_address`,
    /// `return_address`, `stack_pointer`, or dynamic stack management).
    pub has_forbidden_ops: bool,
    /// Whether the function contains at least one `return` terminator.
    pub has_return: bool,
    /// Whether every reference named by the function is its own plain data (no relocations,
    /// no source positions, no external `Func`/`Static`/`Tls`/`Vtable` refs).
    pub is_closed: bool,
    /// Whether the function carries `FnAttrs::NOUNWIND`.
    pub is_nounwind: bool,
    /// Whether the function carries `FnAttrs::COLD`.
    pub is_cold: bool,
    /// Whether the function carries a verified `FnAttrs::PURE` (`#[blaze::pure]` `PureProof`).
    pub is_pure: bool,
    /// The function's `#[inline(...)]` attribute.
    pub inline_attr: Inline,
    /// Bit `i` is set if entry parameter `i` (`i < 64`) feeds a `br`, `switch`, `select`,
    /// `icmp`, or `fcmp` — passing a constant argument unlocks branch/comparison folding.
    pub const_param_mask: u64,
    /// Bit `i` is set if entry parameter `i` (`i < 64`) has type `ptr`, is accessed by at least
    /// one non-volatile `load` or `store`, and is used solely by non-volatile loads/stores and
    /// constant-offset `ptr_add`s — passing a `slot_addr` unlocks post-inline SROA.
    pub sroa_ptr_param_mask: u64,
    /// Bit `i` is set if entry parameter `i` (`i < 64`) may escape the function (stored as a
    /// value into memory, returned, cast to integer, or passed to an unknown/escaping callee).
    /// `u64::MAX` when the function has >64 entry parameters or a malformed view; `0` means
    /// every entry parameter is proven non-escaping.
    pub escape_mask: u64,
    /// Canonical BLAKE3 digest over all summary fields for incremental ThinLTO early cutoff.
    pub summary_hash: [u8; 32],
}

/// Whether a reference stays meaningful in another function without importing external refs:
/// the body's own data, with no relocations and no source positions.
#[inline]
pub(crate) fn carried(view: View<'_>, reference: RefId) -> bool {
    let Some(rec) = view.try_reference(reference) else { return false };
    rec.kind == RefKind::Data.to_word()
        && view
            .datas
            .get(index(rec.place))
            .is_some_and(|data| data.relocs_len == 0 && data.positions_len == 0)
}

/// Operations that cannot move into a different call frame.
pub(crate) fn forbids_splice(op: Op) -> bool {
    matches!(
        op,
        Op::TailCall
            | Op::TailCallIndirect
            | Op::Suspend
            | Op::Cancelled
            | Op::Asm
            | Op::AsmBr
            | Op::StackPointer
            | Op::FrameAddress
            | Op::ReturnAddress
            | Op::DynAlloca
            | Op::StackSave
            | Op::StackRestore
    )
}

/// Error returned by [`FnSummary::try_compute`] on a malformed (unverified) view.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MalformedView {
    pub(crate) inst: usize,
    pub(crate) what: &'static str,
}

impl From<MalformedView> for crate::simplify::SimplifyError {
    fn from(error: MalformedView) -> Self {
        Self::Refused { inst: error.inst, what: error.what }
    }
}

impl FnSummary {
    /// Computes the [`FnSummary`] of `view` in a single linear pass using scratch in `alloc`.
    ///
    /// Expects a verified LIR [`View`]. If an unverified view has malformed operands or block
    /// edges, conservatively treats those edges as cyclic/open rather than panicking.
    pub fn compute<A: Allocator>(view: View<'_>, alloc: &A) -> FnSummary {
        Self::try_compute(view, alloc).unwrap_or_else(|_| {
            // No inlining, specialization or escape proofs survive a malformed body.
            let mut summary = FnSummary {
                insts: u32::try_from(view.len()).unwrap_or(u32::MAX),
                blocks: u32::try_from(view.blocks()).unwrap_or(u32::MAX),
                has_loops: true,
                has_forbidden_ops: true,
                has_return: false,
                is_closed: false,
                is_nounwind: false,
                is_cold: false,
                is_pure: false,
                inline_attr: Inline::Never,
                const_param_mask: 0,
                sroa_ptr_param_mask: 0,
                escape_mask: u64::MAX,
                summary_hash: [0; 32],
            };
            summary.summary_hash = summary.compute_hash();
            summary
        })
    }

    /// Checked variant for callers that refuse malformed unverified callees by error.
    pub(crate) fn try_compute<A: Allocator>(
        view: View<'_>,
        alloc: &A,
    ) -> Result<FnSummary, MalformedView> {
        // Structure checks the indexed tables, but edge arity is semantic. Escape
        // propagation requires every argument to have a destination parameter.
        let verified = crate::verify_in(view, alloc).map_err(|error| {
            use crate::verify::At;
            let inst = match error.at {
                At::Inst { inst, .. } => index(inst),
                At::Block(b) => index(view.block_starts.get(index(b)).copied().unwrap_or(0)),
                At::Func | At::Row { .. } => 0,
            };
            MalformedView { inst, what: error.rule }
        })?;
        compute_impl(verified.view(), alloc)
    }

    /// Returns `true` iff entry parameter `param_idx` is proven not to escape this function.
    #[inline]
    pub const fn param_non_escaping(&self, param_idx: usize) -> bool {
        param_idx < 64 && (self.escape_mask & (1u64 << param_idx)) == 0
    }

    /// Returns `true` iff every entry parameter is proven not to escape this function.
    #[inline]
    pub const fn all_params_non_escaping(&self) -> bool {
        self.escape_mask == 0
    }

    /// Returns a copy of this summary with `escape_mask` replaced (e.g. after bottom-up
    /// interprocedural SCC refinement) and `summary_hash` recomputed.
    #[inline]
    pub fn with_escape_mask(mut self, escape_mask: u64) -> Self {
        self.escape_mask = escape_mask;
        self.summary_hash = self.compute_hash();
        self
    }

    /// Computes the canonical BLAKE3 hash over all summary fields (excluding `summary_hash`).
    fn compute_hash(&self) -> [u8; 32] {
        let mut h = blaze_ids::Hasher::new("blaze v2 lir fn_summary 2");
        h.update(&self.insts.to_le_bytes());
        h.update(&self.blocks.to_le_bytes());
        let flags: u8 = u8::from(self.has_loops)
            | (u8::from(self.has_forbidden_ops) << 1)
            | (u8::from(self.has_return) << 2)
            | (u8::from(self.is_closed) << 3)
            | (u8::from(self.is_nounwind) << 4)
            | (u8::from(self.is_cold) << 5)
            | (u8::from(self.is_pure) << 6);
        h.update(&[flags, self.inline_attr.to_byte()]);
        h.update(&self.const_param_mask.to_le_bytes());
        h.update(&self.sroa_ptr_param_mask.to_le_bytes());
        h.update(&self.escape_mask.to_le_bytes());
        h.finish().0
    }
}

#[inline]
fn is_int_const(view: &View<'_>, v: u32) -> bool {
    let at = index(v);
    at < view.len()
        && view.flags(at) == Flags::NONE
        && matches!(view.op(at), Op::Iconst | Op::IconstWide)
}

#[inline]
fn propagates_const_dep(op: Op) -> bool {
    matches!(
        op,
        Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Neg
            | Op::Udiv
            | Op::Sdiv
            | Op::Urem
            | Op::Srem
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Not
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Rotl
            | Op::Rotr
            | Op::Umulhi
            | Op::Smulhi
            | Op::UaddSat
            | Op::SaddSat
            | Op::UsubSat
            | Op::SsubSat
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
            | Op::Clz
            | Op::Ctz
            | Op::Popcnt
            | Op::Bswap
            | Op::Bitrev
            | Op::Zext
            | Op::Sext
            | Op::Trunc
            | Op::Bitcast
            | Op::Freeze
            | Op::Fneg
            | Op::Fabs
            | Op::Fadd
            | Op::Fsub
            | Op::Fmul
            | Op::Fdiv
            | Op::Fpext
            | Op::Fptrunc
            | Op::FptoUi
            | Op::FptoSi
            | Op::UitoFp
            | Op::SitoFp
            | Op::Project
            | Op::Select
    )
}

fn compute_impl<A: Allocator>(
    view: View<'_>,
    alloc: &A,
) -> Result<FnSummary, MalformedView> {
    let len = view.len();
    let blocks = view.blocks();
    let Ok(insts) = u32::try_from(len) else {
        return Err(MalformedView { inst: 0, what: "too many instructions" });
    };
    let Ok(block_count) = u32::try_from(blocks) else {
        return Err(MalformedView { inst: 0, what: "too many blocks" });
    };
    let attrs = FnAttrs(view.head.attrs);

    let mut has_forbidden_ops = (attrs.0 & FnAttrs::NAKED) != 0;
    let mut has_return = false;
    let mut is_closed = true;

    let entry_params = view.params(Block(0));
    let tracked_params = entry_params.len().min(64);

    // Per-instruction dependency bitmasks (only allocated when entry has tracked params).
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut const_dep = if tracked_params > 0 {
        let Ok(buffer) = (with alloc = grant { Vec::try_with_capacity(len) }) else {
            return Err(MalformedView { inst: 0, what: "dependency allocation failed" });
        };
        let mut dep = guard_vec(buffer, grant);
        dep.resize(len, 0u64);
        dep
    } else {
        guard_vec(Vec::new(), grant)
    };

    let mut ptr_candidate = 0u64;
    for i in 0..tracked_params {
        let p = entry_params.start + i;
        let invalid = MalformedView { inst: p, what: "invalid entry parameter" };
        *const_dep.get_mut(p).ok_or(invalid)? = 1u64 << i;
        if Ty(*view.tys.get(p).ok_or(invalid)?) == Ty::PTR {
            ptr_candidate |= 1u64 << i;
        }
    }

    let mut ptr_origin = if ptr_candidate != 0 {
        let Ok(buffer) = (with alloc = grant { Vec::try_with_capacity(len) }) else {
            return Err(MalformedView { inst: 0, what: "pointer origin allocation failed" });
        };
        let mut v = guard_vec(buffer, grant);
        v.resize(len, 0u64);
        for i in 0..tracked_params {
            let p = entry_params.start + i;
            if (ptr_candidate & (1u64 << i)) != 0 {
                *v.get_mut(p).ok_or(MalformedView { inst: p, what: "invalid pointer parameter" })? =
                    1u64 << i;
            }
        }
        v
    } else {
        guard_vec(Vec::new(), grant)
    };

    let mut const_param_mask = 0u64;
    let mut ptr_used = 0u64;
    let mut ptr_escaped = 0u64;
    let mut saw_back_or_self_edge = false;
    let mut saw_forward_val_ref = false;

    // Single linear pass over blocks and their instructions.
    for b in 0..block_count {
        let range = view.block(Block(b));
        if range.is_empty() {
            return Err(MalformedView { inst: range.start, what: "empty or invalid block" });
        }
        for at in range {
            let op = view.checked_op(at).ok_or(MalformedView { inst: at, what: "invalid opcode or tag" })?;
            has_return |= op == Op::Return;
            has_forbidden_ops |= forbids_splice(op);

            // Inspect operands (refs, successor blocks, and value dependencies).
            let mut dep_union = 0u64;
            let mut op_val_idx = 0u32;
            let mut first_val = 0u32;
            let mut second_val = 0u32;

            let mut invalid_operand = false;
            let mut visit_word = |word: Word| {
                match word {
                    Word::Of(Field::Ref, r) => {
                        if !carried(view, RefId(r)) {
                            is_closed = false;
                        }
                    }
                    Word::Block(to) => {
                        if index(to) >= blocks {
                            invalid_operand = true;
                        }
                        if to <= b {
                            saw_back_or_self_edge = true;
                        }
                    }
                    Word::Value(v) => {
                        if op_val_idx == 0 {
                            first_val = v;
                        } else if op_val_idx == 1 {
                            second_val = v;
                        }
                        op_val_idx = op_val_idx.saturating_add(1);
                        let vs = index(v);
                        invalid_operand |= vs >= len;
                        if vs >= at && tracked_params > 0 {
                            saw_forward_val_ref = true;
                        }
                        if tracked_params > 0 {
                            match const_dep.get(vs) {
                                Some(&dep) => dep_union |= dep,
                                None => invalid_operand = true,
                            }
                        }
                    }
                    Word::Of(..) => {}
                }
            };

            let invalid = MalformedView { inst: at, what: "invalid instruction column or operand" };
            let data = *view.data.get(at).ok_or(invalid)?;
            match op.info().layout {
                Layout::None => {}
                Layout::Data(Field::Ref) => {
                    visit_word(Word::Of(Field::Ref, data));
                }
                Layout::Data(Field::Value) => {
                    visit_word(Word::Value(data));
                }
                Layout::Data(Field::Block) => {
                    visit_word(Word::Block(data));
                }
                Layout::Data(
                    Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
                    | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm | Field::Target
                    | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
                ) => {}
                Layout::Extra(fields) => {
                    let words = view.extra.get(index(data)..)
                        .ok_or(MalformedView { inst: at, what: "invalid operand offset" })?;
                    let ty = Ty(*view.tys.get(at).ok_or(invalid)?);
                    if walk(words, fields, ty, view.tys, &mut |word| {
                        visit_word(word);
                        Ok::<(), Infallible>(())
                    }).is_err() {
                        return Err(MalformedView {
                            inst: at,
                            what: "operands that run past their words",
                        });
                    }
                }
            }
            if invalid_operand {
                return Err(MalformedView { inst: at, what: "invalid block or value operand" });
            }

            if tracked_params > 0 {
                // Const-param sensitivity: Br, Switch, Select, Icmp, Fcmp.
                if matches!(op, Op::Br | Op::Switch | Op::Select) {
                    if index(first_val) < len {
                        const_param_mask |= *const_dep.get(index(first_val)).ok_or(invalid)?;
                    }
                } else if matches!(op, Op::Icmp | Op::Fcmp) {
                    if index(first_val) < len {
                        const_param_mask |= *const_dep.get(index(first_val)).ok_or(invalid)?;
                    }
                    if index(second_val) < len {
                        const_param_mask |= *const_dep.get(index(second_val)).ok_or(invalid)?;
                    }
                }
                if propagates_const_dep(op) {
                    *const_dep.get_mut(at).ok_or(invalid)? |= dep_union;
                }
            }

            // SROA pointer-param tracking.
            if ptr_candidate != 0 && op != Op::Param {
                if op == Op::Load {
                    let addr = index(first_val);
                    if addr < len {
                        let origin = *ptr_origin.get(addr).ok_or(invalid)?;
                        if origin != 0 {
                            if view.flags(at).contains(Flags::VOLATILE) {
                                ptr_escaped |= origin;
                            } else {
                                ptr_used |= origin;
                            }
                        }
                    }
                } else if op == Op::Store {
                    // Operand 0 is stored value (escapes if it's a tracked pointer);
                    // Operand 1 is destination address (non-escaping if non-volatile).
                    let val = index(first_val);
                    let addr = index(second_val);
                    if val < len {
                        ptr_escaped |= *ptr_origin.get(val).ok_or(invalid)?;
                    }
                    if addr < len {
                        let origin = *ptr_origin.get(addr).ok_or(invalid)?;
                        if origin != 0 {
                            if view.flags(at).contains(Flags::VOLATILE) {
                                ptr_escaped |= origin;
                            } else {
                                ptr_used |= origin;
                            }
                        }
                    }
                } else if op == Op::PtrAdd {
                    let base = index(first_val);
                    if base < len {
                        let origin = *ptr_origin.get(base).ok_or(invalid)?;
                        if origin != 0 {
                            if is_int_const(&view, second_val) {
                                *ptr_origin.get_mut(at).ok_or(invalid)? |= origin;
                            } else {
                                ptr_escaped |= origin;
                            }
                        }
                    }
                } else {
                    // Any other instruction reading a tracked pointer escapes it.
                    mark_escaped_values(&view, at, &ptr_origin, &mut ptr_escaped)?;
                }
            }
        }
    }

    // Rare fallback: if a non-RPO block layout caused a forward value reference (`v >= at`),
    // run one cleanup pass so `const_param_mask` and `ptr_escaped` are 100% exact.
    if saw_forward_val_ref && tracked_params > 0 {
        for at in 0..len {
            let invalid = MalformedView { inst: at, what: "invalid forward operand" };
            let op = view.op(at);
            if op == Op::Param {
                continue;
            }
            if ptr_candidate != 0 {
                if op == Op::Load {
                    let addr = index(view.operands(at).value().0);
                    if addr < len {
                        let origin = *ptr_origin.get(addr).ok_or(invalid)?;
                        if origin != 0 {
                            if view.flags(at).contains(Flags::VOLATILE) {
                                ptr_escaped |= origin;
                            } else {
                                ptr_used |= origin;
                            }
                        }
                    }
                } else if op == Op::Store {
                    let mut o = view.operands(at);
                    let val = index(o.value().0);
                    let addr = index(o.value().0);
                    if val < len {
                        ptr_escaped |= *ptr_origin.get(val).ok_or(invalid)?;
                    }
                    if addr < len {
                        let origin = *ptr_origin.get(addr).ok_or(invalid)?;
                        if origin != 0 {
                            if view.flags(at).contains(Flags::VOLATILE) {
                                ptr_escaped |= origin;
                            } else {
                                ptr_used |= origin;
                            }
                        }
                    }
                } else if op == Op::PtrAdd {
                    let mut o = view.operands(at);
                    let base = index(o.value().0);
                    let off = o.value().0;
                    if base < len {
                        let origin = *ptr_origin.get(base).ok_or(invalid)?;
                        if origin != 0 && !is_int_const(&view, off) {
                            ptr_escaped |= origin;
                        }
                    }
                } else {
                    mark_escaped_values(&view, at, &ptr_origin, &mut ptr_escaped)?;
                }
            }
            if matches!(op, Op::Br | Op::Switch | Op::Select) {
                let v = index(view.operands(at).value().0);
                if v < len {
                    const_param_mask |= *const_dep.get(v).ok_or(invalid)?;
                }
            } else if matches!(op, Op::Icmp | Op::Fcmp) {
                let mut o = view.operands(at);
                o.word();
                let a = index(o.value().0);
                let b = index(o.value().0);
                if a < len {
                    const_param_mask |= *const_dep.get(a).ok_or(invalid)?;
                }
                if b < len {
                    const_param_mask |= *const_dep.get(b).ok_or(invalid)?;
                }
            }
        }
    }

    // Exact cycle check: fast-path zero allocations when all edges go forward (`to > from`).
    let has_loops = if !saw_back_or_self_edge {
        false
    } else {
        !is_acyclic_kahn(view, block_count, alloc)?
    };

    let sroa_ptr_param_mask = (ptr_candidate & ptr_used) & !ptr_escaped;
    let escape_mask = if entry_params.len() > 64 {
        u64::MAX
    } else if tracked_params == 0 {
        0
    } else {
        crate::simplify::escape::summarize_escape(view, alloc).param_escapes
    };

    let mut summary = FnSummary {
        insts,
        blocks: block_count,
        has_loops,
        has_forbidden_ops,
        has_return,
        is_closed,
        is_nounwind: (view.head.attrs & FnAttrs::NOUNWIND) != 0,
        is_cold: (view.head.attrs & FnAttrs::COLD) != 0,
        is_pure: (view.head.attrs & FnAttrs::PURE) != 0,
        inline_attr: attrs.inline(),
        const_param_mask,
        sroa_ptr_param_mask,
        escape_mask,
        summary_hash: [0u8; 32],
    };
    summary.summary_hash = summary.compute_hash();
    Ok(summary)
}

#[inline]
fn mark_escaped_values(
    view: &View<'_>,
    at: usize,
    ptr_origin: &[u64],
    ptr_escaped: &mut u64,
) -> Result<(), MalformedView> {
    let invalid = MalformedView { inst: at, what: "invalid pointer operand" };
    let mut origins = Some(0u64);
    view.try_each_value(at, |v| {
        origins = origins.and_then(|mask| ptr_origin.get(index(v)).map(|&origin| mask | origin));
    }).ok_or(invalid)?;
    *ptr_escaped |= origins.ok_or(invalid)?;
    Ok(())
}

/// Kahn's topological order over the verified block graph. Revisit terminators
/// instead of allocating a second copy of every edge.
fn is_acyclic_kahn<A: Allocator>(
    view: View<'_>,
    block_count: u32,
    alloc: &A,
) -> Result<bool, MalformedView> {
    let blocks = view.blocks();
    let allocation = MalformedView { inst: 0, what: "cycle analysis allocation failed" };
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let Ok(buffer) = (with alloc = grant { Vec::try_with_capacity(blocks) }) else {
        return Err(allocation);
    };
    let mut incoming = guard_vec(buffer, grant);
    incoming.resize(blocks, 0usize);
    let invalid = MalformedView { inst: 0, what: "invalid successor or edge count" };
    for b in 0..block_count {
        let mut valid = Some(());
        crate::cfg::for_each_succ(&view, b, |to| {
            valid = valid.and_then(|()| {
                let count = incoming.get_mut(index(to))?;
                *count = count.checked_add(1)?;
                Some(())
            });
        });
        valid.ok_or(invalid)?;
    }
    let Ok(buffer) = (with alloc = grant { Vec::try_with_capacity(blocks) }) else {
        return Err(allocation);
    };
    let mut ready = guard_vec(buffer, grant);
    for (b, &count) in (0..block_count).zip(incoming.iter()) {
        if count == 0 {
            ready.push(b);
        }
    }
    let mut done = 0usize;
    while let Some(b) = ready.pop() {
        done += 1;
        let mut valid = Some(());
        crate::cfg::for_each_succ(&view, b, |to| {
            valid = valid.and_then(|()| {
                let count = incoming.get_mut(index(to))?;
                *count = count.checked_sub(1)?;
                if *count == 0 {
                    ready.push(to);
                }
                Some(())
            });
        });
        valid.ok_or(invalid)?;
    }
    Ok(done == blocks)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{Flags, FnSummary, Op, Ty};
    use crate::tests::{must_ok, must_ok_msg};
    use crate::{
        BlockKind,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::Conv,
    };

    #[test]
    fn stack_pointer_requires_its_own_frame() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let sp = b.machine(Op::StackPointer);
        b.ret(&[sp]);
        let func = must_ok_msg(b.finish_checked(), "stack pointer body builds");
        assert!(FnSummary::compute(func.view(), &TestHeap).has_forbidden_ops);
    }

    #[test]
    fn summary_tracks_non_escaping_vs_escaping_params_and_updates_hash() {
        // Non-escaping pointer consumer: fn(p: ptr) -> i64 { return load p; }
        let mut b = Builder::<TestHeap, Full>::new_in(32, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.param(Ty::PTR);
        let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::default());
        b.ret(&[v]);
        let func = must_ok(b.finish_checked());

        let sum = FnSummary::compute(func.view(), &TestHeap);
        assert_eq!(sum.escape_mask, 0);
        assert!(sum.param_non_escaping(0));
        assert!(sum.all_params_non_escaping());

        let refined = sum.with_escape_mask(1);
        assert_eq!(refined.escape_mask, 1);
        assert!(!refined.param_non_escaping(0));
        assert!(!refined.all_params_non_escaping());
        assert_ne!(
            refined.summary_hash, sum.summary_hash,
            "escape_mask must participate in FnSummary::summary_hash"
        );

        // Escaping pointer consumer: fn(p: ptr, out: ptr) { store p into out; }
        let mut b2 = Builder::<TestHeap, Full>::new_in(32, TestHeap);
        let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b2.set_signature(sig2);
        let e2 = b2.create_block(BlockKind::Normal);
        b2.begin(e2);
        let p0 = b2.param(Ty::PTR);
        let out = b2.param(Ty::PTR);
        b2.store(Flags::NONE, p0, out, 0, MemAttrs::default());
        b2.ret(&[]);
        let func2 = must_ok(b2.finish_checked());

        let sum2 = FnSummary::compute(func2.view(), &TestHeap);
        assert_eq!(sum2.escape_mask & 1, 1, "stored pointer param 0 must be marked escaping");
        assert_eq!(sum2.escape_mask & 2, 0, "destination address param 1 must stay non-escaping");
        assert!(!sum2.param_non_escaping(0));
        assert!(sum2.param_non_escaping(1));
        assert!(!sum2.all_params_non_escaping());
    }
}
