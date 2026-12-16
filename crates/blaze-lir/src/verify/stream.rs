//! Verify builder-generated LIR while its operations and operand words are borrowed.

use core::alloc::Allocator;
use core::ops::Range;

use blaze_own::Vec;

use crate::func::{CompoundRec, FnAttrs, Head, LirTablesView, NONE, ParamRec, RefRec, SigRec, SlotRec};

use super::{
    At, Block, BlockKind, CfgAnalysis, Conv, EdgeKind, Field, Flags, Layout, MemoryFact, Op, Operands,
    Result, SigId, Ty, Value, VerifyError, View, WalkError, Word, block, check_memory,
    check_op_result, check_ty, func, index, inline_word, memory_fact, operand_edges, optional,
    structure_debug, structure_tables, types, walk, within,
};

struct BlockFacts {
    kind: BlockKind,
    first_value: u32,
    parameters: u32,
    successors: Range<usize>,
    first_arguments: Option<Range<usize>>,
    predecessor_count: u32,
    has_return_edge: bool,
}

struct CrossBlockUse {
    defining: Block,
    user: Block,
    at: At,
}

/// Structural and semantic checks for a native builder stream without coroutine operations.
///
/// The caller feeds builder callbacks in execution order and forwards them to its consumer
/// only while [`Self::is_valid`] holds. [`Self::finish`] checks the completed CFG and metadata
/// before any selected output is committed. It keeps SSA types, block signatures and CFG facts,
/// without saving operations or operand payloads.
pub struct StreamVerifier<A: Allocator + Copy> {
    tys: Vec<u16, A>,
    // Sparse, sorted by emission order. Keep only facts a later memory operation can use.
    memory_facts: Vec<(Value, MemoryFact), A>,
    checked_slots: Vec<SlotRec, A>,
    checked_refs: Vec<RefRec, A>,
    blocks: Vec<BlockFacts, A>,
    layout: Vec<Block, A>,
    successors: Vec<u32, A>,
    argument_types: Vec<u16, A>,
    edge_definitions: Vec<(Value, Block), A>,
    cross_block_uses: Vec<CrossBlockUse, A>,
    checked_sigs: Vec<SigRec, A>,
    checked_sig_params: Vec<ParamRec, A>,
    checked_compounds: Vec<CompoundRec, A>,
    checked_compound_tys: Vec<u16, A>,
    own_sig: Option<SigRec>,
    head: Option<Head>,
    params_open: bool,
    ended: bool,
    first_error: Option<VerifyError>,
}

impl<A: Allocator + Copy> StreamVerifier<A> {
    pub fn new(alloc: A) -> Self {
        Self {
            tys: Vec::new_in(alloc),
            memory_facts: Vec::new_in(alloc),
            checked_slots: Vec::new_in(alloc),
            checked_refs: Vec::new_in(alloc),
            blocks: Vec::new_in(alloc),
            layout: Vec::new_in(alloc),
            successors: Vec::new_in(alloc),
            argument_types: Vec::new_in(alloc),
            edge_definitions: Vec::new_in(alloc),
            cross_block_uses: Vec::new_in(alloc),
            checked_sigs: Vec::new_in(alloc),
            checked_sig_params: Vec::new_in(alloc),
            checked_compounds: Vec::new_in(alloc),
            checked_compound_tys: Vec::new_in(alloc),
            own_sig: None,
            head: None,
            params_open: false,
            ended: false,
            first_error: None,
        }
    }

    pub fn is_valid(&self) -> bool {
        self.first_error.is_none()
    }

    pub fn value_ty(&self, value: Value) -> Ty {
        self.tys.get(value.index()).copied().map_or(Ty::NONE, Ty)
    }

    pub fn value_count(&self) -> u32 {
        u32::try_from(self.tys.len()).unwrap_or(NONE)
    }

    pub fn create_block(&mut self, kind: BlockKind) -> Block {
        let id = Block(u32::try_from(self.blocks.len()).unwrap_or(NONE));
        if id.0 == NONE {
            self.refuse(func("more blocks than a u32 counts"));
        } else {
            self.blocks.push(BlockFacts {
                kind,
                first_value: NONE,
                parameters: 0,
                successors: 0..0,
                first_arguments: None,
                predecessor_count: 0,
                has_return_edge: false,
            });
        }
        id
    }

    pub fn begin_block(&mut self, id: Block, tables: &LirTablesView<'_>) {
        if self.is_valid() {
            if let Err(error) = self.start_block(id, tables) {
                self.refuse(error);
            }
        }
    }

    // Instructions are discarded after checking, so later callbacks may only append rows.
    fn check_table_prefixes(
        &self,
        tables: &LirTablesView<'_>,
    ) -> core::result::Result<(), &'static str> {
        if !tables.slots.starts_with(self.checked_slots.as_slice()) {
            return Err("slot table changed after entry");
        }
        if !tables.refs.starts_with(self.checked_refs.as_slice()) {
            return Err("reference table changed after entry");
        }
        if !tables.sigs.starts_with(self.checked_sigs.as_slice())
            || !tables.sig_params.starts_with(self.checked_sig_params.as_slice())
            || !tables.compounds.starts_with(self.checked_compounds.as_slice())
            || !tables.compound_tys.starts_with(self.checked_compound_tys.as_slice())
        {
            return Err("signature tables changed after entry");
        }
        Ok(())
    }

    fn record_tables_fast(
        &mut self,
        tables: &LirTablesView<'_>,
    ) -> core::result::Result<(), &'static str> {
        if tables.slots.len() < self.checked_slots.len() {
            return Err("slot table changed after entry");
        }
        if tables.refs.len() < self.checked_refs.len() {
            return Err("reference table changed after entry");
        }
        if tables.sigs.len() < self.checked_sigs.len()
            || tables.sig_params.len() < self.checked_sig_params.len()
            || tables.compounds.len() < self.checked_compounds.len()
            || tables.compound_tys.len() < self.checked_compound_tys.len()
        {
            return Err("signature tables changed after entry");
        }
        if let Some(expected_own) = self.own_sig {
            if tables.sigs.get(tables.head.sig as usize).copied() != Some(expected_own) {
                return Err("signature tables changed after entry");
            }
        }
        let slots = self.checked_slots.len();
        self.checked_slots.extend_from_slice(&tables.slots[slots..]);
        let refs = self.checked_refs.len();
        self.checked_refs.extend_from_slice(&tables.refs[refs..]);
        let sigs = self.checked_sigs.len();
        let params = self.checked_sig_params.len();
        let compounds = self.checked_compounds.len();
        let compound_tys = self.checked_compound_tys.len();
        self.checked_sigs.extend_from_slice(&tables.sigs[sigs..]);
        self.checked_sig_params.extend_from_slice(&tables.sig_params[params..]);
        self.checked_compounds.extend_from_slice(&tables.compounds[compounds..]);
        self.checked_compound_tys.extend_from_slice(&tables.compound_tys[compound_tys..]);
        Ok(())
    }

    fn start_block(&mut self, id: Block, tables: &LirTablesView<'_>) -> Result {
        self.record_tables_fast(tables).map_err(func)?;
        let ordinal = self.layout.len();
        if ordinal != 0 && !self.ended {
            return Err(block(ordinal - 1, "a block whose last instruction is not a terminator"));
        }
        let first = self.value_count();
        let facts = self
            .blocks
            .get_mut(id.index())
            .ok_or_else(|| block(ordinal, "a block begun without being declared"))?;
        if facts.first_value != NONE {
            return Err(block(ordinal, "a block begun twice"));
        }
        if ordinal == 0 {
            if facts.kind.is_landing() {
                return Err(block(0, "an entry block that is a landing block"));
            }
            if !matches!(tables.head.ptr_bits, 32 | 64) {
                return Err(func("a pointer width that is neither 32 nor 64"));
            }
            if tables.head.attrs & !FnAttrs::ALL != 0 {
                return Err(func("function attributes past the known ones"));
            }
            let own = check_native_signature(tables)?;
            self.head = Some(tables.head);
            self.own_sig = Some(own);
        } else if self.head != Some(tables.head) {
            return Err(func("function metadata changed after entry"));
        }
        facts.first_value = first;
        let edge_start = self.successors.len();
        facts.successors = edge_start..edge_start;
        self.layout.push(id);
        self.params_open = true;
        self.ended = false;
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "verify a LIR sink callback without copying its payload"
    )]
    pub fn push_op(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        attrs: u32,
        loc: u32,
        tables: &LirTablesView<'_>,
    ) {
        if self.is_valid() {
            let words = match op.info().layout {
                Layout::None => &[],
                Layout::Data(_) => core::slice::from_ref(&data),
                Layout::Extra(_) => extra,
            };
            let at = At::Inst { inst: val.0, op: op.name() };
            let check = if matches!(op.info().layout, Layout::None) && data != 0 {
                Err("a `data` word where its operation has no operand")
            } else {
                self.check_instruction(val, op, flags, ty, words, attrs, loc, tables, at)
            };
            if let Err(rule) = check {
                self.refuse(VerifyError { at, rule });
            }
        }
        // The builder still reads types after a refusal to return its first error on finish.
        self.tys.push(ty.0);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "check the borrowed instruction and its metadata"
    )]
    fn check_instruction(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        words: &[u32],
        attrs: u32,
        loc: u32,
        tables: &LirTablesView<'_>,
        at: At,
    ) -> core::result::Result<(), &'static str> {
        let Some(&current) = self.layout.last() else {
            return Err("an instruction before any block");
        };
        if self.ended {
            return Err("an instruction after its block's terminator");
        }
        if op == Op::Param && !self.params_open {
            return Err("a parameter after an instruction of its block");
        }
        if val.0 == NONE || val.0 != self.value_count() {
            return Err("an instruction outside SSA emission order");
        }
        if self.head != Some(tables.head) {
            return Err("function metadata changed after entry");
        }
        self.record_tables_fast(tables)?;
        if matches!(op, Op::Suspend | Op::Cancelled) {
            return Err("an unsplit coroutine operation");
        }
        if op == Op::GpuDiscard {
            return Err("`gpu_discard` is only valid in `gpu_fragment` functions");
        }

        let mut view = tables.with_ops(&[], &[], &self.tys, &[], &[], &[], &[], &[], &[]);
        view.slots = &self.checked_slots;
        check_ty(&view, ty)?;
        check_op_result(op, flags, ty)?;
        if !optional(attrs, view.mem_attrs.len()) {
            return Err("an `attrs` word past `mem_attrs`");
        }
        if attrs != 0 && matches!(op.info().attrs, crate::op::AttrUse::None) {
            return Err("memory attributes on an operation that takes none");
        }
        if !optional(loc, view.spans.len()) {
            return Err("a location past `spans`");
        }

        let first_value = self.blocks[current.index()].first_value;
        let cross_uses = &mut self.cross_block_uses;
        let mut visit = |word| {
            index(&view, word, self.tys.len(), self.blocks.len())?;
            // Compare each referenced row at use as well as the whole prefix at finish.
            // Otherwise a temporary change restored after a call could evade the check.
            if let Word::Of(Field::Ref, row) = word {
                if view.refs[row as usize] != self.checked_refs[row as usize] {
                    return Err("reference table changed after entry");
                }
            }
            if let Word::Value(value) = word {
                if self.tys[value as usize] == Ty::NONE.0 {
                    return Err("a use of an instruction that makes no value");
                }
                let edge_definition = self
                    .edge_definitions
                    .binary_search_by_key(&value, |(val, _)| val.0)
                    .ok()
                    .map(|index| self.edge_definitions[index].1);
                let defining = if let Some(target) = edge_definition {
                    target
                } else if value >= first_value {
                    current
                } else {
                    let ordinal = self
                        .layout
                        .partition_point(|id| self.blocks[id.index()].first_value <= value);
                    self.layout[ordinal - 1]
                };
                if defining != current {
                    cross_uses.push(CrossBlockUse { defining, user: current, at });
                }
            }
            Ok(())
        };
        match op.info().layout {
            Layout::None => {}
            Layout::Data(field) => visit(inline_word(field, words[0]))?,
            Layout::Extra(fields) => {
                let taken =
                    walk(words, fields, ty, view.tys, &mut visit).map_err(|error| match error {
                        WalkError::Short => "operands past the end of the instruction",
                        WalkError::NoScrutinee => "cases with no scrutinee before them",
                        WalkError::Visit(rule) => rule,
                    })?;
                if taken != words.len() {
                    return Err("operand words the instruction does not take");
                }
            }
        }
        let operands = Operands::from_words(words, view.tys, ty);
        let own = view.sig(SigId(view.head.sig));
        types(&view, operands, op, flags, ty, &own, self.tys.allocator())?;
        check_memory(&view, operands, op, ty, |value| {
            match self.memory_facts.binary_search_by_key(&value, |(v, _)| *v) {
                Ok(i) => Some(self.memory_facts[i].1),
                Err(_) => None,
            }
        })?;
        if op == Op::SlotAddr || Ty::int(view.head.ptr_bits) == Some(ty) {
            if let Some(fact) = memory_fact(op, operands, view.head.ptr_bits) {
                self.memory_facts.push((val, fact));
            }
        }
        let current_facts = &mut self.blocks[current.index()];
        if self.params_open && Some(&current) == self.layout.first() {
            let count = current_facts.parameters as usize;
            if op == Op::Param {
                if own.params.get(count).is_none_or(|param| param.ty != ty.0) {
                    return Err("an entry parameter that does not match the signature");
                }
            } else if count != own.params.len() {
                return Err("entry parameters that are not the signature's");
            }
        }
        if op == Op::Param {
            current_facts.parameters += 1;
        } else {
            self.params_open = false;
        }
        if op.is_terminator() {
            let mut result = Ok(());
            operand_edges(op, operands, |edge| {
                if result.is_err() {
                    return;
                }
                let target = &mut self.blocks[edge.to.index()];
                let landing = target.kind.is_landing();
                if Some(&edge.to) == self.layout.first() {
                    result = Err("an edge to the entry block, which has no predecessors");
                    return;
                }
                target.predecessor_count += 1;
                self.successors.push(edge.to.0);
                match edge.kind {
                    EdgeKind::Plain(args) if !landing => {
                        let types = args.iter().map(|arg| self.tys[arg.index()]);
                        if let Some(range) = &target.first_arguments {
                            if !types.eq(self.argument_types[range.clone()].iter().copied()) {
                                result = Err("edges disagreeing on their block's parameter types");
                            }
                        } else {
                            let start = self.argument_types.len();
                            self.argument_types.extend(types);
                            target.first_arguments = Some(start..self.argument_types.len());
                        }
                    }
                    EdgeKind::Plain(_) => {
                        result = Err("a jump to a landing block, which only unwind edges reach");
                    }
                    EdgeKind::Normal if !landing => {
                        target.has_return_edge = true;
                        if !ty.is_none() {
                            self.edge_definitions.push((val, edge.to));
                        }
                        result = require_no_arguments(target, self.argument_types.len());
                    }
                    EdgeKind::Label if !landing => {
                        result = require_no_arguments(target, self.argument_types.len());
                    }
                    EdgeKind::Unwind if landing => {}
                    EdgeKind::Normal | EdgeKind::Label | EdgeKind::Unwind | EdgeKind::Suspend => {
                        result = Err("an edge to a block of the wrong kind");
                    }
                }
            });
            result?;
            self.blocks[current.index()].successors.end = self.successors.len();
            self.ended = true;
        }
        Ok(())
    }

    fn refuse(&mut self, error: VerifyError) {
        if self.first_error.is_none() {
            self.first_error = Some(error);
        }
    }

    pub fn finish(self, tables: &LirTablesView<'_>) -> Result {
        if let Some(error) = self.first_error {
            return Err(error);
        }
        let Some(&entry) = self.layout.first() else {
            return Err(func("no blocks: a function has an entry block"));
        };
        if !self.ended {
            return Err(block(
                self.layout.len() - 1,
                "a block whose last instruction is not a terminator",
            ));
        }
        if self.head != Some(tables.head) {
            return Err(func("function metadata changed after entry"));
        }
        self.check_table_prefixes(tables).map_err(func)?;
        let _ = check_native_signature(tables)?;
        let view: View<'_> = tables.with_ops(&[], &[], &self.tys, &[], &[], &[], &[], &[], &[]);
        structure_tables(&view)?;
        structure_debug(&view)?;
        for (ordinal, &id) in self.layout.iter().enumerate() {
            let facts = &self.blocks[id.index()];
            let start = facts.first_value as usize;
            let params = &self.tys[start..][..facts.parameters as usize];
            if facts.kind.is_landing() && params != [Ty::PTR.0] {
                return Err(block(
                    ordinal,
                    "a landing block whose parameters are not the one exception pointer",
                ));
            }
            if let Some(range) = &facts.first_arguments {
                if params != &self.argument_types[range.clone()] {
                    return Err(block(ordinal, "arguments that are not their block's parameters"));
                }
            }
            if facts.has_return_edge && facts.predecessor_count != 1 {
                return Err(block(ordinal, "a return edge to a block with another predecessor"));
            }
        }
        for facts in &self.blocks {
            if facts.first_value == NONE && facts.predecessor_count != 0 {
                return Err(func("an edge to a block that was never begun"));
            }
        }
        if !self.cross_block_uses.is_empty() {
            let cfg = CfgAnalysis::build_from_edges(
                self.blocks.len(),
                entry.0,
                |id, emit| {
                    for &target in &self.successors[self.blocks[id as usize].successors.clone()] {
                        emit(target);
                    }
                },
                *self.blocks.allocator(),
            );
            for use_ in self.cross_block_uses {
                if cfg.is_reachable(use_.user.0) && !cfg.dominates(use_.defining.0, use_.user.0) {
                    return Err(VerifyError {
                        at: use_.at,
                        rule: "a use its value does not dominate",
                    });
                }
            }
        }
        Ok(())
    }
}

fn check_native_signature(tables: &LirTablesView<'_>) -> Result<SigRec> {
    let sig = tables
        .sigs
        .get(tables.head.sig as usize)
        .copied()
        .ok_or_else(|| func("its own signature past `sigs`"))?;
    if !within(sig.first, u32::from(sig.params) + u32::from(sig.rets), tables.sig_params.len()) {
        return Err(func("its own signature's parameters past `sig_params`"));
    }
    if Conv::from_byte(sig.conv).is_none_or(Conv::is_gpu) {
        return Err(func("a streaming signature outside native conventions"));
    }
    Ok(sig)
}

fn require_no_arguments(
    target: &mut BlockFacts,
    point: usize,
) -> core::result::Result<(), &'static str> {
    if target.first_arguments.as_ref().is_some_and(|range| !range.is_empty()) {
        return Err("edges disagreeing on their block's parameter types");
    }
    target.first_arguments = Some(point..point);
    Ok(())
}

#[cfg(test)]
mod tests {
    use alloc::alloc::Global;

    use crate::flags::{AtomicRmw, Ordering};
    use crate::func::{LirTables, RefKind};

    use super::*;

    #[test]
    fn stream_checks_constant_dyn_alloca_alignment() {
        let cases: &[(Op, u32, &[u32], bool)] = &[
            (Op::Iconst, 0, &[], false),
            (Op::Iconst, 3, &[], false),
            (Op::Iconst, 8, &[], true),
            (Op::IconstWide, 0, &[1, 1], false),
            (Op::IconstWide, 0, &[0, 1], true),
        ];
        for &(op, data, words, valid) in cases {
            let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
            tables.sigs.push(SigRec { conv: Conv::C as u8, ..SigRec::default() });
            let view = tables.view();
            let mut verifier = StreamVerifier::new(Global);
            let entry = verifier.create_block(BlockKind::Normal);
            verifier.begin_block(entry, &view);
            verifier.push_op(Value(0), Op::Iconst, Flags::NONE, Ty::I64, 16, &[], 0, 0, &view);
            verifier.push_op(Value(1), op, Flags::NONE, Ty::I64, data, words, 0, 0, &view);
            verifier.push_op(Value(2), Op::DynAlloca, Flags::NONE, Ty::PTR, 0, &[0, 1], 0, 0, &view);
            verifier.push_op(Value(3), Op::Return, Flags::NONE, Ty::NONE, 0, &[0], 0, 0, &view);
            let result = verifier.finish(&view);
            if valid {
                result.unwrap();
            } else {
                assert_eq!(result.unwrap_err().rule, "a constant dyn_alloca alignment that is not a power of two");
            }
        }
    }

    #[test]
    fn stream_checks_direct_atomic_slot_size_and_alignment() {
        let relaxed = Flags::NONE.with_ordering(Ordering::Relaxed);
        let pair = Ty::compound(0).unwrap();
        let ops: &[(Op, Ty, Flags, &[u32])] = &[
            (Op::AtomicLoad, Ty::I64, relaxed, &[]),
            (Op::AtomicStore, Ty::NONE, relaxed, &[1, 0]),
            (Op::AtomicRmw, Ty::I64, relaxed, &[AtomicRmw::Add as u32, 0, 1]),
            (Op::Cmpxchg, pair, relaxed.with_failure(Ordering::Relaxed), &[0, 1, 1]),
        ];
        for &(op, ty, flags, words) in ops {
            for (size, align, valid) in [(4, 3, false), (8, 2, false), (8, 3, true)] {
                let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
                tables.sigs.push(SigRec { conv: Conv::C as u8, ..SigRec::default() });
                tables.slots.push(SlotRec { size, align, ..SlotRec::default() });
                tables.compounds.push(CompoundRec { first: 0, len: 2 });
                tables.compound_tys.extend_from_slice(&[Ty::I64.0, Ty::I1.0]);
                let view = tables.view();
                let mut verifier = StreamVerifier::new(Global);
                let entry = verifier.create_block(BlockKind::Normal);
                verifier.begin_block(entry, &view);
                verifier.push_op(Value(0), Op::SlotAddr, Flags::NONE, Ty::PTR, 0, &[], 0, 0, &view);
                verifier.push_op(Value(1), Op::Iconst, Flags::NONE, Ty::I64, 7, &[], 0, 0, &view);
                verifier.push_op(Value(2), op, flags, ty, 0, words, 0, 0, &view);
                verifier.push_op(Value(3), Op::Return, Flags::NONE, Ty::NONE, 0, &[0], 0, 0, &view);
                let result = verifier.finish(&view);
                if valid {
                    result.unwrap();
                } else {
                    assert_eq!(result.unwrap_err().rule, "an atomic access wider than its slot or its alignment");
                }
            }
        }
    }

    #[test]
    fn stream_rejects_reference_changes_during_and_after_calls() {
        for temporary in [true, false] {
            let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
            tables.sigs.push(SigRec { conv: Conv::C as u8, ..SigRec::default() });
            let mut verifier = StreamVerifier::new(Global);
            let entry = verifier.create_block(BlockKind::Normal);
            verifier.begin_block(entry, &tables.view());
            tables.refs.push(RefRec { place: 0, kind: RefKind::Func as u32 });
            verifier.push_op(
                Value(0), Op::Call, Flags::NONE, Ty::NONE, 0, &[0, 0, 0], 0, 0, &tables.view(),
            );
            assert!(verifier.is_valid());
            if temporary {
                tables.refs[0].place = 1;
                verifier.push_op(
                    Value(1), Op::Call, Flags::NONE, Ty::NONE, 0, &[0, 0, 0], 0, 0, &tables.view(),
                );
                tables.refs[0].place = 0;
            }
            let ret = Value(verifier.value_count());
            verifier.push_op(ret, Op::Return, Flags::NONE, Ty::NONE, 0, &[0], 0, 0, &tables.view());
            if !temporary {
                tables.refs[0].kind = RefKind::Static as u32;
            }
            assert_eq!(
                verifier.finish(&tables.view()).unwrap_err().rule,
                "reference table changed after entry",
            );
        }
    }

    #[test]
    fn stream_rejects_signature_changes_after_checking_instructions() {
        for change_conv in [true, false] {
            let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
            tables.sigs.push(SigRec { conv: Conv::C as u8, params: 1, ..SigRec::default() });
            tables.sig_params.push(ParamRec { ty: Ty::I32.0, ..ParamRec::default() });
            let mut verifier = StreamVerifier::new(Global);
            let entry = verifier.create_block(BlockKind::Normal);
            let view = tables.view();
            verifier.begin_block(entry, &view);
            verifier.push_op(Value(0), Op::Param, Flags::NONE, Ty::I32, 0, &[], 0, 0, &view);
            verifier.push_op(Value(1), Op::Return, Flags::NONE, Ty::NONE, 0, &[0], 0, 0, &view);
            assert!(verifier.is_valid());
            if change_conv {
                tables.sigs[0].conv = Conv::GpuKernel as u8;
            } else {
                tables.sig_params[0].ty = Ty::I64.0;
            }
            assert_eq!(
                verifier.finish(&tables.view()).unwrap_err().rule,
                "signature tables changed after entry",
            );
        }
    }

    fn branch(operand: Value, result_ty: Ty, parameter_ty: Ty, parameter_data: u32) -> Result {
        let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
        tables.sigs.push(SigRec { conv: Conv::C as u8, ..SigRec::default() });
        let tables = tables.view();
        let mut verifier = StreamVerifier::new(Global);
        let entry = verifier.create_block(BlockKind::Normal);
        let left = verifier.create_block(BlockKind::Normal);
        let right = verifier.create_block(BlockKind::Normal);
        let emit = |verifier: &mut StreamVerifier<Global>, op, ty, data, words: &[u32]| {
            let val = Value(verifier.value_count());
            verifier.push_op(val, op, Flags::NONE, ty, data, words, 0, 0, &tables);
        };
        verifier.begin_block(entry, &tables);
        emit(&mut verifier, Op::Iconst, Ty::I1, 1, &[]);
        emit(&mut verifier, Op::Iconst, Ty::I32, 2, &[]);
        emit(&mut verifier, Op::Br, Ty::NONE, 0, &[0, left.0, 0, right.0, 1, 1]);
        verifier.begin_block(left, &tables);
        emit(&mut verifier, Op::Iconst, Ty::I32, 3, &[]);
        emit(&mut verifier, Op::Return, Ty::NONE, 0, &[0]);
        verifier.begin_block(right, &tables);
        emit(&mut verifier, Op::Param, parameter_ty, parameter_data, &[]);
        emit(&mut verifier, Op::Not, result_ty, operand.0, &[]);
        emit(&mut verifier, Op::Return, Ty::NONE, 0, &[0]);
        verifier.finish(&tables)
    }

    #[test]
    fn stream_verifies_types_edges_and_cross_block_uses() {
        assert!(branch(Value(1), Ty::I32, Ty::I32, 0).is_ok());
        assert_eq!(
            branch(Value(1), Ty::I16, Ty::I32, 0).unwrap_err().rule,
            "an integer operand not of its result's type",
        );
        assert_eq!(
            branch(Value(1), Ty::I32, Ty::I16, 0).unwrap_err().rule,
            "arguments that are not their block's parameters",
        );
        assert_eq!(
            branch(Value(3), Ty::I32, Ty::I32, 0).unwrap_err().rule,
            "a use its value does not dominate",
        );
        assert_eq!(
            branch(Value(1), Ty::I32, Ty::I32, 1).unwrap_err().rule,
            "a `data` word where its operation has no operand",
        );
    }
}
