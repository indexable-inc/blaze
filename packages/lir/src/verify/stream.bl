//! Verify builder-generated LIR while its operations and operand words are borrowed.

use core::alloc::Allocator;
use core::ops::Range;

use blaze_own::{Alloc, Erased, cap::Vec};

use crate::func::{
    AsmOperandKind, AsmOperandRec, AsmPieceRec, AsmRec, CompoundRec, FnAttrs, Head, IntrinsicRec,
    LirTablesView, NONE, ParamRec, RefRec, SigRec, SlotRec,
};

use super::{
    At, Block, BlockKind, CfgAnalysis, Conv, EdgeKind, Field, Flags, Layout, MemoryFact, Op, Operands,
    Result, SigId, Ty, Value, VerifyError, View, WalkError, Word, block, check_memory,
    check_op_result, check_ty, func, index, inline_word, memory_fact, operand_edges, optional,
    structure_debug, structure_tables, types, walk, within,
};

struct BlockFacts {
    // Each edge to a non-landing block supplies a signature, possibly empty.
    // The predecessor count distinguishes an empty signature from no edges.
    first_arguments: Range<usize>,
    successors: Range<u32>,
    first_value: u32,
    parameters: u32,
    predecessor_count: u32,
    kind: BlockKind,
    has_return_edge: bool,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<BlockFacts>() == 40);

const TOO_MANY_EDGES: &str = "more control-flow edges than a u32 counts";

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
    alloc: Erased<A>,
    tys: Vec<u16>,
    // Sparse, sorted by emission order. Keep only facts a later memory operation can use.
    memory_facts: Vec<(Value, MemoryFact)>,
    checked_slots: Vec<SlotRec>,
    checked_refs: Vec<RefRec>,
    blocks: Vec<BlockFacts>,
    layout: Vec<Block>,
    successors: Vec<u32>,
    argument_types: Vec<u16>,
    edge_definitions: Vec<(Value, Block)>,
    cross_block_uses: Vec<CrossBlockUse>,
    checked_sigs: Vec<SigRec>,
    checked_sig_params: Vec<ParamRec>,
    checked_compounds: Vec<CompoundRec>,
    checked_compound_tys: Vec<u16>,
    checked_intrinsics: Vec<IntrinsicRec>,
    checked_names: Vec<u8>,
    checked_asms: Vec<AsmRec>,
    checked_asm_operands: Vec<AsmOperandRec>,
    checked_asm_pieces: Vec<AsmPieceRec>,
    checked_asm_text: Vec<u8>,
    head: Option<Head>,
    params_open: bool,
    ended: bool,
    first_error: Option<VerifyError>,
}

// A single allocator owns every column for the lifetime of the stream, including
// when a refused stream is abandoned before finish.
impl<A: Allocator + Copy> Drop for StreamVerifier<A> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() {
            self.tys.clear_and_free();
            self.memory_facts.clear_and_free();
            self.checked_slots.clear_and_free();
            self.checked_refs.clear_and_free();
            self.blocks.clear_and_free();
            self.layout.clear_and_free();
            self.successors.clear_and_free();
            self.argument_types.clear_and_free();
            self.edge_definitions.clear_and_free();
            self.cross_block_uses.clear_and_free();
            self.checked_sigs.clear_and_free();
            self.checked_sig_params.clear_and_free();
            self.checked_compounds.clear_and_free();
            self.checked_compound_tys.clear_and_free();
            self.checked_intrinsics.clear_and_free();
            self.checked_names.clear_and_free();
            self.checked_asms.clear_and_free();
            self.checked_asm_operands.clear_and_free();
            self.checked_asm_pieces.clear_and_free();
            self.checked_asm_text.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> StreamVerifier<A> {
    pub fn new(alloc: A) -> Self {
        Self {
            alloc: Erased::new(alloc),
            tys: Vec::new(),
            memory_facts: Vec::new(),
            checked_slots: Vec::new(),
            checked_refs: Vec::new(),
            blocks: Vec::new(),
            layout: Vec::new(),
            successors: Vec::new(),
            argument_types: Vec::new(),
            edge_definitions: Vec::new(),
            cross_block_uses: Vec::new(),
            checked_sigs: Vec::new(),
            checked_sig_params: Vec::new(),
            checked_compounds: Vec::new(),
            checked_compound_tys: Vec::new(),
            checked_intrinsics: Vec::new(),
            checked_names: Vec::new(),
            checked_asms: Vec::new(),
            checked_asm_operands: Vec::new(),
            checked_asm_pieces: Vec::new(),
            checked_asm_text: Vec::new(),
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
            with alloc = self.alloc.handle() {
                self.blocks.push(BlockFacts {
                    first_arguments: 0..0,
                    successors: 0..0,
                    first_value: NONE,
                    parameters: 0,
                    predecessor_count: 0,
                    kind,
                    has_return_edge: false,
                });
            }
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
        if !tables.intrinsics.starts_with(self.checked_intrinsics.as_slice())
            || !tables.names.starts_with(self.checked_names.as_slice())
        {
            return Err("intrinsic tables changed after entry");
        }
        if !tables.asms.starts_with(self.checked_asms.as_slice())
            || !tables.asm_operands.starts_with(self.checked_asm_operands.as_slice())
            || !tables.asm_pieces.starts_with(self.checked_asm_pieces.as_slice())
            || !tables.asm_text.starts_with(self.checked_asm_text.as_slice())
        {
            return Err("assembly tables changed after entry");
        }
        if !tables.sigs.starts_with(self.checked_sigs.as_slice())
            || !tables.sig_params.starts_with(self.checked_sig_params.as_slice())
            || !tables.compounds.starts_with(self.checked_compounds.as_slice())
            || !tables.compound_tys.starts_with(self.checked_compound_tys.as_slice())
        {
            return Err(SIG_CHANGED);
        }
        Ok(())
    }

    fn record_tables_fast(
        &mut self,
        tables: &LirTablesView<'_>,
    ) -> core::result::Result<(), &'static str> {
        let sigs = self.checked_sigs.len();
        let compounds = self.checked_compounds.len();
        with alloc = self.alloc.handle() {
            record_suffix(&mut self.checked_slots, tables.slots, "slot table changed after entry")?;
            record_suffix(&mut self.checked_refs, tables.refs, "reference table changed after entry")?;
            record_suffix(&mut self.checked_intrinsics, tables.intrinsics, "intrinsic table shrank")?;
            record_suffix(&mut self.checked_names, tables.names, "intrinsic names shrank")?;
            record_suffix(&mut self.checked_asms, tables.asms, "asm table shrank")?;
            record_suffix(&mut self.checked_asm_operands, tables.asm_operands, "asm operands shrank")?;
            record_suffix(&mut self.checked_asm_pieces, tables.asm_pieces, "asm pieces shrank")?;
            record_suffix(&mut self.checked_asm_text, tables.asm_text, "asm text shrank")?;
            record_suffix(&mut self.checked_sigs, tables.sigs, SIG_CHANGED)?;
            record_suffix(&mut self.checked_sig_params, tables.sig_params, SIG_CHANGED)?;
            record_suffix(&mut self.checked_compounds, tables.compounds, SIG_CHANGED)?;
            record_suffix(&mut self.checked_compound_tys, tables.compound_tys, SIG_CHANGED)?;
        };
        // Unlike whole-function verification, type checking runs before canonical()
        // checks the final tables. Prove each appended range once before borrowing it.
        for (index, sig) in tables.sigs.iter().enumerate().skip(sigs) {
            if !within(sig.first, u32::from(sig.params) + u32::from(sig.rets), tables.sig_params.len()) {
                return Err("a signature's parameters past `sig_params`");
            }
            if Conv::from_byte(sig.conv) == Some(Conv::BlazeResult) {
                let Ok(id) = u32::try_from(index) else { return Err("a signature index beyond u32") };
                if !tables.sig(SigId(id)).is_blaze_result() {
                    return Err("invalid BlazeResult carry signature");
                }
            }
        }
        for rec in tables.compounds.get(compounds..).ok_or(SIG_CHANGED)? {
            if !within(rec.first, rec.len, tables.compound_tys.len()) {
                return Err("a compound's members past `compound_tys`");
            }
        }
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
            check_native_signature(tables)?;
            self.head = Some(tables.head);
        } else if self.head != Some(tables.head) {
            return Err(func("function metadata changed after entry"));
        } else {
            let signature = offset(tables.head.sig).map_err(func)?;
            if tables.sigs.get(signature) != self.checked_sigs.get(signature) {
                return Err(func(SIG_CHANGED));
            }
        }
        facts.first_value = first;
        let edge_start = u32::try_from(self.successors.len()).map_err(|_| func(TOO_MANY_EDGES))?;
        facts.successors = edge_start..edge_start;
        with alloc = self.alloc.handle() { self.layout.push(id) };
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
        with alloc = self.alloc.handle() { self.tys.push(ty.0) };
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
        view.refs = &self.checked_refs;
        view.sigs = &self.checked_sigs;
        view.sig_params = &self.checked_sig_params;
        view.compounds = &self.checked_compounds;
        view.compound_tys = &self.checked_compound_tys;
        view.intrinsics = &self.checked_intrinsics;
        view.names = &self.checked_names;
        view.asms = &self.checked_asms;
        view.asm_operands = &self.checked_asm_operands;
        view.asm_pieces = &self.checked_asm_pieces;
        view.asm_text = &self.checked_asm_text;
        check_signature_use(&view, tables, view.head.sig)?;
        check_ty(&view, ty)?;
        check_compound_use(&view, tables, ty)?;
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

        let first_value = self.blocks.get(current.index()).ok_or("an undeclared current block")?.first_value;
        let cross_uses = &mut self.cross_block_uses;
        let mut visit = |word| {
            index(&view, word, self.tys.len(), self.blocks.len())?;
            if let Word::Of(Field::Sig, row) = word {
                check_signature_use(&view, tables, row)?;
            }
            if let Word::Of(Field::Intrinsic, row) = word {
                let row = offset(row)?;
                let rec = view.intrinsics.get(row).ok_or("an intrinsic past `intrinsics`")?;
                if tables.intrinsics.get(row) != Some(rec) {
                    return Err("intrinsic tables changed after entry");
                }
                check_span(view.names, tables.names, rec.name_first, rec.name_len)
                    .ok_or("intrinsic name changed or past `names`")?;
                if offset(rec.sig)? >= view.sigs.len() {
                    return Err("an intrinsic's signature past `sigs`");
                }
                check_signature_use(&view, tables, rec.sig)?;
            }
            if let Word::Of(Field::Asm, row) = word {
                check_asm_use(&view, tables, row)?;
            }
            if let Word::Of(Field::Slot, row) = word {
                let row = offset(row)?;
                if tables.slots.get(row) != view.slots.get(row) {
                    return Err("slot table changed after entry");
                }
            }
            // Compare each referenced row at use as well as the whole prefix at finish.
            // Otherwise a temporary change restored after a call could evade the check.
            if let Word::Of(Field::Ref, row) = word {
                let row = offset(row)?;
                if tables.refs.get(row) != view.refs.get(row) {
                    return Err("reference table changed after entry");
                }
            }
            if let Word::Value(value) = word {
                let value_ty = Ty(*self.tys.get(offset(value)?).ok_or("a use past the value table")?);
                check_compound_use(&view, tables, value_ty)?;
                if value_ty == Ty::NONE {
                    return Err("a use of an instruction that makes no value");
                }
                let edge_definition = match self
                    .edge_definitions
                    .binary_search_by_key(&value, |(val, _)| val.0)
                {
                    Ok(i) => Some(self.edge_definitions.get(i).ok_or("a missing edge definition")?.1),
                    Err(_) => None,
                };
                let defining = if let Some(target) = edge_definition {
                    target
                } else if value >= first_value {
                    current
                } else {
                    let ordinal = self.layout.partition_point(|id| {
                        self.blocks.get(id.index()).is_some_and(|facts| facts.first_value <= value)
                    });
                    *self.layout.get(..ordinal).and_then(|prefix| prefix.last())
                        .ok_or("a value without a defining block")?
                };
                if defining != current {
                    with alloc = self.alloc.handle() { cross_uses.push(CrossBlockUse { defining, user: current, at }) };
                }
            }
            Ok(())
        };
        match op.info().layout {
            Layout::None => {}
            Layout::Data(field) => visit(inline_word(field, *words.first().ok_or("missing inline operand")?))?,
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
        types(&view, operands, op, flags, ty, &own, self.alloc.inner())?;
        check_memory(&view, operands, op, ty, |value| {
            match self.memory_facts.binary_search_by_key(&value, |(v, _)| *v) {
                Ok(i) => self.memory_facts.get(i).map(|fact| fact.1),
                Err(_) => None,
            }
        })?;
        if op == Op::SlotAddr || Ty::int(view.head.ptr_bits) == Some(ty) {
            if let Some(fact) = memory_fact(op, operands, view.head.ptr_bits) {
                with alloc = self.alloc.handle() { self.memory_facts.push((val, fact)) };
            }
        }
        let current_facts = self.blocks.get_mut(current.index()).ok_or("an undeclared current block")?;
        if self.params_open && Some(&current) == self.layout.first() {
            let count = offset(current_facts.parameters)?;
            if op == Op::Param {
                if own.params.get(count).map_or(true, |param| param.ty != ty.0) {
                    return Err("an entry parameter that does not match the signature");
                }
            } else if count != own.params.len() {
                return Err("entry parameters that are not the signature's");
            }
        }
        if op == Op::Param {
            current_facts.parameters = current_facts.parameters.checked_add(1).ok_or("too many block parameters")?;
        } else {
            self.params_open = false;
        }
        if op.is_terminator() {
            let mut result = Ok(());
            operand_edges(op, operands, |edge| {
                if result.is_err() {
                    return;
                }
                let Some(target) = self.blocks.get_mut(edge.to.index()) else {
                    result = Err("an edge to an undeclared block");
                    return;
                };
                let landing = target.kind.is_landing();
                if Some(&edge.to) == self.layout.first() {
                    result = Err("an edge to the entry block, which has no predecessors");
                    return;
                }
                if u32::try_from(self.successors.len()).map_or(true, |n| n == NONE) {
                    result = Err(TOO_MANY_EDGES);
                    return;
                }
                let Some(count) = target.predecessor_count.checked_add(1) else {
                    result = Err("too many incoming edges");
                    return;
                };
                target.predecessor_count = count;
                with alloc = self.alloc.handle() { self.successors.push(edge.to.0) };
                match edge.kind {
                    EdgeKind::Plain(args) if !landing => {
                        let types = args.iter().map(|arg| self.tys.get(arg.index()).copied());
                        if count > 1 {
                            let Some(expected) = self.argument_types.get(target.first_arguments.clone()) else {
                                result = Err("missing argument types for a block");
                                return;
                            };
                            if !types.eq(expected.iter().copied().map(Some)) {
                                result = Err("edges disagreeing on their block's parameter types");
                            }
                        } else {
                            let start = self.argument_types.len();
                            for argument in types {
                                let Some(ty) = argument else {
                                    result = Err("an argument past the value table");
                                    return;
                                };
                                with alloc = self.alloc.handle() { self.argument_types.push(ty) };
                            }
                            target.first_arguments = start..self.argument_types.len();
                        }
                    }
                    EdgeKind::Plain(_) => {
                        result = Err("a jump to a landing block, which only unwind edges reach");
                    }
                    EdgeKind::Normal if !landing => {
                        target.has_return_edge = true;
                        if !ty.is_none() {
                            with alloc = self.alloc.handle() { self.edge_definitions.push((val, edge.to)) };
                        }
                        result = require_no_arguments(target);
                    }
                    EdgeKind::Label if !landing => {
                        result = require_no_arguments(target);
                    }
                    EdgeKind::Unwind if landing => {}
                    EdgeKind::Normal | EdgeKind::Label | EdgeKind::Unwind | EdgeKind::Suspend => {
                        result = Err("an edge to a block of the wrong kind");
                    }
                }
            });
            result?;
            self.blocks.get_mut(current.index()).ok_or("an undeclared current block")?
                .successors.end = u32::try_from(self.successors.len()).map_err(|_| TOO_MANY_EDGES)?;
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
        check_native_signature(tables)?;
        let view: View<'_> = tables.with_ops(&[], &[], &self.tys, &[], &[], &[], &[], &[], &[]);
        structure_tables(&view)?;
        structure_debug(&view)?;
        for (ordinal, &id) in self.layout.iter().enumerate() {
            let facts = self.blocks.get(id.index()).ok_or_else(|| block(ordinal, "an undeclared block"))?;
            let start = offset(facts.first_value).map_err(func)?;
            let count = offset(facts.parameters).map_err(func)?;
            let params = self.tys.get(start..).and_then(|tys| tys.get(..count))
                .ok_or_else(|| block(ordinal, "parameters past the value table"))?;
            if facts.kind.is_landing() && params != [Ty::PTR.0] {
                return Err(block(
                    ordinal,
                    "a landing block whose parameters are not the one exception pointer",
                ));
            }
            if !facts.kind.is_landing() && facts.predecessor_count != 0
                && self.argument_types.get(facts.first_arguments.clone()) != Some(params)
            {
                return Err(block(ordinal, "arguments that are not their block's parameters"));
            }
            if facts.has_return_edge && facts.predecessor_count != 1 {
                return Err(block(ordinal, "a return edge to a block with another predecessor"));
            }
        }
        for facts in self.blocks.iter() {
            if facts.first_value == NONE && facts.predecessor_count != 0 {
                return Err(func("an edge to a block that was never begun"));
            }
        }
        if !self.cross_block_uses.is_empty() {
            let mut complete = true;
            let cfg = CfgAnalysis::build_from_edges(
                self.blocks.len(),
                entry.0,
                |id, emit| {
                    let Some(edges) = self.blocks.get(Block(id).index()).and_then(|facts| {
                        let range = &facts.successors;
                        let (Ok(start), Ok(end)) = (offset(range.start), offset(range.end)) else {
                            return None;
                        };
                        self.successors.get(start..end)
                    }) else {
                        complete = false;
                        return;
                    };
                    for &target in edges {
                        emit(target);
                    }
                },
                *self.alloc.inner(),
            );
            if !complete || !cfg.dom_settled {
                return Err(func("incomplete control-flow graph for streaming dominance checks"));
            }
            for use_ in self.cross_block_uses.iter() {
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

fn offset(row: u32) -> core::result::Result<usize, &'static str> {
    let Ok(index) = usize::try_from(row) else {
        return Err("a table offset outside the host address range");
    };
    Ok(index)
}

fn record_suffix<T: Copy>(
    saved: &mut Vec<T>,
    live: &[T],
    rule: &'static str,
) -> core::result::Result<(), &'static str> using alloc: Alloc<'_> {
    let suffix = live.get(saved.len()..).ok_or(rule)?;
    saved.extend_from_slice(suffix);
    Ok(())
}

// Use the saved row for the bounds. A temporary edit must never redirect a read.
fn check_span<'a, T: PartialEq>(
    saved: &'a [T],
    live: &[T],
    first: u32,
    len: u32,
) -> Option<&'a [T]> {
    let (Ok(start), Ok(len)) = (offset(first), offset(len)) else { return None };
    let range = start..start.checked_add(len)?;
    let expected = saved.get(range.clone())?;
    (live.get(range)? == expected).then_some(expected)
}

const SIG_CHANGED: &str = "signature tables changed after entry";

fn check_compound_use(
    saved: &View<'_>,
    live: &LirTablesView<'_>,
    ty: Ty,
) -> core::result::Result<(), &'static str> {
    if let Some(row) = ty.compound_row() {
        let row = offset(row)?;
        let rec = saved.compounds.get(row).ok_or("a compound type past `compounds`")?;
        if live.compounds.get(row) != Some(rec) {
            return Err(SIG_CHANGED);
        }
        check_span(saved.compound_tys, live.compound_tys, rec.first, rec.len).ok_or(SIG_CHANGED)?;
    }
    Ok(())
}

fn check_signature_use(
    saved: &View<'_>,
    live: &LirTablesView<'_>,
    row: u32,
) -> core::result::Result<(), &'static str> {
    let row = offset(row)?;
    let rec = saved.sigs.get(row).ok_or("a signature past `sigs`")?;
    if live.sigs.get(row) != Some(rec) {
        return Err(SIG_CHANGED);
    }
    let count = u32::from(rec.params) + u32::from(rec.rets);
    let params = check_span(saved.sig_params, live.sig_params, rec.first, count).ok_or(SIG_CHANGED)?;
    for param in params {
        check_compound_use(saved, live, Ty(param.ty))?;
    }
    Ok(())
}

fn check_asm_use(
    saved: &View<'_>,
    live: &LirTablesView<'_>,
    row: u32,
) -> core::result::Result<(), &'static str> {
    let row = offset(row)?;
    let rec = saved.asms.get(row).ok_or("an asm block past `asms`")?;
    if live.asms.get(row) != Some(rec) {
        return Err("assembly tables changed after entry");
    }
    let text = |first, len| {
        check_span(saved.asm_text, live.asm_text, first, len)
            .ok_or("assembly text changed or past `asm_text`")
    };
    text(rec.clobbers_first, rec.clobbers_len)?;
    let pieces = check_span(saved.asm_pieces, live.asm_pieces, rec.pieces_first, rec.pieces_len)
        .ok_or("assembly pieces changed or past `asm_pieces`")?;
    for piece in pieces {
        if piece.kind == AsmPieceRec::TEXT {
            text(piece.a, piece.b)?;
        }
    }
    let operands = check_span(
        saved.asm_operands, live.asm_operands, rec.operands_first, rec.operands_len,
    ).ok_or("assembly operands changed or past `asm_operands`")?;
    for operand in operands {
        text(operand.reg_first, operand.reg_len)?;
        if AsmOperandKind::from_byte(operand.kind) == Some(AsmOperandKind::Sym) {
            let row = offset(operand.aux)?;
            let sym = saved.refs.get(row).ok_or("a `sym` operand naming no reference")?;
            if live.refs.get(row) != Some(sym) {
                return Err("reference table changed after entry");
            }
        }
    }
    Ok(())
}

fn check_native_signature(tables: &LirTablesView<'_>) -> Result {
    let sig = tables
        .sigs
        .get(offset(tables.head.sig).map_err(func)?)
        .copied()
        .ok_or_else(|| func("its own signature past `sigs`"))?;
    if !within(sig.first, u32::from(sig.params) + u32::from(sig.rets), tables.sig_params.len()) {
        return Err(func("its own signature's parameters past `sig_params`"));
    }
    if Conv::from_byte(sig.conv).map_or(true, Conv::is_gpu) {
        return Err(func("a streaming signature outside native conventions"));
    }
    Ok(())
}

fn require_no_arguments(target: &BlockFacts) -> core::result::Result<(), &'static str> {
    if !target.first_arguments.is_empty() {
        return Err("edges disagreeing on their block's parameter types");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use alloc::alloc::Global;

    use crate::flags::{AtomicRmw, Ordering};
    use crate::func::{LirTables, RefKind};

    use super::{
        AsmOperandKind, AsmOperandRec, AsmRec, BlockKind, CompoundRec, Conv, Flags, Head,
        IntrinsicRec, Op, ParamRec, RefRec, Result, SIG_CHANGED, SigRec, SlotRec, StreamVerifier,
        Ty, Value,
    };
    use crate::tests::{must_err, must_ok, must_some};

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
            tables.sigs.push(SigRec { conv: Conv::C.to_byte(), ..SigRec::default() });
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
                must_ok(result);
            } else {
                assert_eq!(must_err(result).rule, "a constant dyn_alloca alignment that is not a power of two");
            }
        }
    }

    #[test]
    fn stream_checks_direct_atomic_slot_size_and_alignment() {
        let relaxed = Flags::NONE.with_ordering(Ordering::Relaxed);
        let pair = must_some(Ty::compound(0));
        let ops: &[(Op, Ty, Flags, &[u32])] = &[
            (Op::AtomicLoad, Ty::I64, relaxed, &[]),
            (Op::AtomicStore, Ty::NONE, relaxed, &[1, 0]),
            (Op::AtomicRmw, Ty::I64, relaxed, &[AtomicRmw::Add.to_word(), 0, 1]),
            (Op::Cmpxchg, pair, relaxed.with_failure(Ordering::Relaxed), &[0, 1, 1]),
        ];
        for &(op, ty, flags, words) in ops {
            for (size, align, valid) in [(4, 3, false), (8, 2, false), (8, 3, true)] {
                let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
                tables.sigs.push(SigRec { conv: Conv::C.to_byte(), ..SigRec::default() });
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
                    must_ok(result);
                } else {
                    assert_eq!(must_err(result).rule, "an atomic access wider than its slot or its alignment");
                }
            }
        }
    }

    #[test]
    fn stream_rejects_reference_changes_during_and_after_calls() {
        for temporary in [true, false] {
            let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
            tables.sigs.push(SigRec { conv: Conv::C.to_byte(), ..SigRec::default() });
            let mut verifier = StreamVerifier::new(Global);
            let entry = verifier.create_block(BlockKind::Normal);
            verifier.begin_block(entry, &tables.view());
            tables.refs.push(RefRec { place: 0, kind: RefKind::Func.to_word() });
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
                tables.refs[0].kind = RefKind::Static.to_word();
            }
            assert_eq!(
                must_err(verifier.finish(&tables.view())).rule,
                "reference table changed after entry",
            );
        }
    }

    #[test]
    fn stream_rejects_temporary_callee_edits() {
        for edit_row in [false, true] {
            let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
            tables.sigs.push(SigRec { conv: Conv::C.to_byte(), ..SigRec::default() });
            tables.sigs.push(SigRec { conv: Conv::C.to_byte(), params: 1, ..SigRec::default() });
            tables.sig_params.push(ParamRec { ty: Ty::I32.0, ..ParamRec::default() });
            tables.refs.push(RefRec { place: 0, kind: RefKind::Func.to_word() });
            let mut verifier = StreamVerifier::new(Global);
            let entry = verifier.create_block(BlockKind::Normal);
            verifier.begin_block(entry, &tables.view());
            verifier.push_op(Value(0), Op::Iconst, Flags::NONE, Ty::I32, 1, &[], 0, 0, &tables.view());
            if edit_row {
                tables.sigs[1].params = 0;
            } else {
                tables.sig_params[0].ty = Ty::I64.0;
            }
            verifier.push_op(
                Value(1), Op::Call, Flags::NONE, Ty::NONE, 0, &[0, 1, 1, 0], 0, 0, &tables.view(),
            );
            tables.sigs[1].params = 1;
            tables.sig_params[0].ty = Ty::I32.0;
            assert_eq!(must_err(verifier.finish(&tables.view())).rule, SIG_CHANGED);
        }
    }

    #[test]
    fn stream_checks_intrinsics_and_asm_at_use_and_finish() {
        for intrinsic in [false, true] {
            for temporary in [false, true] {
                let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
                tables.sigs.push(SigRec { conv: Conv::C.to_byte(), ..SigRec::default() });
                tables.intrinsics.push(IntrinsicRec { name_len: 1, ..IntrinsicRec::default() });
                tables.names.push(b'x');
                tables.asms.push(AsmRec { operands_len: 1, ..AsmRec::default() });
                tables.asm_operands.push(AsmOperandRec {
                    kind: AsmOperandKind::Out.to_byte(), ..AsmOperandRec::default()
                });
                let mut verifier = StreamVerifier::new(Global);
                let entry = verifier.create_block(BlockKind::Normal);
                verifier.begin_block(entry, &tables.view());
                let (op, ty) = if intrinsic {
                    (Op::TargetIntrinsic, Ty::NONE)
                } else {
                    (Op::Asm, Ty::I32)
                };
                let change = |tables: &mut LirTables<Global>| {
                    if intrinsic {
                        tables.intrinsics[0].name_len = 0;
                    } else {
                        tables.asm_operands[0].kind = AsmOperandKind::LateOut.to_byte();
                    }
                };
                if temporary {
                    change(&mut tables);
                }
                verifier.push_op(Value(0), op, Flags::NONE, ty, 0, &[0, 0], 0, 0, &tables.view());
                assert_eq!(verifier.is_valid(), !temporary);
                tables.intrinsics[0].name_len = 1;
                tables.asm_operands[0].kind = AsmOperandKind::Out.to_byte();
                verifier.push_op(
                    Value(1), Op::Return, Flags::NONE, Ty::NONE, 0, &[0], 0, 0, &tables.view(),
                );
                if !temporary {
                    change(&mut tables);
                }
                let rule = must_err(verifier.finish(&tables.view())).rule;
                assert!(rule.starts_with(if intrinsic { "intrinsic" } else { "assembly" }));
            }
        }
    }

    #[test]
    fn stream_rejects_signature_changes_after_checking_instructions() {
        for change_conv in [true, false] {
            let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
            tables.sigs.push(SigRec { conv: Conv::C.to_byte(), params: 1, ..SigRec::default() });
            tables.sig_params.push(ParamRec { ty: Ty::I32.0, ..ParamRec::default() });
            let mut verifier = StreamVerifier::new(Global);
            let entry = verifier.create_block(BlockKind::Normal);
            let view = tables.view();
            verifier.begin_block(entry, &view);
            verifier.push_op(Value(0), Op::Param, Flags::NONE, Ty::I32, 0, &[], 0, 0, &view);
            verifier.push_op(Value(1), Op::Return, Flags::NONE, Ty::NONE, 0, &[0], 0, 0, &view);
            assert!(verifier.is_valid());
            if change_conv {
                tables.sigs[0].conv = Conv::GpuKernel.to_byte();
            } else {
                tables.sig_params[0].ty = Ty::I64.0;
            }
            assert_eq!(
                must_err(verifier.finish(&tables.view())).rule,
                "signature tables changed after entry",
            );
        }
    }

    fn branch(operand: Value, result_ty: Ty, parameter_ty: Ty, parameter_data: u32) -> Result {
        let mut tables = LirTables::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, Global);
        tables.sigs.push(SigRec { conv: Conv::C.to_byte(), ..SigRec::default() });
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
            must_err(branch(Value(1), Ty::I16, Ty::I32, 0)).rule,
            "an integer operand not of its result's type",
        );
        assert_eq!(
            must_err(branch(Value(1), Ty::I32, Ty::I16, 0)).rule,
            "arguments that are not their block's parameters",
        );
        assert_eq!(
            must_err(branch(Value(3), Ty::I32, Ty::I32, 0)).rule,
            "a use its value does not dominate",
        );
        assert_eq!(
            must_err(branch(Value(1), Ty::I32, Ty::I32, 1)).rule,
            "a `data` word where its operation has no operand",
        );
    }
}
