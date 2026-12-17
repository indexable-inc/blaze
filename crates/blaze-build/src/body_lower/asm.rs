use core::alloc::Allocator;

use blaze_typeck::typed_body::{
    AsmArch, BlockKind, BodyError, Callee, ConstKind, Operand, PlaceId, Proj, Range, StmtKind, Unwind, Value, ref_kind,
};
use blaze_lir::func::{AsmOperandKind, AsmOperandRec, AsmPieceRec, AsmRec, RefKind, RefRec};
use blaze_own::{Alloc, cap::Vec, blaze_int::idx};
use blaze_typeck::{AsmKind, AsmPiece, AsmReg, Def, Expr, ExprId, List, PNode, UnOp};

use super::{BuildError, Instance, Lower, ix, malformed};

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn inline_asm(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        pieces: List,
        operands: List,
        options: u16,
        clobbers: List,
        arch: blaze_typeck::AsmArch,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let arch = match arch {
            blaze_typeck::AsmArch::Aarch64 => AsmArch::Aarch64,
            blaze_typeck::AsmArch::X86_64 => AsmArch::X86_64,
        };
        let pieces = self
            .body
            .asm_pieces
            .get(super::list_range(pieces)?)
            .ok_or(malformed("AIR assembly template pieces"))?;
        let operands = self
            .body
            .asm_operands
            .get(super::list_range(operands)?)
            .ok_or(malformed("AIR assembly operands"))?;
        let clobbers = self
            .body
            .asm_clobbers
            .get(super::list_range(clobbers)?)
            .ok_or(malformed("AIR assembly clobber list"))?;
        let text = self.body.asm_text.as_bytes();
        let text_range = |first: u32, len: u32| {
            let first = idx(first);
            text.get(first..).and_then(|tail| tail.get(..idx(len))).ok_or(malformed("AIR assembly text range"))
        };
        let options = u32::from(options);
        let mark = self.expr_scratch.0.operands.len();
        let mut registers = super::scratch(Vec::new(), alloc);
        let mut outputs = super::scratch(Vec::new(), alloc);
        let mut template_operands = super::scratch(Vec::new(), alloc);
        for operand in operands {
            let index = ix(registers.len())?;
            let kind = match operand.kind {
                AsmKind::In => AsmOperandKind::In,
                AsmKind::Out => AsmOperandKind::Out,
                AsmKind::LateOut => AsmOperandKind::LateOut,
                AsmKind::InOut => AsmOperandKind::InOut,
                AsmKind::InLateOut => AsmOperandKind::InLateOut,
                AsmKind::Sym => AsmOperandKind::Sym,
                AsmKind::Const => {
                    template_operands.push(Err(self.asm_const(operand.expr)?));
                    continue;
                }
                AsmKind::Label => return Err(self.unsupported(expr, "AIR assembly label operands")),
            };
            template_operands.push(Ok(index));
            let input = operand.expr;
            if kind.takes() && (!kind.gives() || operand.out_expr.is_some()) {
                let value = self.operand(input)?;
                let arg = self.freeze(value, input)?;
                self.expr_scratch.0.operands.push(arg);
            }
            if kind.gives() {
                let output = operand.out_expr.unwrap_or(input);
                let place = if matches!(self.expr(output)?, Expr::Underscore) {
                    None
                } else {
                    let place = self.place(output)?;
                    Some(self.asm_output_place(place, output)?)
                };
                if kind.takes() && operand.out_expr.is_none() {
                    let place = place.ok_or(malformed("an AIR inout operand without a place"))?;
                    let arg = self.freeze(Operand::Copy(place), input)?;
                    self.expr_scratch.0.operands.push(arg);
                }
                outputs.push(place);
            }
            let aux = if kind == AsmOperandKind::Sym { self.asm_sym(input)? } else { 0 };
            let (class, first, len) = match operand.reg {
                Some(AsmReg::Class { first, len }) => (1, first, len),
                Some(AsmReg::Explicit { first, len }) => (0, first, len),
                None if kind == AsmOperandKind::Sym => (1, 0, 0),
                None => return Err(malformed("an AIR assembly operand without a register")),
            };
            let reg_first = ix(self.air.0.lir.asm_text.len())?;
            self.air.0.lir.asm_text.extend_from_slice(text_range(first, len)?);
            registers.push(AsmOperandRec {
                reg_first,
                reg_len: len,
                aux,
                kind: u8::try_from(AsmOperandKind::ALL.iter().position(|&row| row == kind)
                    .ok_or(malformed("an AIR assembly operand kind"))?)
                    .map_err(|_| malformed("an AIR assembly operand kind past u8"))?,
                class,
                pad: [0; 2],
            });
        }
        let pieces_first = ix(self.air.0.lir.asm_pieces.len())?;
        for piece in pieces {
            let rec = match *piece {
                AsmPiece::Text { first, len } => {
                    let start = ix(self.air.0.lir.asm_text.len())?;
                    self.air.0.lir.asm_text.extend_from_slice(text_range(first, len)?);
                    AsmPieceRec { kind: AsmPieceRec::TEXT, a: start, b: len }
                }
                AsmPiece::Line => {
                    let start = ix(self.air.0.lir.asm_text.len())?;
                    self.air.0.lir.asm_text.push(b'\n');
                    AsmPieceRec { kind: AsmPieceRec::TEXT, a: start, b: 1 }
                }
                AsmPiece::Operand { index, modifier } => {
                    match *template_operands.get(idx(index))
                        .ok_or(malformed("an AIR assembly template operand index"))?
                    {
                        Ok(index) => AsmPieceRec {
                            kind: AsmPieceRec::OPERAND, a: index, b: modifier.map_or(0, u32::from),
                        },
                        Err((constant, format)) if modifier.is_none() => AsmPieceRec {
                            kind: blaze_typeck::typed_body::ASM_CONST_PIECE, a: constant, b: format,
                        },
                        Err(_) => return Err(self.unsupported(expr, "a modifier on an assembly const operand")),
                    }
                }
            };
            self.air.0.lir.asm_pieces.push(rec);
        }
        let clobbers_first = ix(self.air.0.lir.asm_text.len())?;
        for (i, &(first, len)) in clobbers.iter().enumerate() {
            if i != 0 {
                self.air.0.lir.asm_text.push(b',');
            }
            self.air.0.lir.asm_text.extend_from_slice(text_range(first, len)?);
        }
        let asm = ix(self.air.0.lir.asms.len())?;
        let clobbers_len = ix(self.air.0.lir.asm_text.len())? - clobbers_first;
        let operands_first = ix(self.air.0.lir.asm_operands.len())?;
        self.air.0.lir.asm_operands.extend_from_slice(&registers);
        self.air.0.lir.asms.push(AsmRec {
            pieces_first,
            pieces_len: ix(pieces.len())?,
            operands_first,
            operands_len: ix(registers.len())?,
            options,
            clobbers_first,
            clobbers_len,
        });
        let operands = self.commit_operands(mark)?;
        let next = if options & AsmRec::NORETURN == 0 {
            Some(self.block(BlockKind::Normal)?)
        } else {
            None
        };
        let span = self.span(expr);
        let unwind = if options & AsmRec::MAY_UNWIND != 0 {
            self.unwind(self.work.0.live.len(), span)?
        } else {
            Unwind::Unreachable
        };
        let outputs_first = ix(self.air.0.asm_outputs.len())?;
        self.air.0.asm_outputs.extend_from_slice(&outputs);
        let outputs = Range { start: outputs_first, end: ix(self.air.0.asm_outputs.len())? };
        self.emit(StmtKind::InlineAsm { asm, arch, operands, outputs, next, unwind }, span)?;
        if let Some(next) = next {
            self.begin(next)?;
            self.unit(dest, span)?;
        }
        Ok(())
    }

    /// Keep a projected output's address components at the time its operand is evaluated.
    fn asm_output_place(&mut self, place: PlaceId, expr: ExprId) -> Result<PlaceId, BuildError>
    using alloc: Alloc<'a> {
        let snapshot = |this: &mut Self, source: PlaceId| {
            let ty = this.place_row(source)?.ty;
            let saved = this.temp(ty, expr)?;
            this.assign(saved, Value::Use(Operand::Copy(source)), this.span(expr))?;
            Ok::<_, BuildError>(saved)
        };
        // Walk to the nearest pointer, then replay its projections base first.
        // The AIR parent chain can be deeper than the host call stack.
        let mut pending = super::scratch(Vec::new(), alloc);
        let mut base = place;
        loop {
            let row = self.place_row(base)?;
            let Some(parent) = row.parent else { break };
            let projection = row.projection.ok_or(malformed("an assembly output without a projection"))?;
            match projection {
                Proj::DerefBox => {
                    let pointee = self.ground_row(row.ty)?;
                    let ptr = self.new_type(PNode::Ptr(blaze_typeck::Mutbl::Mut, pointee))?;
                    let saved = self.temp(ptr, expr)?;
                    self.assign(saved, Value::RawAddress { place: base, mutable: true }, self.span(expr))?;
                    base = self.project(saved, Proj::Deref, row.ty)?;
                    break;
                }
                Proj::Deref => {
                    let saved = snapshot(self, parent)?;
                    base = self.project(saved, projection, row.ty)?;
                    break;
                }
                Proj::Field(_) | Proj::Fields(_) | Proj::Index(_) | Proj::ConstIndex { .. }
                | Proj::Subslice { .. } | Proj::Downcast(_) => {
                    pending.try_push((projection, row.ty))
                        .map_err(|refused| BuildError::AirBody(BodyError::Scratch(refused.why)))?;
                    base = parent;
                }
            }
        }
        while let Some((mut projection, ty)) = pending.pop() {
            if let Proj::Index(index) = projection {
                let source = self.root_place(index)?;
                let saved = snapshot(self, source)?;
                projection = Proj::Index(self.place_row(saved)?.local);
            }
            base = self.project(base, projection, ty)?;
        }
        Ok(base)
    }

    fn asm_sym(&mut self, expr: ExprId) -> Result<u32, BuildError> using alloc: Alloc<'a> {
        let ty = self.check_type(self.raw_ty(expr)?)?;
        let (kind, place) = if let PNode::FnDef(item, args) = self.node(ty)? {
            let id = self.item(item, ref_kind::FN)?;
            let row = Callee::FnItem { item: id, args: self.type_list(args, 0)? };
            (RefKind::Func, self.callee(row, super::CalleeTarget::Direct(Instance { item, args }))?.0)
        } else if let Some(Def::Static(key, _)) = self.expr_def(expr) {
            let static_ = self.adts.static_item(key).ok_or(BuildError::NoStatic { expr, item: key })?;
            if static_.thread_local {
                return Err(self.unsupported(expr, "an assembly symbol for a thread-local static"));
            }
            (RefKind::Static, self.item(key, ref_kind::STATIC)?.0)
        } else {
            return Err(malformed("an AIR assembly symbol without a function or static"));
        };
        let reference = ix(self.air.0.lir.refs.len())?;
        let kind = ix(RefKind::ALL.iter().position(|&row| row == kind)
            .ok_or(malformed("an AIR assembly reference kind"))?)?;
        self.air.0.lir.refs.push(RefRec { kind, place });
        Ok(reference)
    }

    fn asm_const(&mut self, mut expr: ExprId) -> Result<(u32, u32), BuildError> using alloc: Alloc<'a> {
        while let Expr::Paren(inner) = self.expr(expr)? {
            expr = inner;
        }
        let ty = self.check_type(self.raw_ty(expr)?)?;
        let (width, signed) = self.int_shape(ty)?
            .ok_or_else(|| self.unsupported(expr, "a non-integer assembly const operand"))?;
        let owner = self.body.owner;
        let literal = |id: ExprId| {
            self.adts.int_lit(owner, self.body.source_expr(id))
                .ok_or(BuildError::NoLiteralValue { expr: id })
        };
        let form = self.expr(expr)?;
        let kind = if matches!(form, Expr::Lit(_)) {
            ConstKind::Scalar { bits: literal(expr)? }
        } else if let Expr::Unary { op: UnOp::Neg, operand } = form {
            if !matches!(self.expr(operand)?, Expr::Lit(_)) {
                return Err(self.unsupported(expr, "an assembly const operand without an evaluated constant"));
            }
            ConstKind::Scalar { bits: literal(operand)?.wrapping_neg() }
        } else if matches!(form, Expr::ConstBlock { .. }) {
            ConstKind::Anon(self.body.source_expr(expr).0)
        } else if matches!(form, Expr::Path(_)) {
            self.const_path_kind(expr)?
        } else {
            return Err(self.unsupported(expr, "an assembly const operand without an evaluated constant"));
        };
        let Operand::Const(id) = self.constant(ty, kind)? else {
            return Err(malformed("an AIR assembly constant"));
        };
        Ok((id.0, width | (u32::from(signed) << 8)))
    }
}
