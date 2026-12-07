use core::alloc::Allocator;

use blaze_air::tys::{BlockKind, PlaceId, StmtKind, Unwind};
use blaze_lir::func::{AsmOperandKind, AsmOperandRec, AsmPieceRec, AsmRec};
use blaze_own::{Alloc, Vec};
use blaze_typeck::{AsmKind, AsmPiece, AsmReg, ExprId, List};

use super::{Lower, ix, malformed};
use crate::BuildError;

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
        let host = match crate::layout::LayoutArch::host() {
            crate::layout::LayoutArch::Aarch64 => blaze_typeck::AsmArch::Aarch64,
            crate::layout::LayoutArch::X86_64 => blaze_typeck::AsmArch::X86_64,
            _ => return Err(self.unsupported(expr, "AIR inline assembly on this architecture")),
        };
        if arch != host {
            return Err(
                self.unsupported(expr, "AIR inline assembly for a different target architecture")
            );
        }
        let pieces = self
            .body
            .asm_pieces
            .get(pieces.range())
            .ok_or(malformed("AIR assembly template pieces"))?;
        let operands = self
            .body
            .asm_operands
            .get(operands.range())
            .ok_or(malformed("AIR assembly operands"))?;
        let clobbers = self
            .body
            .asm_clobbers
            .get(clobbers.range())
            .ok_or(malformed("AIR assembly clobber list"))?;
        let text = self.body.asm_text.as_bytes();
        let text_range = |first: u32, len: u32| {
            let first = first as usize;
            text.get(first..first + len as usize).ok_or(malformed("AIR assembly text range"))
        };
        let options = u32::from(options);
        let operands_first = ix(self.air.0.lir.asm_operands.len())?;
        let mut args = Vec::new_in(self.backing);
        for operand in operands {
            if operand.kind != AsmKind::In {
                return Err(
                    self.unsupported(expr, "an AIR assembly operand other than a register input")
                );
            }
            let (class, first, len) = match operand.reg {
                Some(AsmReg::Class { first, len }) => (1, first, len),
                Some(AsmReg::Explicit { first, len }) => (0, first, len),
                None => return Err(malformed("an AIR assembly input without a register")),
            };
            let reg_first = ix(self.air.0.lir.asm_text.len())?;
            self.air.0.lir.asm_text.extend_from_slice(text_range(first, len)?);
            self.air.0.lir.asm_operands.push(AsmOperandRec {
                reg_first,
                reg_len: len,
                aux: 0,
                kind: AsmOperandKind::In as u8,
                class,
                pad: [0; 2],
            });
            let value = self.operand(operand.expr)?;
            args.push(self.freeze(value, operand.expr)?);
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
                AsmPiece::Operand { index, modifier } => AsmPieceRec {
                    kind: AsmPieceRec::OPERAND,
                    a: index,
                    b: modifier.map_or(0, u32::from),
                },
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
        self.air.0.lir.asms.push(AsmRec {
            pieces_first,
            pieces_len: ix(pieces.len())?,
            operands_first,
            operands_len: ix(operands.len())?,
            options,
            clobbers_first,
            clobbers_len,
        });
        let operands = self.ops(&args)?;
        let next = if options & AsmRec::NORETURN == 0 {
            Some(self.block(BlockKind::Normal)?)
        } else {
            None
        };
        let span = self.span(expr);
        let unwind = if options & AsmRec::MAY_UNWIND != 0 {
            self.unwind(self.live.len(), span)?
        } else {
            Unwind::Unreachable
        };
        self.emit(StmtKind::InlineAsm { asm, operands, next, unwind }, span)?;
        if let Some(next) = next {
            self.begin(next)?;
            self.unit(dest, span)?;
        }
        Ok(())
    }
}
