//! LIR's text form: what `blaze explain` prints of a function, what tests write LIR in, and
//! what [`crate::parse`] reads back to the same columns, byte for byte.
//!
//! A function is a header line, its tables a row a line, then its blocks:
//!
//! ```text
//! func ptr64 sig s0 attrs [nounwind] features ""
//! type t0 = {i64, i1}
//! sig s0 = c (i64, i64) -> (i64)
//! mem m0 = align 3 src_align 0 pointee_align 0 range none noundef
//! block0 normal:
//!   v0 = param i64
//!   v1 = param i64
//!   v2 = uadd_overflow t0 v0, v1
//!   v3 = project i64 v2, 0
//!   return (v3)
//! ```
//!
//! An instruction is `vN = op.flags type operands !mK @spJ` with its value, flags, memory
//! attributes and location where it has them; `vN` is its index, so the numbering is the
//! encoding's. Its operands are its fields in order, comma-separated: `vN`, `blockN(args)`,
//! `(values)`, `[blocks]` or `[lanes]`, an immediate in decimal, a constant as hex words
//! from the most significant, and rows of the tables as `refN`, `sN`, `ssN`, `iN`, `aN`.

use alloc::string::String;
use core::fmt;

use crate::{
    flags::Shown,
    func::{
        AsmId, AsmOperandKind, AsmPieceRec, Block, Conv, DataId, Ext, FnAttrs, Inline, IntrinsicId,
        MemAttrsRec, NONE, ParamFactsRec, ParamKind, ParamRec, RefKind, SlotKind, View, try_column_slice,
    },
    op::Field,
    ty::Ty,
};

/// The text form of `view`. Use [`write`] to handle malformed columns as an error.
pub fn print(view: View<'_>) -> String {
    // alloc: the text, asked for by name (`blaze explain`, a test's expectation)
    let mut out = String::new();
    if write(view, &mut out).is_err() {
        out.push_str("<malformed LIR>");
    }
    out
}

/// [`print`] into `out`.
pub fn write(view: View<'_>, out: &mut impl fmt::Write) -> fmt::Result {
    header(&view, out)?;
    tables(&view, out)?;
    for b in 0..view.blocks() {
        let block = Block(row(b)?);
        let kind = view.checked_block_kind(block).ok_or(fmt::Error)?;
        let range = view.block(block);
        if range.is_empty() || (b == 0 && range.start != 0) {
            return Err(fmt::Error);
        }
        writeln!(out, "{block} {}:", kind.name())?;
        for at in range {
            out.write_str("  ")?;
            instruction(&view, at, out)?;
            out.write_char('\n')?;
        }
    }
    Ok(())
}

/// `text` as a quoted string: `\\`, `\"` and control characters escaped.
pub(crate) fn quoted(text: &str, out: &mut impl fmt::Write) -> fmt::Result {
    out.write_char('"')?;
    for c in text.chars() {
        match c {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            c if c.is_ascii_control() => write!(out, "\\x{:02x}", u32::from(c))?,
            c => out.write_char(c)?,
        }
    }
    out.write_char('"')
}

fn row(index: usize) -> Result<u32, fmt::Error> {
    let Ok(value) = u32::try_from(index) else { return Err(fmt::Error) };
    Ok(value)
}

fn text(bytes: Option<&[u8]>) -> Result<&str, fmt::Error> {
    let Ok(value) = core::str::from_utf8(bytes.ok_or(fmt::Error)?) else { return Err(fmt::Error) };
    Ok(value)
}

fn none_or(word: u32, out: &mut impl fmt::Write) -> fmt::Result {
    match word {
        NONE => out.write_str("none"),
        word => write!(out, "{word}"),
    }
}

/// A 0-or-1-plus-row field as `none` or `{prefix}{row}`.
fn row_or_none(field: u32, prefix: &str, out: &mut impl fmt::Write) -> fmt::Result {
    match field.checked_sub(1) {
        None => out.write_str("none"),
        Some(row) => write!(out, "{prefix}{row}"),
    }
}

fn header(view: &View<'_>, out: &mut impl fmt::Write) -> fmt::Result {
    write!(out, "func ptr{} sig s{} attrs [", view.head.ptr_bits, view.head.sig)?;
    let attrs = FnAttrs(view.head.attrs);
    let names = FnAttrs::NAMED.iter().filter(|it| attrs.0 & it.0 != 0).map(|it| it.1);
    let inline = attrs.inline();
    let mut first = true;
    for name in names {
        if !first {
            out.write_char(' ')?;
        }
        out.write_str(name)?;
        first = false;
    }
    if inline != Inline::None {
        if !first {
            out.write_char(' ')?;
        }
        out.write_str(inline.name())?;
    }
    out.write_str("] features ")?;
    quoted(text(Some(view.features))?, out)?;
    out.write_char('\n')
}

fn tys(tys: impl Iterator<Item = u16>, out: &mut impl fmt::Write) -> fmt::Result {
    for (i, ty) in tys.enumerate() {
        if i > 0 {
            out.write_str(", ")?;
        }
        write!(out, "{}", Ty(ty))?;
    }
    Ok(())
}

fn param(param: &ParamRec, out: &mut impl fmt::Write) -> fmt::Result {
    write!(out, "{}", Ty(param.ty))?;
    for name in [
        Ext::from_byte(param.ext).map_or("?", Ext::name),
        ParamKind::from_byte(param.kind).map_or("?", ParamKind::name),
    ] {
        if !name.is_empty() {
            write!(out, " {name}")?;
        }
    }
    if let Some(row) = param.facts.checked_sub(1) {
        write!(out, " f{row}")?;
    }
    Ok(())
}

fn bits_named(bits: u8, named: &[(u8, &str)], out: &mut impl fmt::Write) -> fmt::Result {
    for &(bit, name) in named {
        if bits & bit != 0 {
            write!(out, " {name}")?;
        }
    }
    Ok(())
}

fn span_ref(span: &blaze_format::SpanRef, out: &mut impl fmt::Write) -> fmt::Result {
    write!(out, "{:x} {}", span.anchor, span.index)
}

fn tables(view: &View<'_>, out: &mut impl fmt::Write) -> fmt::Result {
    for (r, rec) in view.compounds.iter().enumerate() {
        write!(out, "type t{r} = {{")?;
        let members = try_column_slice(view.compound_tys, rec.first, rec.len).ok_or(fmt::Error)?;
        tys(members.iter().copied(), out)?;
        out.write_str("}\n")?;
    }
    for (r, rec) in view.ranges.iter().enumerate() {
        writeln!(out, "range r{r} = {}, {}", rec.start, rec.end)?;
    }
    for (r, rec) in view.param_facts.iter().enumerate() {
        write!(out, "facts f{r} = deref {} size {} align {} range ", rec.deref, rec.size, rec.align)?;
        row_or_none(rec.range, "r", out)?;
        bits_named(rec.bits, &ParamFactsRec::NAMED, out)?;
        out.write_char('\n')?;
    }
    for (r, rec) in view.sigs.iter().enumerate() {
        let id = crate::func::SigId(row(r)?);
        let sig = view.try_sig(id).ok_or(fmt::Error)?;
        write!(out, "sig s{r} = {} (", Conv::from_byte(rec.conv).map_or("?", Conv::name))?;
        for (i, p) in sig.params.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            param(p, out)?;
        }
        out.write_str(") -> (")?;
        for (i, p) in sig.rets.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            param(p, out)?;
        }
        out.write_char(')')?;
        if rec.bits & crate::func::SigRec::VARIADIC != 0 {
            out.write_str(" variadic")?;
        }
        out.write_char('\n')?;
    }
    for (r, rec) in view.mem_attrs.iter().enumerate() {
        write!(
            out,
            "mem m{r} = align {} src_align {} pointee_align {} range ",
            rec.align, rec.src_align, rec.pointee_align
        )?;
        row_or_none(rec.range, "r", out)?;
        bits_named(rec.bits, &MemAttrsRec::NAMED, out)?;
        out.write_char('\n')?;
    }
    for (r, rec) in view.refs.iter().enumerate() {
        match RefKind::from_word(rec.kind) {
            Some(RefKind::Data) => writeln!(out, "ref ref{r} = data d{}", rec.place)?,
            Some(kind @ (RefKind::Func | RefKind::Static | RefKind::Tls | RefKind::Vtable)) => {
                writeln!(out, "ref ref{r} = {} {}", kind.name(), rec.place)?;
            }
            None => writeln!(out, "ref ref{r} = ? {}", rec.place)?,
        }
    }
    for (r, rec) in view.datas.iter().enumerate() {
        let id = DataId(row(r)?);
        write!(
            out,
            "data d{r} = align {} bytes \"{}\" relocs [",
            rec.align,
            blaze_hex::Hex(view.try_data_bytes_of(id).ok_or(fmt::Error)?)
        )?;
        let relocs = view.try_data_relocs_of(id).ok_or(fmt::Error)?;
        for (i, reloc) in relocs.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            write!(out, "{} ref{} {}", reloc.offset, reloc.target, reloc.addend)?;
        }
        out.write_char(']')?;
        // Written only when there are some, so a row without them prints as before positions
        // existed.
        let positions = view.try_data_positions_of(id).ok_or(fmt::Error)?;
        if !positions.is_empty() {
            out.write_str(" positions [")?;
            for (i, position) in positions.iter().enumerate() {
                if i > 0 {
                    out.write_str(", ")?;
                }
                let field = crate::func::PositionField::from_word(position.field).map_or("?", crate::func::PositionField::name);
                write!(out, "{} {field} 0x{:032x} {}", position.offset, position.item_key(), position.site)?;
            }
            out.write_char(']')?;
        }
        out.write_char('\n')?;
    }
    for (r, rec) in view.intrinsics.iter().enumerate() {
        write!(out, "intrinsic i{r} = ")?;
        let id = IntrinsicId(row(r)?);
        quoted(text(view.try_intrinsic_name(id))?, out)?;
        writeln!(out, " s{}", rec.sig)?;
    }
    for (r, rec) in view.slots.iter().enumerate() {
        let kind = SlotKind::from_byte(rec.kind).map_or("?", SlotKind::name);
        writeln!(out, "slot ss{r} = {} align {} {kind}", rec.size, rec.align)?;
    }
    for (r, rec) in view.asms.iter().enumerate() {
        write!(out, "asm a{r} = options [")?;
        let mut first = true;
        for &(bit, name) in &crate::func::AsmRec::NAMED {
            if rec.options & bit != 0 {
                if !first {
                    out.write_char(' ')?;
                }
                out.write_str(name)?;
                first = false;
            }
        }
        out.write_str("] clobbers ")?;
        quoted(text(view.try_asm_str(rec.clobbers_first, rec.clobbers_len))?, out)?;
        out.write_str(" pieces [")?;
        let id = AsmId(row(r)?);
        let pieces = view.try_asm_pieces_of(id).ok_or(fmt::Error)?;
        for (i, piece) in pieces.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            match piece.kind {
                AsmPieceRec::TEXT => quoted(text(view.try_asm_str(piece.a, piece.b))?, out)?,
                AsmPieceRec::OPERAND => match char::from_u32(piece.b).filter(|_| piece.b != 0) {
                    None => write!(out, "{{{}}}", piece.a)?,
                    Some(modifier) => write!(out, "{{{}:{}}}", piece.a, modifier)?,
                },
                _ => return Err(fmt::Error),
            }
        }
        out.write_str("] operands [")?;
        let operands = view.try_asm_operands_of(id).ok_or(fmt::Error)?;
        for (i, operand) in operands.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            let kind = AsmOperandKind::from_byte(operand.kind).map_or("?", AsmOperandKind::name);
            let class = if operand.class == 0 { "reg" } else { "class" };
            write!(out, "{kind} {class} ")?;
            quoted(text(view.try_asm_str(operand.reg_first, operand.reg_len))?, out)?;
            write!(out, " {}", operand.aux)?;
        }
        out.write_str("]\n")?;
    }
    for (r, span) in view.spans.iter().enumerate() {
        write!(out, "span sp{r} = ")?;
        span_ref(span, out)?;
        if let Some(&scope) = view.span_scopes.get(r) {
            write!(out, " scope {scope}")?;
        }
        if let Some(&inlined) = view.span_inlined.get(r) {
            out.write_str(" inlined ")?;
            none_or(inlined, out)?;
        }
        out.write_char('\n')?;
    }
    for (r, var) in view.variables.iter().enumerate() {
        write!(out, "var x{r} = binding {} slot ss{} pointer ", var.binding, var.slot)?;
        none_or(var.pointer, out)?;
        out.write_str(" scope ")?;
        none_or(var.scope, out)?;
        writeln!(out, " param {} ty {:x}", var.param, var.ty)?;
    }
    for (r, &parent) in view.scope_parents.iter().enumerate() {
        write!(out, "scope sc{r} = parent ")?;
        none_or(parent, out)?;
        out.write_char('\n')?;
    }
    for (r, rec) in view.inlined.iter().enumerate() {
        write!(out, "inline in{r} = parent ")?;
        none_or(rec.parent, out)?;
        out.write_str(" site ")?;
        span_ref(&rec.call_site, out)?;
        out.write_char('\n')?;
    }
    Ok(())
}

/// Words as hex, the most significant first, eight digits each.
fn const_hex(words: &[u32], out: &mut impl fmt::Write) -> fmt::Result {
    out.write_str("0x")?;
    words.iter().rev().try_for_each(|word| write!(out, "{word:08x}"))
}

fn values(values: crate::op::Values<'_>, out: &mut impl fmt::Write) -> fmt::Result {
    out.write_char('(')?;
    for (i, value) in values.iter().enumerate() {
        if i > 0 {
            out.write_str(", ")?;
        }
        write!(out, "{value}")?;
    }
    out.write_char(')')
}

fn target(target: crate::op::Target<'_>, out: &mut impl fmt::Write) -> fmt::Result {
    write!(out, "{}", target.block)?;
    values(target.args, out)
}

/// One instruction's line, without its indent.
pub fn instruction(view: &View<'_>, at: usize, out: &mut impl fmt::Write) -> fmt::Result {
    let op = view.checked_op(at).ok_or(fmt::Error)?;
    let info = op.info();
    let ty = Ty(*view.tys.get(at).ok_or(fmt::Error)?);
    let flags = crate::Flags(*view.flags.get(at).ok_or(fmt::Error)?);
    let attrs = *view.attrs.get(at).ok_or(fmt::Error)?;
    let loc = *view.locs.get(at).ok_or(fmt::Error)?;
    if !ty.is_none() {
        write!(out, "v{at} = ")?;
    }
    write!(out, "{}{}", op.name(), Shown { class: info.flags, flags })?;
    if !ty.is_none() {
        write!(out, " {ty}")?;
    }
    let mut o = view.try_operands(at).ok_or(fmt::Error)?;
    let mut scrutinee = None;
    for (i, &field) in info.layout.fields().iter().enumerate() {
        out.write_str(if i == 0 { " " } else { ", " })?;
        match field {
            Field::Value => {
                let value = o.try_value().ok_or(fmt::Error)?;
                scrutinee = Some(value);
                write!(out, "{value}")?;
            }
            Field::Imm => write!(out, "{}", o.try_imm().ok_or(fmt::Error)?)?,
            Field::Offset => write!(out, "{}", o.try_offset().ok_or(fmt::Error)?)?,
            Field::IntCond => out.write_str(o.try_int_cond().ok_or(fmt::Error)?.name())?,
            Field::FloatCond => out.write_str(o.try_float_cond().ok_or(fmt::Error)?.name())?,
            Field::Rmw => out.write_str(o.try_rmw().ok_or(fmt::Error)?.name())?,
            Field::Ref => write!(out, "{}", o.try_reference().ok_or(fmt::Error)?)?,
            Field::Sig => write!(out, "{}", o.try_sig().ok_or(fmt::Error)?)?,
            Field::Slot => write!(out, "{}", o.try_slot().ok_or(fmt::Error)?)?,
            Field::Intrinsic => write!(out, "{}", o.try_intrinsic().ok_or(fmt::Error)?)?,
            Field::Asm => write!(out, "{}", o.try_asm().ok_or(fmt::Error)?)?,
            Field::Block => write!(out, "{}", o.try_block().ok_or(fmt::Error)?)?,
            Field::Target => target(o.try_target().ok_or(fmt::Error)?, out)?,
            Field::Values => values(o.try_values().ok_or(fmt::Error)?, out)?,
            Field::Blocks => {
                out.write_char('[')?;
                for (i, &block) in o.try_blocks().ok_or(fmt::Error)?.iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    write!(out, "{}", Block(block))?;
                }
                out.write_char(']')?;
            }
            Field::Mask => {
                out.write_char('[')?;
                for (i, lane) in o.try_mask().ok_or(fmt::Error)?.iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    write!(out, "{lane}")?;
                }
                out.write_char(']')?;
            }
            Field::Const => const_hex(o.try_constant().ok_or(fmt::Error)?, out)?,
            Field::Cases => {
                out.write_char('[')?;
                let scrutinee = scrutinee.ok_or(fmt::Error)?;
                for (i, (words, to)) in o.try_cases(scrutinee).ok_or(fmt::Error)?.enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    const_hex(words, out)?;
                    out.write_str(": ")?;
                    target(to, out)?;
                }
                out.write_char(']')?;
            }
        }
    }
    if let Some(row) = attrs.checked_sub(1) {
        write!(out, " !m{row}")?;
    }
    if let Some(row) = loc.checked_sub(1) {
        write!(out, " @sp{row}")?;
    }
    Ok(())
}

/// [`print`] as a value to format.
pub struct Printed<'a>(pub View<'a>);

impl fmt::Display for Printed<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Display may only return errors from the formatter itself. Keep those
        // distinct from decode errors without buffering a second copy of the text.
        struct Output<'a, 'b> {
            formatter: &'a mut fmt::Formatter<'b>,
            failed: bool,
        }
        impl fmt::Write for Output<'_, '_> {
            fn write_str(&mut self, s: &str) -> fmt::Result {
                let result = self.formatter.write_str(s);
                self.failed |= result.is_err();
                result
            }
        }
        let mut out = Output { formatter: f, failed: false };
        match write(self.0, &mut out) {
            Ok(()) => Ok(()),
            Err(error) if out.failed => Err(error),
            Err(fmt::Error) => out.formatter.write_str("<malformed LIR>"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{String, Ty, fmt, instruction, write};
    use crate::func::{CompoundRec, Func, Head};

    #[test]
    fn malformed_columns_are_format_errors() {
        let mut func = Func::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, alloc::alloc::Global);
        func.ops.push(crate::Op::Trap.to_byte());
        func.tys.push(Ty::NONE.0);
        func.flags.push(0);
        func.data.push(0);
        let mut out = String::new();
        assert_eq!(instruction(&func.view(), func.view().len(), &mut out), Err(fmt::Error));
        assert_eq!(instruction(&func.view(), 0, &mut out), Err(fmt::Error));
        func.attrs.push(0);
        assert_eq!(instruction(&func.view(), 0, &mut out), Err(fmt::Error));
        func.locs.push(0);
        assert_eq!(instruction(&func.view(), 0, &mut out), Ok(()));
        func.compounds.push(CompoundRec { first: u32::MAX, len: 1 });
        assert_eq!(write(func.view(), &mut out), Err(fmt::Error));
    }
}
