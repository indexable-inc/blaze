//! Encode the pinned core::fmt template and construct its borrowed argument array in AIR.
//! Plain text uses the static string representation. Templates with placeholders use the
//! bytecode read by `fmt::write` and place count arguments after the value arguments.

use core::alloc::Allocator;

use blaze_typeck::typed_body::{
    AggregateKind, AirTy, AssertKind, BinOp, CastKind, ConstKind, Operand, PlaceId, Proj, Range,
    Value,
};
use blaze_own::{Alloc, blaze_int::{Cast, idx}, cap::Vec as CapVec};
use blaze_typeck::{
    AdjustKind, AdtKind, ExprId, FmtTrait, FmtUse, List, Mutbl, Name, PNode, PTy, UintTy,
};

use super::{Adjustments, Lower, ix, malformed};
use super::super::{Abi, BuildError, FmtPiece, list_range};

/// A literal piece's longest length in the one-byte form.
const SHORT_MAX: usize = 0x7F;
/// The longest literal piece; a longer one is split at char boundaries.
const PIECE_MAX: usize = Cast::<u16, usize>::widen(u16::MAX);
/// The byte of a placeholder with default options formatting the next argument.
const PLAIN_PLACEHOLDER: u8 = 0xC0;

/// The pinned `rt::Argument` constructor for `t`, by name (the refusal names it).
const fn argument_new_name(t: FmtTrait) -> &'static str {
    match t {
        FmtTrait::Display => "new_display",
        FmtTrait::Debug => "new_debug",
        FmtTrait::LowerHex => "new_lower_hex",
        FmtTrait::UpperHex => "new_upper_hex",
        FmtTrait::Octal => "new_octal",
        FmtTrait::Binary => "new_binary",
        FmtTrait::LowerExp => "new_lower_exp",
        FmtTrait::UpperExp => "new_upper_exp",
        FmtTrait::Pointer => "new_pointer",
        FmtTrait::Count => "from_usize",
    }
}

/// Appends literal `text` to template `out` in the pinned encoding (module doc), split into
/// pieces of at most `u16::MAX` bytes at char boundaries. An empty text adds nothing (a zero
/// length byte would end the template).
fn encode_text(text: &str, out: &mut CapVec<u8>) -> Result<(), BuildError> using alloc: Alloc<'_> {
    let mut rest = text;
    while !rest.is_empty() {
        let mut cut = rest.len().min(PIECE_MAX);
        while !rest.is_char_boundary(cut) {
            cut -= 1;
        }
        let (piece, tail) = rest.split_at(cut);
        if piece.len() <= SHORT_MAX {
            out.push(u8::try_from(piece.len()).map_err(|_| malformed("a short format piece length"))?);
        } else {
            out.push(0x80);
            let len = u16::try_from(piece.len()).map_err(|_| malformed("a long format piece length"))?;
            out.extend_from_slice(&len.to_le_bytes());
        }
        out.extend_from_slice(piece.as_bytes());
        rest = tail;
    }
    Ok(())
}

/// `FormattingOptions::flags`' bits (library/core/src/fmt/mod.rs `mod flags`; module doc).
const FILL_BITS: u32 = (1 << 21) - 1;
const SIGN_PLUS: u32 = 1 << 21;
const SIGN_MINUS: u32 = 1 << 22;
const ALTERNATE: u32 = 1 << 23;
const ZERO_PAD: u32 = 1 << 24;
const DEBUG_LOWER_HEX: u32 = 1 << 25;
const DEBUG_UPPER_HEX: u32 = 1 << 26;
const WIDTH_SET: u32 = 1 << 27;
const PRECISION_SET: u32 = 1 << 28;
const ALIGN_BITS: u32 = 0b11 << 29;
const ALIGN_LEFT: u32 = 0;
const ALIGN_RIGHT: u32 = 1 << 29;
const ALIGN_CENTER: u32 = 2 << 29;
const ALIGN_UNKNOWN: u32 = 3 << 29;
/// `FormattingOptions::new()`'s flags: fill `' '`, alignment not set.
const DEFAULT_FLAGS: u32 = Cast::<u8, u32>::widen(b' ') | ALIGN_UNKNOWN;

/// A placeholder's options as `fmt::write` reads them: the flags word (with its width-set and
/// precision-set bits), the width and the precision.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Options {
    flags: u32,
    width: Option<Count>,
    precision: Option<Count>,
}

/// A width or precision (std::fmt, "Syntax": `count := parameter | integer`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Count {
    /// Written in the spec (`{:5}`, `{:.3}`).
    Is(u16),
    /// Read from an argument (`{:w$}`, `{:1$}`, `{:.*}`): a `usize` the front end lists as a
    /// `FmtTrait::Count` use, passed as an `rt::Argument::from_usize`; the template holds its
    /// index in the `args` array with the "indirect" bit set (module doc).
    Arg,
}

/// Why a format spec has no placeholder encoding here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SpecError {
    /// A width past `u16::MAX`.
    Width,
    /// A `.` without digits after it, or a precision past `u16::MAX`.
    Precision,
    /// A type other than `?`, `x?`, `X?`, `x`, `X`, `o`, `b`, `e`, `E`, `p` or none.
    Type,
}

impl SpecError {
    const fn what(self) -> &'static str {
        match self {
            SpecError::Width => "a format width past `u16::MAX` (a spec rustc refuses)",
            SpecError::Precision => "a format precision without digits or past `u16::MAX` (a spec rustc refuses)",
            SpecError::Type => "a format spec whose type is not `?`, `x?`, `X?`, `x`, `X`, `o`, `b`, `e`, `E`, `p` or none (a spec rustc refuses)",
        }
    }
}

/// The options of format spec `spec` (the text after a placeholder's `:`), by the grammar of
/// core::fmt's doc ("Syntax"): `[[fill]align][sign]['#']['0'][width]['.' precision]type`.
fn parse_spec(spec: &str) -> Result<Options, SpecError> {
    let align_of = |c: char| match c {
        '<' => Some(ALIGN_LEFT),
        '>' => Some(ALIGN_RIGHT),
        '^' => Some(ALIGN_CENTER),
        _ => None,
    };
    let mut flags = DEFAULT_FLAGS;
    let mut rest = spec;
    let mut chars = rest.chars();
    let (first, second) = (chars.next(), chars.next());
    if let (Some(fill), Some(align)) = (first, second.and_then(align_of)) {
        flags = (flags & !(FILL_BITS | ALIGN_BITS)) | u32::from(fill) | align;
        rest = chars.as_str();
    } else if let Some(align) = first.and_then(align_of) {
        flags = (flags & !ALIGN_BITS) | align;
        rest = rest.get(1..).ok_or(SpecError::Type)?;
    }
    if let Some(r) = rest.strip_prefix('+') {
        flags |= SIGN_PLUS;
        rest = r;
    } else if let Some(r) = rest.strip_prefix('-') {
        flags |= SIGN_MINUS;
        rest = r;
    }
    if let Some(r) = rest.strip_prefix('#') {
        flags |= ALTERNATE;
        rest = r;
    }
    // A `0` is the zero flag, unless it is the count `0$` (the width read from argument 0).
    if let Some(r) = rest.strip_prefix('0').filter(|r| !r.starts_with('$')) {
        flags |= ZERO_PAD;
        rest = r;
    }
    let (width, r) = count(rest, SpecError::Width)?;
    rest = r;
    if width.is_some() {
        flags |= WIDTH_SET;
    }
    let precision = match rest.strip_prefix('.') {
        Some(r) => {
            // `precision := count | '*'`: `.*` takes the count from the argument before the
            // value's (which the front end resolved into its uses).
            let (precision, r) = match r.strip_prefix('*') {
                Some(r) => (Some(Count::Arg), r),
                None => count(r, SpecError::Precision)?,
            };
            rest = r;
            if precision.is_none() {
                return Err(SpecError::Precision);
            }
            flags |= PRECISION_SET;
            precision
        }
        None => None,
    };
    match rest {
        "" | "?" | "x" | "X" | "o" | "b" | "e" | "E" | "p" => {}
        "x?" => flags |= DEBUG_LOWER_HEX,
        "X?" => flags |= DEBUG_UPPER_HEX,
        _ => return Err(SpecError::Type),
    }
    Ok(Options { flags, width, precision })
}

/// The leading ASCII digits of `s`, and the rest.
fn split_digits(s: &str) -> (&str, &str) {
    let n = s.bytes().take_while(u8::is_ascii_digit).count();
    s.split_at(n)
}

/// A count at the start of `s`, if one is there, and the rest (std::fmt, "Syntax":
/// `count := parameter | integer`, `parameter := argument '$'`, `argument := integer |
/// identifier`). An identifier not followed by `$` is no count: it is the type (`{:x}`).
/// `too_big` is the error of an integer past `u16::MAX`.
fn count(s: &str, too_big: SpecError) -> Result<(Option<Count>, &str), SpecError> {
    let (digits, r) = split_digits(s);
    if !digits.is_empty() {
        if let Some(r) = r.strip_prefix('$') {
            return Ok((Some(Count::Arg), r));
        }
        return Ok((Some(Count::Is(digits.parse::<u16>().map_err(|_| too_big)?)), r));
    }
    let starts = s.chars().next().map_or(false, |c| c == '_' || c.is_alphabetic());
    let n = s.char_indices().find(|&(_, c)| !(c == '_' || c.is_alphanumeric())).map_or(s.len(), |(i, _)| i);
    if starts {
        if let Some(r) = s.get(n..).and_then(|suffix| suffix.strip_prefix('$')) {
            return Ok((Some(Count::Arg), r));
        }
    }
    Ok((None, s))
}

/// Appends placeholder `o` (formatting the next argument) to template `out` in the pinned
/// encoding (module doc): `0xC0` with default options, else the head byte naming the fields
/// present, then the flags, width and precision, each little-endian. A count read from an
/// argument writes the index of that argument's `rt::Argument` in the `args` array, the next
/// of `next_count` (one per count, in template order), with its "indirect" bit (4 for the
/// width, 5 for the precision).
fn encode_placeholder(o: Options, next_count: &mut u16, out: &mut CapVec<u8>) -> Result<(), BuildError>
using alloc: Alloc<'_> {
    let has_flags = o.flags != DEFAULT_FLAGS;
    let indirect = |c: Option<Count>| u8::from(c == Some(Count::Arg));
    let head = PLAIN_PLACEHOLDER
        | u8::from(has_flags)
        | u8::from(o.width.is_some()) << 1
        | u8::from(o.precision.is_some()) << 2
        | indirect(o.width) << 4
        | indirect(o.precision) << 5;
    out.push(head);
    if has_flags {
        out.extend_from_slice(&o.flags.to_le_bytes());
    }
    for c in [o.width, o.precision].into_iter().flatten() {
        let field = match c {
            Count::Is(n) => n,
            Count::Arg => {
                let at = *next_count;
                *next_count = at.checked_add(1).ok_or(malformed("a format count index past u16"))?;
                at
            }
        };
        out.extend_from_slice(&field.to_le_bytes());
    }
    Ok(())
}

/// How many of `o`'s width and precision are read from an argument.
fn counts_of(o: Options) -> usize {
    usize::from(matches!(o.width, Some(Count::Arg))) + usize::from(matches!(o.precision, Some(Count::Arg)))
}

struct ArgumentRef<'a> {
    value: Operand,
    count: CountRef<'a>,
}

/// A dual-use argument can call an overloaded Deref to obtain its count.
/// Reuse that borrow across all widths and precisions naming the argument.
#[derive(Clone, Copy)]
enum CountRef<'a> {
    Pending(ExprId, Adjustments<'a>),
    Ready(Operand),
}

#[derive(Clone, Copy)]
struct PointerField {
    ty: AirTy,
    pointer: AirTy,
    pointee: PTy,
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn format_args(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        args: List,
        uses: List,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let uses = self.body.fmt_uses.get(list_range(uses)?).ok_or(malformed("format argument uses"))?;
        let args = self.body.expr_lists.get(list_range(args)?).ok_or(malformed("format arguments"))?;
        let symbolic = self.adts.symbolic_air();
        let template = if symbolic {
            None
        } else {
            Some(self.encode_format_template(expr, uses)?)
        };

        // Argument expressions are evaluated once, left to right, before any constructor.
        let mut refs = super::super::scratch(CapVec::new(), alloc);
        for &arg in args {
            let adjusts = self.adjustments(arg);
            let dual = matches!(
                adjusts.kinds(),
                [AdjustKind::Borrow { mutbl: Mutbl::Not, raw: false, .. },
                 AdjustKind::Deref { overloaded: None }, chain @ ..,
                 AdjustKind::Borrow { mutbl: Mutbl::Not, raw: false, .. }]
                if !chain.is_empty() && chain.iter().all(|kind| matches!(kind, AdjustKind::Deref { .. }))
            );
            let value = self.adjusted_operand(arg, if dual { adjusts.prefix(1) } else { adjusts })?;
            let value = self.freeze(value, arg)?;
            let count = if dual {
                CountRef::Pending(arg, adjusts.suffix(1))
            } else {
                CountRef::Ready(value)
            };
            refs.push(ArgumentRef { value, count });
        }

        let Some(template) = template else {
            // The effect world has checked uses and adjustments. Keep the template's
            // expression identity and argument provenance until native lowering has its bytes.
            let mark = self.expr_scratch.0.operands.len();
            for &use_ in uses {
                let (reference, pointee) = self.format_argument_ref(&mut refs, use_)?;
                if use_.trait_ == FmtTrait::Count {
                    let ty = self.air_type(pointee)?;
                    let reference = self.to_place(reference, expr)?;
                    let count = self.project(reference, Proj::Deref, ty)?;
                    let max = self.constant(ty, ConstKind::Scalar { bits: u128::from(u16::MAX) })?;
                    let fits = self.test_value(expr, BinOp::Le, Operand::Copy(count), max)?;
                    self.assert(expr, fits, true, AssertKind::User, &[])?;
                }
                self.expr_scratch.0.operands.push(reference);
            }
            let args = self.commit_operands(mark)?;
            return self.assign(dest, Value::FormatArgs { template: expr.0, args }, self.span(expr));
        };

        let ty = self.place_row(dest)?.ty;
        let (template_index, args_index) = self.format_field_indices(ty)?;
        let template_field = self.format_pointer_field(ty, template_index)?;
        let args_field = self.format_pointer_field(ty, args_index)?;
        let template_ptr = self.constant(template_field.pointer, ConstKind::Bytes(template))?;
        let args_ptr = if uses.is_empty() {
            // `Arguments::from_str` tags the byte length with a set low bit.
            let word = self.new_type(PNode::Uint(UintTy::Usize))?;
            let len = u128::from(template.end - template.start);
            let tagged = self.constant(word, ConstKind::Scalar { bits: (len << 1) | 1 })?;
            self.cast_value(expr, tagged, args_field.pointer, CastKind::FromExposedAddr)?
        } else {
            self.format_argument_array(expr, uses, &mut refs, args_field)?
        };

        let template = self.format_pointer_value(expr, template_field, template_ptr)?;
        let args = self.format_pointer_value(expr, args_field, args_ptr)?;
        let operands = if template_index < args_index { [template, args] } else { [args, template] };
        let operands = self.ops(&operands)?;
        self.assign(dest, Value::Aggregate { kind: AggregateKind::Adt(0), ty, operands }, self.span(expr))
    }

    fn encode_format_template(&mut self, expr: ExprId, uses: &[FmtUse]) -> Result<Range, BuildError>
    using alloc: Alloc<'a> {
        let adts = self.adts;
        let pieces = adts.format_template(self.body.owner, self.body.source_expr(expr))
            .ok_or(self.unsupported(expr, "a `format_args!` without a template from its world"))?;
        if uses.len() > usize::from(u16::MAX) {
            return Err(self.unsupported(expr, "a `format_args!` with more than u16::MAX uses"));
        }
        let mismatch = || malformed("a format template whose placeholders and counts differ from its uses");
        let start = ix(self.air.0.data.len())?;
        let mut remaining = uses;
        let values = uses.iter().filter(|use_| use_.trait_ != FmtTrait::Count).count();
        let mut next_count = u16::try_from(values).map_err(|_| mismatch())?;
        for piece in pieces {
            match *piece {
                FmtPiece::Text(text) if uses.is_empty() => self.air.0.data.extend_from_slice(text.as_bytes()),
                FmtPiece::Text(text) => encode_text(text, &mut self.air.0.data)?,
                FmtPiece::Arg { spec } => {
                    let options = parse_spec(spec).map_err(|why| self.unsupported(expr, why.what()))?;
                    let count = counts_of(options);
                    if count > remaining.len() {
                        return Err(mismatch());
                    }
                    let (counts, rest) = remaining.split_at(count);
                    let (value, rest) = rest.split_first().ok_or_else(mismatch)?;
                    if value.trait_ == FmtTrait::Count || counts.iter().any(|u| u.trait_ != FmtTrait::Count) {
                        return Err(mismatch());
                    }
                    remaining = rest;
                    encode_placeholder(options, &mut next_count, &mut self.air.0.data)?;
                }
            }
        }
        if !remaining.is_empty() {
            return Err(mismatch());
        }
        if !uses.is_empty() {
            self.air.0.data.push(0);
        }
        Ok(Range { start, end: ix(self.air.0.data.len())? })
    }

    fn format_argument_ref(
        &mut self,
        refs: &mut [ArgumentRef<'_>],
        use_: FmtUse,
    ) -> Result<(Operand, PTy), BuildError> using alloc: Alloc<'a> {
        let arg = refs.get_mut(idx(use_.arg)).ok_or(malformed("a format use past its arguments"))?;
        let value = if use_.trait_ == FmtTrait::Count {
            match arg.count {
                CountRef::Ready(value) => value,
                CountRef::Pending(expr, adjusts) => {
                    let value = self.apply_adjustments(expr, arg.value, adjusts)?;
                    arg.count = CountRef::Ready(value);
                    value
                }
            }
        } else {
            arg.value
        };
        let PNode::Ref(Mutbl::Not, pointee) = self.node(self.operand_type(value)?)? else {
            return Err(malformed("a format argument without its shared borrow"));
        };
        Ok((value, pointee))
    }

    fn format_argument_array(
        &mut self,
        expr: ExprId,
        uses: &[FmtUse],
        refs: &mut [ArgumentRef<'_>],
        args_field: PointerField,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let adt = self.adts.fmt_argument_adt()
            .ok_or(BuildError::NoLangFn { expr: Some(expr), name: "format_argument" })?;
        let argument_ty = self.air_type(args_field.pointee)?;
        let PNode::Adt(item, _) = self.node(argument_ty)? else {
            return Err(malformed("a format argument array without its ADT element type"));
        };
        if item != adt {
            return Err(malformed("a format argument array with a different element type"));
        }
        let row = self.adts.adt(adt).ok_or(BuildError::NoAdt { adt })?;
        let [variant] = row.variants else {
            return Err(malformed("a format argument ADT without its struct layout"));
        };
        for field in 0..variant.fields.len {
            self.field_type(argument_ty, 0, field)?;
        }

        let len = ix(uses.len())?;
        let word = self.new_type(PNode::Uint(UintTy::Usize))?;
        let len_ty = self.new_type(PNode::ConstValue {
            ty: self.ground_row(word)?,
            bits: u128::from(len),
        })?;
        let array_ty = self.new_type(PNode::Array(args_field.pointee, self.ground_row(len_ty)?))?;
        let array = self.temp(array_ty, expr)?;
        let in_order = uses.iter().filter(|u| u.trait_ != FmtTrait::Count)
            .chain(uses.iter().filter(|u| u.trait_ == FmtTrait::Count));
        let element = |offset| Proj::ConstIndex { offset, min_length: len, from_end: false };
        for (index, &use_) in in_order.enumerate() {
            let (reference, pointee) = self.format_argument_ref(refs, use_)?;
            let name = argument_new_name(use_.trait_);
            let item = self.adts.fmt_argument_new(use_.trait_)
                .ok_or(BuildError::NoLangFn { expr: Some(expr), name })?;
            if self.adts.abi(item).ok_or(BuildError::NoAbi { item })? != Abi::Rust {
                return Err(self.unsupported(expr, "a format argument constructor outside the Rust ABI"));
            }
            let args = if use_.trait_ == FmtTrait::Count {
                List::EMPTY
            } else {
                self.subst.ground.intern_list(&[pointee])
                    .map_err(BuildError::Erasure)?
            };
            let constructor = self.direct_callee(item, args, true)?;
            let result = self.project(array, element(ix(index)?), argument_ty)?;
            self.emit_call(constructor, &[reference], &[], Some(result), expr)?;
        }
        let first = self.project(array, element(0), argument_ty)?;
        let pointer = self.temp(args_field.pointer, expr)?;
        self.assign(pointer, Value::RawAddress { place: first, mutable: false }, self.span(expr))?;
        self.consume(pointer)
    }

    fn format_field_indices(&self, ty: AirTy) -> Result<(u32, u32), BuildError> {
        let invalid = || malformed("a format arguments type without its template and args fields");
        let PNode::Adt(item, _) = self.node(ty)? else {
            return Err(invalid());
        };
        let row = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
        let [variant] = row.variants else {
            return Err(invalid());
        };
        let fields = row.fields.get(list_range(variant.fields)?).ok_or_else(invalid)?;
        let [a, b] = fields else {
            return Err(invalid());
        };
        let template = Name::of("template");
        let args = Name::of("args");
        match (a.name, b.name) {
            (first, second) if (first, second) == (template, args) => Ok((0, 1)),
            (first, second) if (first, second) == (args, template) => Ok((1, 0)),
            _ => Err(invalid()),
        }
    }

    fn format_pointer_field(&mut self, owner: AirTy, field: u32) -> Result<PointerField, BuildError>
    using alloc: Alloc<'a> {
        let ty = self.field_type(owner, 0, field)?;
        let pointer = if let PNode::Adt(item, _) = self.node(ty)? {
            // The pinned library wraps each pointer in `NonNull`.
            let row = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
            if row.kind != AdtKind::Struct || !matches!(row.variants, [variant] if variant.fields.len == 1) {
                return Err(malformed("a format field without its single pointer"));
            }
            self.field_type(ty, 0, 0)?
        } else {
            ty
        };
        let mut node = self.node(pointer)?;
        if let PNode::Pat(base, _) = node {
            node = self.subst.ground.view().node(base)
                .map_err(BuildError::Erasure)?;
        }
        let PNode::Ptr(_, pointee) = node else {
            return Err(malformed("a format field without its raw pointer type"));
        };
        Ok(PointerField { ty, pointer, pointee })
    }

    fn format_pointer_value(
        &mut self,
        expr: ExprId,
        field: PointerField,
        pointer: Operand,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        if field.ty == field.pointer {
            return Ok(pointer);
        }
        let dest = self.temp(field.ty, expr)?;
        let operands = self.ops(&[pointer])?;
        self.assign(
            dest,
            Value::Aggregate { kind: AggregateKind::Adt(0), ty: field.ty, operands },
            self.span(expr),
        )?;
        self.consume(dest)
    }
}
