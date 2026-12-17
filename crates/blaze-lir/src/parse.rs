//! Reads LIR's text form ([`crate::print`]) back to its columns. A function printed and
//! parsed is the same bytes; text written by hand is any function the grammar spells, which
//! the verifier then judges (`parse` checks the text, not what it means).

use alloc::{borrow::ToOwned, string::String, string::ToString};
use core::{alloc::Allocator, fmt};
use alloc::alloc::Global;

use blaze_format::SpanRef;
use blaze_ids::ContentId;
use blaze_own::{Alloc, Erased, cap::Vec};

use crate::{
    GuardedVec, guard_vec,
    flags::{self, AtomicRmw, FloatCond, IntCond},
    func::{
        AsmOperandKind, AsmOperandRec, AsmPieceRec, AsmRec, BlockKind, CompoundRec, Conv, DataPositionRec,
        DataRec, DataRelocRec, Ext, FnAttrs, Func, Head, Inline, InlinedRec, IntrinsicRec, MemAttrsRec, NONE,
        ParamFactsRec, ParamKind, ParamRec, PositionField, RangeRec, RefKind, RefRec, SigRec, SlotKind, SlotRec,
        VarRec,
    },
    op::{Field, Layout, Op},
    ty::{Scalar, Ty},
};

/// The underlying decoder or allocation failure for an otherwise recognized token.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ParseCause {
    Integer(core::num::ParseIntError),
    Hex(blaze_hex::DecodeError),
    Allocation(blaze_own::AllocFailure),
    Flag(String),
}

/// Why text is not LIR's text form.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ParseError {
    /// The line, from 1.
    pub line: usize,
    /// What was wanted there.
    pub what: &'static str,
    /// What was found instead.
    pub found: String,
    /// Grammar mismatches have no underlying decoder failure.
    pub cause: Option<ParseCause>,
}

impl ParseError {
    fn because(mut self, cause: ParseCause) -> Self {
        self.cause = Some(cause);
        self
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {} wanted, `{}` found", self.line, self.what, self.found)?;
        match &self.cause {
            Some(ParseCause::Flag(name)) if name.is_empty() => f.write_str(" (missing ordering)"),
            Some(ParseCause::Flag(name)) => write!(f, " (invalid flag `{name}`)"),
            Some(ParseCause::Integer(error)) => write!(f, " ({error})"),
            Some(ParseCause::Hex(error)) => write!(f, " ({error})"),
            Some(ParseCause::Allocation(error)) => write!(f, " ({error})"),
            None => Ok(()),
        }
    }
}

impl core::error::Error for ParseError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match &self.cause {
            Some(ParseCause::Integer(error)) => Some(error),
            Some(ParseCause::Hex(error)) => Some(error),
            Some(ParseCause::Allocation(error)) => Some(error),
            Some(ParseCause::Flag(_)) | None => None,
        }
    }
}

type Result<T> = core::result::Result<T, ParseError>;

#[cfg(test)]
#[test]
fn decoder_errors_retain_the_token_and_cause() {
    let overflow = parse("func ptr4294967296");
    assert!(matches!(
        overflow,
        Err(ParseError { line: 1, found, cause: Some(ParseCause::Integer(error)), .. })
            if found == "ptr4294967296" && *error.kind() == core::num::IntErrorKind::PosOverflow
    ));
    let malformed = parse("func ptr64 sig s0 attrs [] features \"\"\nspan sp0 = ab");
    assert!(matches!(
        malformed,
        Err(ParseError {
            line: 2,
            found,
            cause: Some(ParseCause::Hex(blaze_hex::DecodeError::Length { expected: 64, actual: 2 })),
            ..
        }) if found == "ab"
    ));
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Tok<'a> {
    Word(&'a str),
    Str(String),
    Punct(char),
}

impl fmt::Display for Tok<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Word(word) => f.write_str(word),
            Tok::Str(text) => write!(f, "{text:?}"),
            Tok::Punct(c) => write!(f, "{c}"),
        }
    }
}

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-' | '+')
}

fn lex<'a, 's>(line: &'a str, number: usize, scratch: Alloc<'s>) -> Result<GuardedVec<'s, Tok<'a>>> {
    // alloc: one line's tokens, parse being a test and tool path
    let mut toks = guard_vec(Vec::new(), scratch);
    let mut chars = line.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if c.is_whitespace() {
            continue;
        } else if is_word(c) {
            let mut end = at + c.len_utf8();
            while let Some((i, c)) = chars.next_if(|&(_, next)| is_word(next)) {
                end = i + c.len_utf8();
            }
            let word = line.get(at..end).ok_or_else(|| error(number, "a word", line))?;
            toks.push(Tok::Word(word));
        } else if c == '"' {
            // alloc: as above
            let mut text = String::new();
            let mut closed = false;
            while let Some((_, c)) = chars.next() {
                match c {
                    '"' => {
                        closed = true;
                        break;
                    }
                    '\\' => match chars.next() {
                        Some((_, '"')) => text.push('"'),
                        Some((_, '\\')) => text.push('\\'),
                        Some((_, 'x')) => {
                            let hi = chars.next().and_then(|it| it.1.to_digit(16));
                            let lo = chars.next().and_then(|it| it.1.to_digit(16));
                            let (Some(hi), Some(lo)) = (hi, lo) else {
                                return Err(error(number, "two hex digits after \\x", line));
                            };
                            let Ok(byte) = u8::try_from(hi * 16 + lo) else {
                                return Err(error(number, "a hex byte", line));
                            };
                            text.push(char::from(byte));
                        }
                        Some(_) | None => return Err(error(number, "an escape (\\\\, \\\" or \\xNN)", line)),
                    },
                    c => text.push(c),
                }
            }
            if !closed {
                return Err(error(number, "a closing quote", line));
            }
            toks.push(Tok::Str(text));
        } else if "()[]{},:=<>!@".contains(c) {
            toks.push(Tok::Punct(c));
        } else {
            return Err(error(number, "a word, a string or punctuation", line.get(at..).unwrap_or(line)));
        }
    }
    Ok(toks)
}

fn error(line: usize, what: &'static str, found: &str) -> ParseError {
    // alloc: the error's text, once
    ParseError { line, what, found: found.to_owned(), cause: None }
}

/// One line's tokens, read in order.
struct Line<'t, 'a> {
    toks: &'t [Tok<'a>],
    at: usize,
    line: usize,
}

impl<'t, 'a> Line<'t, 'a> {
    fn err(&self, what: &'static str) -> ParseError {
        let found = self.toks.get(self.at).map_or_else(|| "the end of the line".to_owned(), |it| it.to_string()); // alloc: the error's text, once
        ParseError { line: self.line, what, found, cause: None }
    }

    fn peek(&self) -> Option<&'t Tok<'a>> {
        self.toks.get(self.at)
    }

    fn word(&mut self, what: &'static str) -> Result<&'a str> {
        if let Some(Tok::Word(word)) = self.peek() {
            self.at += 1;
            return Ok(*word);
        }
        Err(self.err(what))
    }

    fn keyword(&mut self, keyword: &'static str) -> Result<()> {
        if self.is_keyword(keyword) {
            self.at += 1;
            return Ok(());
        }
        Err(self.err(keyword))
    }

    fn is_keyword(&self, keyword: &str) -> bool {
        matches!(self.peek(), Some(Tok::Word(word)) if *word == keyword)
    }

    fn punct(&mut self, c: char, what: &'static str) -> Result<()> {
        if self.is_punct(c) {
            self.at += 1;
            return Ok(());
        }
        Err(self.err(what))
    }

    fn is_punct(&self, c: char) -> bool {
        matches!(self.peek(), Some(Tok::Punct(it)) if *it == c)
    }

    fn string(&mut self) -> Result<&'t str> {
        if let Some(Tok::Str(text)) = self.peek() {
            self.at += 1;
            return Ok(text.as_str());
        }
        Err(self.err("a quoted string"))
    }

    fn number<T: core::str::FromStr<Err = core::num::ParseIntError>>(&mut self, what: &'static str) -> Result<T> {
        let at = self.at;
        let word = self.word(what)?;
        word.parse::<T>().map_err(|cause| {
            self.at = at;
            self.err(what).because(ParseCause::Integer(cause))
        })
    }

    /// `prefix` then a decimal: `v3`, `block2`, `ref0`.
    fn id(&mut self, prefix: &str, what: &'static str) -> Result<u32> {
        let at = self.at;
        let word = self.word(what)?;
        if let Some(digits) = word.strip_prefix(prefix).filter(|it| !it.is_empty() && it.bytes().all(|b| b.is_ascii_digit())) {
            return digits.parse::<u32>().map_err(|cause| {
                self.at = at;
                self.err(what).because(ParseCause::Integer(cause))
            });
        }
        self.at = at;
        Err(self.err(what))
    }

    /// `none` as [`NONE`], or a decimal.
    fn none_or(&mut self, what: &'static str) -> Result<u32> {
        if self.is_keyword("none") {
            self.at += 1;
            return Ok(NONE);
        }
        self.number(what)
    }

    /// `none` as 0, or `{prefix}N` as 1 + N.
    fn row_or_none(&mut self, prefix: &str, what: &'static str) -> Result<u32> {
        if self.is_keyword("none") {
            self.at += 1;
            return Ok(0);
        }
        self.one_based_id(prefix, what)
    }

    fn one_based_id(&mut self, prefix: &str, what: &'static str) -> Result<u32> {
        let at = self.at;
        self.id(prefix, what)?.checked_add(1).ok_or_else(|| {
            self.at = at;
            self.err("a row index below u32::MAX")
        })
    }

    fn column_len(&self, len: usize) -> Result<u32> {
        let Ok(len) = u32::try_from(len) else {
            return Err(self.err("a column length that fits in u32"));
        };
        Ok(len)
    }

    /// Fill a list's reserved count word from the actual payload.
    fn finish_list(&self, words: &mut [u32], count: usize) -> Result<()> {
        let (slot, items) = words.get_mut(count..)
            .and_then(|tail| tail.split_first_mut())
            .ok_or_else(|| self.err("an operand count"))?;
        *slot = self.column_len(items.len())?;
        Ok(())
    }

    /// Check the end before appending, keeping u32::MAX available as the end sentinel.
    fn column_start(&self, len: usize, additional: usize) -> Result<u32> {
        let first = self.column_len(len)?;
        if self.column_len(additional)? > u32::MAX - first {
            return Err(self.err("a column length that fits in u32"));
        }
        Ok(first)
    }

    fn opt_addr_space(&mut self) -> Result<crate::ty::AddrSpace> {
        if !self.is_punct('(') {
            return Ok(crate::ty::AddrSpace::Generic);
        }
        self.at += 1;
        let at = self.at;
        let name = self.word("an address space")?;
        let space = crate::ty::AddrSpace::from_name(name).ok_or_else(|| {
            self.at = at;
            self.err("an address space")
        })?;
        self.punct(')', "`)`")?;
        Ok(space)
    }

    fn ty(&mut self) -> Result<Ty> {
        if self.is_punct('<') {
            self.at += 1;
            let scalable = self.is_keyword("vscale");
            if scalable {
                self.at += 1;
                self.keyword("x")?;
            }
            let lanes: u32 = self.number("a lane count")?;
            self.keyword("x")?;
            let elem = self.word("a lane type")?;
            let elem = Scalar::from_name(elem).ok_or_else(|| self.err("a lane type"))?;
            let space = if elem == Scalar::Ptr { self.opt_addr_space()? } else { crate::ty::AddrSpace::Generic };
            self.punct('>', "`>`")?;
            let ty = match scalable {
                true => Ty::scalable(elem, lanes),
                false => Ty::vector(elem, lanes),
            };
            let ty = ty.ok_or_else(|| self.err("a vector LIR has"))?;
            return if elem == Scalar::Ptr {
                ty.with_addr_space(space).ok_or_else(|| self.err("a pointer address space"))
            } else {
                Ok(ty)
            };
        }
        let at = self.at;
        let word = self.word("a type")?;
        match Scalar::from_name(word) {
            Some(Scalar::None) | None => {
                if let Some(digits) = word.strip_prefix('t') {
                    let row = digits.parse::<u32>().map_err(|cause| {
                        self.at = at;
                        self.err("a compound type index").because(ParseCause::Integer(cause))
                    })?;
                    return Ty::compound(row).ok_or_else(|| {
                        self.at = at;
                        self.err("a compound row below 2^15")
                    });
                }
                self.at = at;
                Err(self.err("a type"))
            }
            Some(Scalar::Ptr) => {
                let space = self.opt_addr_space()?;
                Ok(Ty::ptr_in(space))
            }
            Some(scalar) => Ok(Ty::scalar(scalar)),
        }
    }

    fn hex_id(&mut self) -> Result<ContentId> {
        let at = self.at;
        let word = self.word("a content ID in hex")?;
        match blaze_hex::decode_array::<32>(word.as_bytes()) {
            Ok(id) => Ok(ContentId(id)),
            Err(cause) => {
                self.at = at;
                Err(self.err("a content ID in hex").because(ParseCause::Hex(cause)))
            }
        }
    }

    /// `0x` and hex words, the most significant first: the words little-endian.
    fn hex_words<'s>(&mut self, words: u32, scratch: Alloc<'s>) -> Result<GuardedVec<'s, u32>> {
        let at = self.at;
        let word = self.word("a constant in hex")?;
        let words = crate::index(words);
        let digits = word.strip_prefix("0x").filter(|it| words.checked_mul(8) == Some(it.len()));
        let Some(digits) = digits else {
            self.at = at;
            return Err(self.err("a constant of its type's words in hex"));
        };
        let chunks = digits.as_bytes().rchunks_exact(8);
        let buffer = with alloc = scratch { Vec::try_with_capacity(chunks.len()) };
        let buffer = buffer.map_err(|cause| {
            self.at = at;
            self.err("space for constant words").because(ParseCause::Allocation(cause))
        })?;
        let mut out = guard_vec(buffer, scratch);
        for chunk in chunks {
            let word = blaze_hex::decode_array::<4>(chunk).map_err(|cause| {
                self.at = at;
                self.err("a constant in hex").because(ParseCause::Hex(cause))
            })?;
            out.push(u32::from_be_bytes(word));
        }
        Ok(out)
    }

    fn end(&self) -> Result<()> {
        match self.peek() {
            None => Ok(()),
            Some(_) => Err(self.err("the end of the line")),
        }
    }

    /// `[` items separated by commas `]`.
    fn list(&mut self, open: char, close: char, mut item: impl FnMut(&mut Self) -> Result<()>) -> Result<()> {
        self.punct(open, "the start of a list")?;
        let mut first = true;
        while !self.is_punct(close) {
            if !first {
                self.punct(',', "`,`")?;
            }
            item(self)?;
            first = false;
        }
        self.punct(close, "the end of a list")
    }

    /// Bit names until the end of the line.
    fn bits<const N: usize>(&mut self, named: &[(u8, &str); N]) -> Result<u8> {
        const { assert!(N <= 8); }
        let mut bits = 0;
        while self.peek().is_some() {
            let name = self.word("a flag name")?;
            let &(bit, _) = named.iter().find(|it| it.1 == name).ok_or_else(|| {
                self.at -= 1;
                self.err("a flag name")
            })?;
            bits |= bit;
        }
        Ok(bits)
    }
}

/// Reads a function from its text form, on the global heap: [`parse_in`] with `Global`.
pub fn parse(text: &str) -> Result<Func<Global>> {
    parse_in(text, Global)
}

/// Reads a function from its text form, its columns in `alloc`.
pub fn parse_in<A: Allocator + Clone>(text: &str, alloc: A) -> Result<Func<A>> {
    let arena = Erased::new(alloc.clone());
    let scratch = arena.handle();
    let mut func = Func::new_in(Head::default(), alloc);
    let mut header = false;
    let mut in_block = false;
    for (index, raw) in text.lines().enumerate() {
        let number = index + 1;
        if raw.trim().is_empty() {
            continue;
        }
        let toks = lex(raw, number, scratch)?;
        let mut line = Line { toks: toks.as_slice(), at: 0, line: number };
        if !header {
            parse_header(&mut line, &mut func)?;
            header = true;
            continue;
        }
        if raw.starts_with(char::is_whitespace) {
            if !in_block {
                return Err(line.err("a block before its instructions"));
            }
            instruction(&mut line, &mut func, scratch)?;
            continue;
        }
        let first = line.word("a table row or a block")?;
        if first.strip_prefix("block").is_some_and(|id| !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit())) {
            line.at = 0;
            let id = line.id("block", "a block")?;
            if id != line.column_start(func.block_starts.len(), 1)? {
                return Err(line.err("blocks in order"));
            }
            let kind = line.word("a block kind")?;
            let kind = BlockKind::ALL.into_iter().find(|it| it.name() == kind).ok_or_else(|| line.err("a block kind"))?;
            line.punct(':', "`:`")?;
            line.end()?;
            func.block_starts.push(line.column_start(func.ops.len(), 1)?);
            func.block_kinds.push(kind.to_byte());
            in_block = true;
            continue;
        }
        if in_block {
            return Err(line.err("an indented instruction: tables come before blocks"));
        }
        table(first, &mut line, &mut func, scratch)?;
    }
    if !header {
        return Err(error(1, "a `func` header", ""));
    }
    Ok(func)
}

fn parse_header<A: Allocator>(line: &mut Line<'_, '_>, func: &mut Func<A>) -> Result<()> {
    line.keyword("func")?;
    func.head.ptr_bits = line.id("ptr", "the pointer width, `ptr64`")?;
    line.keyword("sig")?;
    func.head.sig = line.id("s", "the function's signature")?;
    line.keyword("attrs")?;
    line.punct('[', "`[`")?;
    let mut attrs = FnAttrs(0);
    while !line.is_punct(']') {
        let name = line.word("a function attribute")?;
        if let Some(&(bit, _)) = FnAttrs::NAMED.iter().find(|it| it.1 == name) {
            attrs = FnAttrs(attrs.0 | bit);
        } else if let Some(inline) =
            [Inline::Hint, Inline::Always, Inline::Never].into_iter().find(|it| it.name() == name)
        {
            attrs = attrs.with_inline(inline);
        } else {
            line.at -= 1;
            return Err(line.err("a function attribute"));
        }
    }
    line.punct(']', "`]`")?;
    func.head.attrs = attrs.0;
    line.keyword("features")?;
    let features = line.string()?;
    line.column_len(features.len())?;
    func.features.extend_from_slice(features.as_bytes());
    line.end()
}

/// The row number of a table's line, which must be the table's next.
fn next_row(line: &mut Line<'_, '_>, prefix: &str, len: usize) -> Result<()> {
    let row = line.id(prefix, "the table's row")?;
    if row != line.column_start(len, 1)? {
        line.at -= 1;
        return Err(line.err("the table's next row"));
    }
    line.punct('=', "`=`")
}

fn param(line: &mut Line<'_, '_>) -> Result<ParamRec> {
    let ty = line.ty()?;
    let mut rec = ParamRec { facts: 0, ty: ty.0, ext: Ext::None.to_byte(), kind: ParamKind::Value.to_byte() };
    loop {
        match line.peek() {
            Some(Tok::Word("zext")) => rec.ext = Ext::Zext.to_byte(),
            Some(Tok::Word("sext")) => rec.ext = Ext::Sext.to_byte(),
            Some(Tok::Word("sret")) => rec.kind = ParamKind::Sret.to_byte(),
            Some(Tok::Word("byval")) => rec.kind = ParamKind::Byval.to_byte(),
            Some(Tok::Word(word)) if word.starts_with('f') => {
                rec.facts = line.one_based_id("f", "a parameter's facts")?;
                continue;
            }
            Some(Tok::Word(_) | Tok::Str(_) | Tok::Punct(_)) | None => return Ok(rec),
        }
        line.at += 1;
    }
}

fn span_ref(line: &mut Line<'_, '_>) -> Result<SpanRef> {
    let anchor = line.hex_id()?;
    let index = line.number("a span's index")?;
    Ok(SpanRef { anchor, index })
}

fn table<A: Allocator>(keyword: &str, line: &mut Line<'_, '_>, func: &mut Func<A>, scratch: Alloc<'_>) -> Result<()> {
    match keyword {
        "type" => {
            next_row(line, "t", func.compounds.len())?;
            if Ty::compound(line.column_len(func.compounds.len())?).is_none() {
                return Err(line.err("a compound row below 2^15"));
            }
            let first = line.column_len(func.compound_tys.len())?;
            line.list('{', '}', |line| {
                let ty = line.ty()?;
                line.column_start(func.compound_tys.len(), 1)?;
                func.compound_tys.push(ty.0);
                Ok(())
            })?;
            let len = line.column_len(func.compound_tys.len())? - first;
            func.compounds.push(CompoundRec { first, len });
        }
        "range" => {
            next_row(line, "r", func.ranges.len())?;
            let start = line.number("a range's start")?;
            line.punct(',', "`,`")?;
            let end = line.number("a range's end")?;
            func.ranges.push(RangeRec { start, end });
        }
        "facts" => {
            next_row(line, "f", func.param_facts.len())?;
            line.keyword("deref")?;
            let deref = line.number("a dereferenceable size")?;
            line.keyword("size")?;
            let size = line.number("a pointee size")?;
            line.keyword("align")?;
            let align = line.number("an alignment's log2")?;
            line.keyword("range")?;
            let range = line.row_or_none("r", "a range")?;
            let bits = line.bits(&ParamFactsRec::NAMED)?;
            func.param_facts.push(ParamFactsRec { deref, size, range, align, bits, pad: [0; 6] });
        }
        "sig" => {
            next_row(line, "s", func.sigs.len())?;
            let conv = line.word("a calling convention")?;
            let conv = Conv::from_name(conv).ok_or_else(|| {
                line.at -= 1;
                line.err("a calling convention")
            })?;
            let first = line.column_len(func.sig_params.len())?;
            line.list('(', ')', |line| {
                let rec = param(line)?;
                line.column_start(func.sig_params.len(), 1)?;
                func.sig_params.push(rec);
                Ok(())
            })?;
            let params = line.column_len(func.sig_params.len())? - first;
            line.keyword("-")?;
            line.punct('>', "`->`")?;
            line.list('(', ')', |line| {
                let rec = param(line)?;
                line.column_start(func.sig_params.len(), 1)?;
                func.sig_params.push(rec);
                Ok(())
            })?;
            let rets = line.column_len(func.sig_params.len())? - first - params;
            let bits = match line.is_keyword("variadic") {
                true => {
                    line.at += 1;
                    SigRec::VARIADIC
                }
                false => 0,
            };
            let (Ok(params), Ok(rets)) = (u16::try_from(params), u16::try_from(rets)) else {
                return Err(line.err("a signature of fewer than 2^16 parameters"));
            };
            func.sigs.push(SigRec { first, params, rets, conv: conv.to_byte(), bits, pad: [0; 2] });
        }
        "mem" => {
            next_row(line, "m", func.mem_attrs.len())?;
            line.keyword("align")?;
            let align = line.number("an alignment's log2")?;
            line.keyword("src_align")?;
            let src_align = line.number("an alignment's log2")?;
            line.keyword("pointee_align")?;
            let pointee_align = line.number("an alignment's log2")?;
            line.keyword("range")?;
            let range = line.row_or_none("r", "a range")?;
            let bits = line.bits(&MemAttrsRec::NAMED)?;
            func.mem_attrs.push(MemAttrsRec { range, align, src_align, pointee_align, bits });
        }
        "ref" => {
            next_row(line, "ref", func.refs.len())?;
            let kind = line.word("a reference's kind")?;
            let kind = RefKind::from_name(kind).ok_or_else(|| {
                line.at -= 1;
                line.err("a reference's kind")
            })?;
            let place = match kind {
                RefKind::Data => line.id("d", "a data row")?,
                RefKind::Func | RefKind::Static | RefKind::Tls | RefKind::Vtable => line.number("a place")?,
            };
            func.refs.push(RefRec { place, kind: kind.to_word() });
        }
        "data" => {
            next_row(line, "d", func.datas.len())?;
            line.keyword("align")?;
            let align = line.number("an alignment's log2")?;
            line.keyword("bytes")?;
            let hex = line.string()?;
            let bytes_first = line.column_start(func.data_bytes.len(), hex.len() / 2)?;
            if hex.len() % 2 != 0 || !hex.is_ascii() {
                line.at -= 1;
                return Err(line.err("bytes in hex"));
            }
            for pair in hex.as_bytes().chunks_exact(2) {
                let [byte] = blaze_hex::decode_array::<1>(pair).map_err(|cause| {
                    line.at -= 1;
                    line.err("bytes in hex").because(ParseCause::Hex(cause))
                })?;
                func.data_bytes.push(byte);
            }
            line.keyword("relocs")?;
            let relocs_first = line.column_len(func.data_relocs.len())?;
            line.list('[', ']', |line| {
                let offset = line.number("an address's offset")?;
                let target = line.id("ref", "an address's reference")?;
                let addend = line.number("an address's addend")?;
                line.column_start(func.data_relocs.len(), 1)?;
                func.data_relocs.push(DataRelocRec { addend, offset, target });
                Ok(())
            })?;
            let positions_first = line.column_len(func.data_positions.len())?;
            if line.is_keyword("positions") {
                line.at += 1;
                line.list('[', ']', |line| {
                    let offset = line.number("a source position's offset")?;
                    let field = line.word("a source position's field")?;
                    let field = PositionField::from_name(field).ok_or_else(|| {
                        line.at -= 1;
                        line.err("a source position's field (`line` or `col`)")
                    })?;
                    let words = line.hex_words(4, scratch)?;
                    let item = words.iter().rev().fold(0u128, |it, &word| (it << 32) | u128::from(word));
                    let site = line.number("a source position's site")?;
                    line.column_start(func.data_positions.len(), 1)?;
                    func.data_positions.push(DataPositionRec { item: item.to_le_bytes(), offset, site, field: field.to_word() });
                    Ok(())
                })?;
            }
            func.datas.push(DataRec {
                bytes_first,
                bytes_len: line.column_len(func.data_bytes.len())? - bytes_first,
                relocs_first,
                relocs_len: line.column_len(func.data_relocs.len())? - relocs_first,
                align,
                positions_first,
                positions_len: line.column_len(func.data_positions.len())? - positions_first,
            });
        }
        "intrinsic" => {
            next_row(line, "i", func.intrinsics.len())?;
            let name = line.string()?;
            let sig = line.id("s", "an intrinsic's signature")?;
            let name_first = line.column_start(func.names.len(), name.len())?;
            func.names.extend_from_slice(name.as_bytes());
            let name_len = line.column_len(func.names.len())? - name_first;
            func.intrinsics.push(IntrinsicRec { name_first, name_len, sig });
        }
        "slot" => {
            next_row(line, "ss", func.slots.len())?;
            let size = line.number("a slot's size")?;
            line.keyword("align")?;
            let align = line.number("an alignment's log2")?;
            let kind = line.word("a slot's kind")?;
            let kind = SlotKind::from_name(kind).ok_or_else(|| {
                line.at -= 1;
                line.err("a slot's kind")
            })?;
            func.slots.push(SlotRec { size, align, kind: kind.to_byte(), pad: [0; 2] });
        }
        "asm" => asm(line, func)?,
        "span" => {
            next_row(line, "sp", func.spans.len())?;
            let span = span_ref(line)?;
            func.spans.push(span);
            if line.is_keyword("scope") {
                line.at += 1;
                let scope = line.number("a span's scope")?;
                func.span_scopes.push(scope);
            }
            if line.is_keyword("inlined") {
                line.at += 1;
                let inlined = line.none_or("a span's inlined body")?;
                func.span_inlined.push(inlined);
            }
        }
        "var" => {
            next_row(line, "x", func.variables.len())?;
            line.keyword("binding")?;
            let binding = line.number("a binding")?;
            line.keyword("slot")?;
            let slot = line.id("ss", "a slot")?;
            line.keyword("pointer")?;
            let pointer = line.none_or("an offset from a pointer")?;
            line.keyword("scope")?;
            let scope = line.none_or("a scope")?;
            line.keyword("param")?;
            let param = line.number("0 or 1")?;
            line.keyword("ty")?;
            let ty = line.hex_id()?;
            func.variables.push(VarRec { binding, slot, pointer, scope, param, ty });
        }
        "scope" => {
            next_row(line, "sc", func.scope_parents.len())?;
            line.keyword("parent")?;
            let parent = line.none_or("a parent scope")?;
            func.scope_parents.push(parent);
        }
        "inline" => {
            next_row(line, "in", func.inlined.len())?;
            line.keyword("parent")?;
            let parent = line.none_or("a parent inlined body")?;
            line.keyword("site")?;
            let call_site = span_ref(line)?;
            func.inlined.push(InlinedRec { parent, call_site });
        }
        _ => {
            line.at = 0;
            return Err(line.err("a table's keyword, a block or an indented instruction"));
        }
    }
    line.end()
}

/// An `asm` row: its text goes in as the builder writes it, its template's text pieces,
/// then its operands' registers, then its clobbers.
fn asm<A: Allocator>(line: &mut Line<'_, '_>, func: &mut Func<A>) -> Result<()> {
    next_row(line, "a", func.asms.len())?;
    line.keyword("options")?;
    line.punct('[', "`[`")?;
    let mut options = 0;
    while !line.is_punct(']') {
        let name = line.word("an asm option")?;
        let &(bit, _) = AsmRec::NAMED.iter().find(|it| it.1 == name).ok_or_else(|| {
            line.at -= 1;
            line.err("an asm option")
        })?;
        options |= bit;
    }
    line.punct(']', "`]`")?;
    line.keyword("clobbers")?;
    let clobbers = line.string()?;
    line.keyword("pieces")?;
    let pieces_first = line.column_len(func.asm_pieces.len())?;
    line.list('[', ']', |line| {
        let piece = match line.peek() {
            Some(Tok::Str(text)) => {
                line.at += 1;
                let a = line.column_start(func.asm_text.len(), text.len())?;
                func.asm_text.extend_from_slice(text.as_bytes());
                AsmPieceRec { kind: AsmPieceRec::TEXT, a, b: line.column_len(text.len())? }
            }
            Some(Tok::Word(_) | Tok::Punct(_)) | None => {
                line.punct('{', "a template's text or `{operand}`")?;
                let a = line.number("an operand's place")?;
                let mut b = 0;
                if line.is_punct(':') {
                    line.at += 1;
                    let modifier = line.word("a modifier")?;
                    let mut chars = modifier.chars();
                    let (Some(c), None) = (chars.next(), chars.next()) else {
                        line.at -= 1;
                        return Err(line.err("a modifier of one character"));
                    };
                    b = u32::from(c);
                }
                line.punct('}', "`}`")?;
                AsmPieceRec { kind: AsmPieceRec::OPERAND, a, b }
            }
        };
        line.column_start(func.asm_pieces.len(), 1)?;
        func.asm_pieces.push(piece);
        Ok(())
    })?;
    line.keyword("operands")?;
    let operands_first = line.column_len(func.asm_operands.len())?;
    line.list('[', ']', |line| {
        let kind = line.word("an operand's kind")?;
        let kind = AsmOperandKind::from_name(kind).ok_or_else(|| {
            line.at -= 1;
            line.err("an operand's kind")
        })?;
        let class = match line.word("`reg` or `class`")? {
            "reg" => 0,
            "class" => 1,
            _ => {
                line.at -= 1;
                return Err(line.err("`reg` or `class`"));
            }
        };
        let reg = line.string()?;
        let aux = line.number("an operand's aux word")?;
        let reg_first = line.column_start(func.asm_text.len(), reg.len())?;
        func.asm_text.extend_from_slice(reg.as_bytes());
        line.column_start(func.asm_operands.len(), 1)?;
        func.asm_operands.push(AsmOperandRec {
            reg_first,
            reg_len: line.column_len(reg.len())?,
            aux,
            kind: kind.to_byte(),
            class,
            pad: [0; 2],
        });
        Ok(())
    })?;
    let clobbers_first = line.column_start(func.asm_text.len(), clobbers.len())?;
    func.asm_text.extend_from_slice(clobbers.as_bytes());
    func.asms.push(AsmRec {
        pieces_first,
        pieces_len: line.column_len(func.asm_pieces.len())? - pieces_first,
        operands_first,
        operands_len: line.column_len(func.asm_operands.len())? - operands_first,
        options,
        clobbers_first,
        clobbers_len: line.column_len(func.asm_text.len())? - clobbers_first,
    });
    Ok(())
}

/// Reads a target: `blockN(args)`.
fn target(line: &mut Line<'_, '_>, words: &mut GuardedVec<'_, u32>) -> Result<()> {
    words.push(line.id("block", "a block")?);
    let count = words.len();
    words.push(0);
    line.list('(', ')', |line| {
        words.push(line.id("v", "a value")?);
        Ok(())
    })?;
    line.finish_list(words.as_mut_slice(), count)
}

fn instruction<A: Allocator>(line: &mut Line<'_, '_>, func: &mut Func<A>, scratch: Alloc<'_>) -> Result<()> {
    // All six instruction columns grow together, including for valueless operations.
    let at = line.column_start(func.ops.len(), 1)?;
    let has_value = matches!(line.toks.get(1), Some(Tok::Punct('=')));
    if has_value {
        let value = line.id("v", "the instruction's value")?;
        if value != at {
            line.at -= 1;
            return Err(line.err("the instruction's own index as its value"));
        }
        line.punct('=', "`=`")?;
    }
    let spelled = line.word("an operation")?;
    let mut parts = spelled.split('.');
    let name = parts.next().unwrap_or("");
    let Some(op) = Op::from_name(name) else {
        line.at -= 1;
        return Err(line.err("an operation"));
    };
    // alloc: a flag name list, parse being a test and tool path
    let mut names = guard_vec(Vec::new(), scratch);
    for part in parts {
        names.push(part);
    }
    let info = op.info();
    let flags = flags::parse(info.flags, names.as_slice()).map_err(|name| {
        line.at -= 1;
        line.err("flags its operation's class has").because(ParseCause::Flag(name.to_owned()))
    })?;
    let ty = match has_value {
        true => line.ty()?,
        false => Ty::NONE,
    };
    // alloc: one instruction's operand words, parse being a test and tool path
    let mut words = guard_vec(Vec::new(), scratch);
    let mut scrutinee = None;
    for (i, &field) in info.layout.fields().iter().enumerate() {
        if i > 0 {
            line.punct(',', "`,` between operands")?;
        }
        match field {
            Field::Value => {
                let value = line.id("v", "a value")?;
                scrutinee = Some(value);
                words.push(value);
            }
            Field::Imm => words.push(line.number("an immediate")?),
            Field::Offset => {
                let offset = line.number::<i32>("a signed offset")?;
                words.push(u32::from_ne_bytes(offset.to_ne_bytes()));
            }
            Field::IntCond => {
                let name = line.word("a comparison")?;
                let cond = IntCond::from_name(name).ok_or_else(|| line.err("a comparison"))?;
                words.push(cond.word());
            }
            Field::FloatCond => {
                let name = line.word("a float comparison")?;
                let cond = FloatCond::from_name(name).ok_or_else(|| line.err("a float comparison"))?;
                words.push(cond.to_word());
            }
            Field::Rmw => {
                let name = line.word("an atomic operation")?;
                let rmw = AtomicRmw::from_name(name).ok_or_else(|| line.err("an atomic operation"))?;
                words.push(rmw.to_word());
            }
            Field::Ref => words.push(line.id("ref", "a reference")?),
            Field::Sig => words.push(line.id("s", "a signature")?),
            Field::Slot => words.push(line.id("ss", "a slot")?),
            Field::Intrinsic => words.push(line.id("i", "an intrinsic")?),
            Field::Asm => words.push(line.id("a", "an asm block")?),
            Field::Block => words.push(line.id("block", "a block")?),
            Field::Target => target(line, &mut words)?,
            Field::Values | Field::Blocks | Field::Mask => {
                let count = words.len();
                words.push(0);
                let (open, close) = if field == Field::Values { ('(', ')') } else { ('[', ']') };
                line.list(open, close, |line| {
                    let word = if field == Field::Values {
                        line.id("v", "a value")?
                    } else if field == Field::Blocks {
                        line.id("block", "a block")?
                    } else {
                        line.number("a lane")?
                    };
                    words.push(word);
                    Ok(())
                })?;
                line.finish_list(words.as_mut_slice(), count)?;
            }
            Field::Const => {
                let constant = line.hex_words(ty.const_words(), scratch)?;
                words.extend_from_slice(constant.as_slice());
            }
            Field::Cases => {
                let width = scrutinee
                    .and_then(|it| func.tys.get(crate::index(it)))
                    .map_or(0, |&it| Ty(it).const_words());
                let count = words.len();
                words.push(0);
                let mut cases = 0u32;
                line.list('[', ']', |line| {
                    let constant = line.hex_words(width, scratch)?;
                    words.extend_from_slice(constant.as_slice());
                    line.punct(':', "`:`")?;
                    target(line, &mut words)?;
                    cases = cases.checked_add(1).ok_or_else(|| line.err("at most u32::MAX cases"))?;
                    Ok(())
                })?;
                *words.get_mut(count).ok_or_else(|| line.err("a case count"))? = cases;
            }
        }
    }
    let mut attrs = 0;
    let mut loc = 0;
    if line.is_punct('!') {
        line.at += 1;
        attrs = line.one_based_id("m", "memory attributes")?;
    }
    if line.is_punct('@') {
        line.at += 1;
        loc = line.one_based_id("sp", "a span")?;
    }
    line.end()?;
    let data = match info.layout {
        Layout::None => 0,
        Layout::Data(_) => words.first().copied().unwrap_or(0),
        Layout::Extra(_) => {
            let first = line.column_start(func.extra.len(), words.len())?;
            func.extra.extend_from_slice(words.as_slice());
            first
        }
    };
    func.ops.push(op.to_byte());
    func.flags.push(flags.0);
    func.tys.push(ty.0);
    func.data.push(data);
    func.attrs.push(attrs);
    func.locs.push(loc);
    Ok(())
}
