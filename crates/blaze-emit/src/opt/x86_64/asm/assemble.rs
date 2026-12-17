//! The x86-64 `asm!` / `naked_asm!` template reader: the template's text, its placeholders
//! already rendered as register names or `$symN` (asm.rs), read as Rust's x86 `asm!` reads it,
//! Intel syntax without `%` prefixes (LLVM's `.intel_syntax noprefix`), and each statement
//! assembled.
//!
//! Comments (LLVM's X86 MCAsmInfo comment string `#`, and its AsmLexer's `//` and `/* .. */`):
//! `#` and `//` run to the end of the line; `/* .. */` anywhere, also across lines, an
//! unterminated one refused. Statements end at a newline (the Reference: several template
//! strings are joined with `\n`) or at `;`, the separator. A statement left blank once its
//! comments are gone assembles to nothing.
//!
//! Supported forms (covering `std`/`core`, `blaze-sys`, `blaze-trace`, and `blaze-launch-rt`):
//! - zero-operand: `cpuid`, `syscall`, `rdtsc`, `rdtscp`, `ret`, `ud2`, `nop`, `pause`;
//! - unary 16/32/64-bit GPR: `rdrand`, `rdseed`;
//! - unary 64-bit GPR: `push r64`, `pop r64`;
//! - `mov` (reg-reg 64/32, reg-imm 64/32, `r64, qword ptr fs:[0]`, load/store `[base (+|-) disp]`);
//! - `xchg` (reg-reg 64/32), `test` (reg-reg 64/32), `lea r64/r32, [base (+|-) disp]`;
//! - ALU `add`, `or`, `and`, `sub`, `xor`, `cmp` (reg-reg 64/32, reg-imm32 64/32);
//! - 128-bit XMM unaligned load/store: `movups`, `movdqu`;
//! - floating-point control loads/stores: `ldmxcsr`, `stmxcsr`, `fldcw`, `fnstcw`;
//! - local numeric labels (`2:`) with forward (`2f`) and backward (`2b`) `jmp`/`jcc`;
//! - `call`/`jmp` to `$symN` (emitting direct `rel32` or RIP-relative GOT per `got_mode`),
//!   `[qword ptr] [base (+|-) disp]`, or `r64`.
//!
//! Anything else is refused by name, never guessed.

use blaze_code::ByteSink;
use blaze_own::{Alloc, DropWith, LinearGuard, cap};
use core::num::NonZeroUsize;
use crate::pass::scratch_vec;

use super::super::super::enc_x64::{self as x64, Cc, FpControlMem, XReg};
use super::AsmEffects;

/// The most bytes one statement holds once its comments are gone.
const STATEMENT_MOST: usize = 256;

/// A general register named in a statement: its number and width in bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Gpr {
    pub(super) reg: XReg,
    pub(super) bits: u32,
}

/// One `sym` call/jump relocation site recorded while assembling a template.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct SymSite {
    pub(super) disp_at: u32,
    pub(super) sym: u32,
}

/// Optional Intel memory-operand size prefix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MemSize {
    Word,
    Dword,
    Qword,
    Xmmword,
}

/// Number of bytes for a scalar move with a matching or implicit size prefix.
fn mov_bytes(bits: u32, size: Option<MemSize>) -> Option<u8> {
    match size {
        None => match bits {
            64 => Some(8),
            32 => Some(4),
            _ => None,
        },
        Some(MemSize::Qword) => (bits == 64).then_some(8),
        Some(MemSize::Dword) => (bits == 32).then_some(4),
        Some(MemSize::Word | MemSize::Xmmword) => None,
    }
}

/// A parsed Intel memory operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MemOp {
    /// `fs:[0]` (System V AMD64 ELF thread pointer).
    FsZero,
    /// `[base + disp]` with 64-bit base GPR.
    BaseDisp { base: XReg, disp: i32, size: Option<MemSize> },
}

/// The general registers' names by number, 64-, 32-, 16- and 8-bit (low byte).
const NAMES: [[&str; 4]; 16] = [
    ["rax", "eax", "ax", "al"],
    ["rcx", "ecx", "cx", "cl"],
    ["rdx", "edx", "dx", "dl"],
    ["rbx", "ebx", "bx", "bl"],
    ["rsp", "esp", "sp", "spl"],
    ["rbp", "ebp", "bp", "bpl"],
    ["rsi", "esi", "si", "sil"],
    ["rdi", "edi", "di", "dil"],
    ["r8", "r8d", "r8w", "r8b"],
    ["r9", "r9d", "r9w", "r9b"],
    ["r10", "r10d", "r10w", "r10b"],
    ["r11", "r11d", "r11w", "r11b"],
    ["r12", "r12d", "r12w", "r12b"],
    ["r13", "r13d", "r13w", "r13b"],
    ["r14", "r14d", "r14w", "r14b"],
    ["r15", "r15d", "r15w", "r15b"],
];

/// Register `reg`'s name at `bits` (64, 32, 16 or 8).
pub(super) fn name(reg: XReg, bits: u32) -> Option<&'static str> {
    let &[qword, dword, word, byte] = NAMES.get(usize::from(reg))?;
    match bits {
        64 => Some(qword),
        32 => Some(dword),
        16 => Some(word),
        8 => Some(byte),
        _ => None,
    }
}

/// The general register named `token` (any case).
pub(super) fn gpr(token: &[u8]) -> Option<Gpr> {
    let mut lower = [0u8; 8];
    let lower = lower.get_mut(..token.len())?;
    for (slot, &byte) in lower.iter_mut().zip(token) {
        *slot = byte.to_ascii_lowercase();
    }
    NAMES.iter().enumerate().find_map(|(n, row)| {
        let width = row.iter().position(|name| name.as_bytes() == &*lower)?;
        Some(Gpr { reg: XReg::try_from(n).ok()?, bits: *[64, 32, 16, 8].get(width)? })
    })
}

/// The XMM register `xmm0`..`xmm15` named `token` (any case).
fn xmm(token: &[u8]) -> Option<XReg> {
    let prefix = token.get(..3)?;
    if !prefix.eq_ignore_ascii_case(b"xmm") {
        return None;
    }
    let digits = token.get(3..)?;
    let n = match digits {
        [d] if d.is_ascii_digit() => d - b'0',
        [a, b] if a.is_ascii_digit() && b.is_ascii_digit() && *a != b'0' => (a - b'0') * 10 + (b - b'0'),
        _ => return None,
    };
    (n < 16).then_some(n)
}

#[derive(Debug)]
enum NumberError {
    Utf8(core::str::Utf8Error),
    Digits(core::num::ParseIntError),
    SignedRange(core::num::TryFromIntError),
}

impl NumberError {
    // The tier's refusal carries a static reason. Keep the original error until that boundary.
    fn why(self) -> &'static str {
        use core::num::IntErrorKind;
        match self {
            Self::Utf8(error) if error.error_len().is_none() => "truncated UTF-8 in an x86-64 asm number",
            Self::Utf8(_) => "invalid UTF-8 in an x86-64 asm number",
            Self::Digits(error) if *error.kind() == IntErrorKind::Empty => "missing x86-64 asm digits",
            Self::Digits(error) if *error.kind() == IntErrorKind::PosOverflow => "x86-64 asm number overflow",
            Self::Digits(_) => "invalid digit in an x86-64 asm number",
            Self::SignedRange(_error) => "x86-64 asm integer outside i128 range",
        }
    }
}

fn parse_index(digits: &[u8]) -> Result<u32, NumberError> {
    core::str::from_utf8(digits).map_err(NumberError::Utf8)?.parse().map_err(NumberError::Digits)
}

/// Only a non-numeric operand may fall through to register selection.
fn parse_int(token: &[u8]) -> Result<Option<i128>, NumberError> {
    let token = token.trim_ascii();
    let (neg, rest) = match token {
        [b'-', rest @ ..] => (true, rest),
        [b'+', rest @ ..] => (false, rest),
        [first, ..] if first.is_ascii_digit() => (false, token),
        [] | [_, ..] => return Ok(None),
    };
    let (radix, digits) = if let [b'0', b'x' | b'X', digits @ ..] = rest {
        (16u32, digits)
    } else {
        (10u32, rest)
    };
    let s = core::str::from_utf8(digits).map_err(NumberError::Utf8)?;
    let mag = u128::from_str_radix(s, radix).map_err(NumberError::Digits)?;
    if neg && mag == i128::MIN.unsigned_abs() {
        return Ok(Some(i128::MIN));
    }
    let value = i128::try_from(mag).map_err(NumberError::SignedRange)?;
    Ok(Some(if neg { -value } else { value }))
}

/// Parses a `$symN` placeholder rendered by `asm.rs`.
fn parse_sym_ref(token: &[u8]) -> Result<Option<u32>, NumberError> {
    token.strip_prefix(b"$sym").map(parse_index).transpose()
}

/// Parses a local numeric label reference (`2f` -> `(2, true)`, `2b` -> `(2, false)`).
fn parse_local_label_ref(token: &[u8]) -> Result<Option<(u32, bool)>, NumberError> {
    let Some((&last, digits)) = token.split_last() else { return Ok(None) };
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return Ok(None);
    }
    if !matches!(last, b'f' | b'F' | b'b' | b'B') {
        return Ok(None);
    }
    Ok(Some((parse_index(digits)?, matches!(last, b'f' | b'F'))))
}

/// Strips an optional Intel size qualifier (`word ptr`, `dword ptr`, `qword ptr`, `xmmword ptr`).
fn strip_size_ptr(mut s: &[u8]) -> Result<(Option<MemSize>, &[u8]), &'static str> {
    s = s.trim_ascii();
    let split = s.iter().position(u8::is_ascii_whitespace).unwrap_or(s.len());
    let (first, tail) = s.split_at(split);
    let size = if first.eq_ignore_ascii_case(b"word") {
        Some(MemSize::Word)
    } else if first.eq_ignore_ascii_case(b"qword") {
        Some(MemSize::Qword)
    } else if first.eq_ignore_ascii_case(b"dword") {
        Some(MemSize::Dword)
    } else if first.eq_ignore_ascii_case(b"xmmword") {
        Some(MemSize::Xmmword)
    } else {
        None
    };
    let Some(size) = size else {
        return Ok((None, s));
    };
    let tail = tail.trim_ascii_start();
    let split2 = tail.iter().position(u8::is_ascii_whitespace).unwrap_or(tail.len());
    let (kw, rest) = tail.split_at(split2);
    if !kw.eq_ignore_ascii_case(b"ptr") {
        return Err("an x86-64 `asm!` memory size qualifier without `ptr`");
    }
    Ok((Some(size), rest.trim_ascii_start()))
}

/// Parses `[qword ptr] fs:[0]` or `[word|dword|qword|xmmword ptr] [base (+|-) disp]`.
fn parse_mem(token: &[u8]) -> Result<MemOp, &'static str> {
    let (size, rest) = strip_size_ptr(token)?;
    if rest.get(..3).is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"fs:")) {
        if size.is_some() && size != Some(MemSize::Qword) {
            return Err("an `fs:[0]` operand of other than `qword ptr` width in an x86-64 `asm!` template");
        }
        let inner = rest
            .get(3..)
            .and_then(|r| r.trim_ascii().strip_prefix(b"["))
            .and_then(|r| r.strip_suffix(b"]"))
            .map(u8_trim)
            .ok_or("an unsupported `fs:` memory operand in an x86-64 `asm!` template (only `fs:[0]` is supported)")?;
        if parse_int(inner).map_err(NumberError::why)? == Some(0) {
            return Ok(MemOp::FsZero);
        }
        return Err("an unsupported `fs:` offset in an x86-64 `asm!` template (only `fs:[0]` is supported)");
    }
    let inner = rest
        .strip_prefix(b"[")
        .and_then(|r| r.strip_suffix(b"]"))
        .map(u8_trim)
        .ok_or("a malformed memory operand in an x86-64 `asm!` template")?;
    if inner.contains(&b'*') {
        return Err("a scaled-index memory operand in an x86-64 `asm!` template");
    }
    // Split `[base]` vs `[base + disp]` / `[base - disp]`.
    if let Some(op_pos) = inner.iter().position(|&b| b == b'+' || b == b'-') {
        let Some((base_tok, [sign, disp_tok @ ..])) = inner.split_at_checked(op_pos) else {
            return Err("a missing displacement operator in an x86-64 `asm!` template");
        };
        let base_tok = base_tok.trim_ascii();
        let disp_tok = disp_tok.trim_ascii();
        let base = gpr(base_tok).ok_or("a memory base that is not a 64-bit general register in an x86-64 `asm!` template")?;
        if base.bits != 64 {
            return Err("a non-64-bit base register in an x86-64 `asm!` memory operand");
        }
        let raw = parse_int(disp_tok).map_err(NumberError::why)?
            .ok_or("a non-integer memory displacement in an x86-64 `asm!` template")?;
        let signed = if *sign == b'-' {
            raw.checked_neg().ok_or("a memory displacement overflow in an x86-64 `asm!` template")?
        } else {
            raw
        };
        let Ok(disp) = i32::try_from(signed) else {
            return Err("a memory displacement outside i32 range in an x86-64 `asm!` template");
        };
        Ok(MemOp::BaseDisp { base: base.reg, disp, size })
    } else {
        let base = gpr(inner).ok_or("a memory base that is not a 64-bit general register in an x86-64 `asm!` template")?;
        if base.bits != 64 {
            return Err("a non-64-bit base register in an x86-64 `asm!` memory operand");
        }
        Ok(MemOp::BaseDisp { base: base.reg, disp: 0, size })
    }
}

fn u8_trim(s: &[u8]) -> &[u8] {
    s.trim_ascii()
}

/// A numeric label may be redefined. Backward jumps use its last definition,
/// while the next definition drains only this label's chain of forward jumps.
/// Both the code offset and the forward-chain indices are one-based.
struct LocalLabel {
    last: Option<NonZeroUsize>,
    pending: Option<NonZeroUsize>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LocalLabel>() == 16);

/// Displacement offset and one-based previous site for the same label.
type ForwardSite = (usize, Option<NonZeroUsize>);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ForwardSite>() == 16);

/// Assembler state across all statements of one template (for local numeric labels & `sym` sites).
struct State<'b, S: ByteSink> {
    effects: AsmEffects,
    got_mode: bool,
    code: &'b mut S,
    sym_sites: &'b mut cap::Vec<SymSite>,
    labels: &'b mut cap::BTreeMap<u32, LocalLabel>,
    forward: &'b mut cap::Vec<ForwardSite>,
}

impl<S: ByteSink> State<'_, S> {
    fn patch_rel32(&mut self, disp_at: usize, target: usize) -> Result<(), &'static str> {
        let next_ip = disp_at.checked_add(4).ok_or("an x86-64 `asm!` branch offset overflow")?;
        let delta = isize::try_from(target)
            .ok()
            .zip(isize::try_from(next_ip).ok())
            .and_then(|(t, n)| t.checked_sub(n))
            .and_then(|d| i32::try_from(d).ok())
            .ok_or("an x86-64 `asm!` local label branch out of 32-bit relative range")?;
        let slot = self
            .code
            .bytes_mut()
            .get_mut(disp_at..next_ip)
            .ok_or("an x86-64 `asm!` branch patch past emitted code")?;
        slot.copy_from_slice(&delta.to_le_bytes());
        Ok(())
    }

    fn define_label(&mut self, num: u32) -> Result<(), &'static str> using alloc: Alloc<'_> {
        let here = self.code.bytes_mut().len();
        let last = here.checked_add(1).and_then(NonZeroUsize::new).ok_or("x86-64 label offset overflow")?;
        let old = self.labels.insert(num, LocalLabel { last: Some(last), pending: None });
        let mut pending = old.and_then(|label| label.pending);
        while let Some(i) = pending {
            let &(disp_at, previous) = self.forward.get(i.get() - 1).ok_or("invalid x86-64 forward label index")?;
            self.patch_rel32(disp_at, here)?;
            pending = previous;
        }
        Ok(())
    }

    fn branch_local(&mut self, disp_at: usize, num: u32, forward: bool) -> Result<(), &'static str> using alloc: Alloc<'_> {
        if forward {
            let index = self.forward.len().checked_add(1).and_then(NonZeroUsize::new)
                .ok_or("x86-64 forward label index overflow")?;
            let previous = if let Some(label) = self.labels.get_mut(&num) {
                label.pending.replace(index)
            } else {
                self.labels.insert(num, LocalLabel { last: None, pending: Some(index) });
                None
            };
            self.forward.push((disp_at, previous));
            Ok(())
        } else {
            let target = self
                .labels
                .get(&num)
                .and_then(|label| label.last)
                .ok_or("an undefined backward local label in an x86-64 `asm!` template")?;
            self.patch_rel32(disp_at, target.get() - 1)
        }
    }

    fn record_sym(&mut self, disp_at: usize, sym: u32) -> Result<(), &'static str> using alloc: Alloc<'_> {
        let Ok(disp_at) = u32::try_from(disp_at) else {
            return Err("an x86-64 `asm!` symbol displacement offset past u32");
        };
        self.sym_sites.push(SymSite { disp_at, sym });
        Ok(())
    }
}

/// Assembles template `text` (placeholders rendered) onto `code`, recording any `$symN`
/// call/jump relocation sites into `sym_sites`.
pub(super) fn assemble<'b, 'a, S: ByteSink>(
    text: &[u8],
    got_mode: bool,
    code: &'b mut S,
    sym_sites: &'b mut cap::Vec<SymSite>,
) -> Result<AsmEffects, &'static str> using alloc: Alloc<'a> {
    let mut labels = LinearGuard::new(cap::BTreeMap::<u32, LocalLabel>::new(), |map| map.drop_with(alloc));
    let mut forward = scratch_vec(cap::Vec::new());
    let mut st = State {
        effects: AsmEffects::default(),
        got_mode,
        code,
        sym_sites,
        labels: &mut labels,
        forward: &mut forward.0,
    };
    let mut stmt = [0u8; STATEMENT_MOST];
    let mut len = 0usize;
    let mut i = 0usize;
    while let Some(&byte) = text.get(i) {
        let next = text.get(i + 1).copied();
        match (byte, next) {
            (b'/', Some(b'*')) => {
                let close = text.get(i + 2..).and_then(|rest| rest.windows(2).position(|w| w == b"*/"));
                let close = close.ok_or("an unterminated `/*` comment in an x86-64 `asm!` template")?;
                i += 2 + close + 2;
                // A comment separates tokens as a space does.
                push(&mut stmt, &mut len, b' ')?;
                continue;
            }
            (b'#', _) | (b'/', Some(b'/')) => {
                while text.get(i).is_some_and(|&b| b != b'\n') {
                    i += 1;
                }
                continue;
            }
            (b'\n' | b';', _) => {
                statement(stmt.get(..len).ok_or("invalid x86-64 statement length")?, &mut st)?;
                len = 0;
            }
            (_, Some(_) | None) => push(&mut stmt, &mut len, byte)?,
        }
        i += 1;
    }
    statement(stmt.get(..len).ok_or("invalid x86-64 statement length")?, &mut st)?;
    if st.labels.values().any(|label| label.pending.is_some()) {
        return Err("an undefined forward local label in an x86-64 `asm!` template");
    }
    Ok(st.effects)
}

fn push(stmt: &mut [u8; STATEMENT_MOST], len: &mut usize, byte: u8) -> Result<(), &'static str> {
    let slot = stmt.get_mut(*len).ok_or("an x86-64 `asm!` statement of more than 256 bytes")?;
    *slot = byte;
    *len += 1;
    Ok(())
}

/// Condition code for a conditional jump mnemonic (`jz`, `jnz`, `jl`, etc.).
fn jcc_cond(mnemonic: &[u8]) -> Option<Cc> {
    let is = |name: &str| mnemonic.eq_ignore_ascii_case(name.as_bytes());
    if is("je") || is("jz") {
        Some(Cc::E)
    } else if is("jne") || is("jnz") {
        Some(Cc::Ne)
    } else if is("jl") || is("jnge") {
        Some(Cc::L)
    } else if is("jle") || is("jng") {
        Some(Cc::Le)
    } else if is("jg") || is("jnle") {
        Some(Cc::G)
    } else if is("jge") || is("jnl") {
        Some(Cc::Ge)
    } else if is("jb") || is("jc") || is("jnae") {
        Some(Cc::B)
    } else if is("jbe") || is("jna") {
        Some(Cc::Be)
    } else if is("ja") || is("jnbe") {
        Some(Cc::A)
    } else if is("jae") || is("jnc") || is("jnb") {
        Some(Cc::Ae)
    } else if is("js") {
        Some(Cc::S)
    } else if is("jns") {
        Some(Cc::Ns)
    } else if is("jo") {
        Some(Cc::O)
    } else if is("jno") {
        Some(Cc::No)
    } else if is("jp") || is("jpe") {
        Some(Cc::P)
    } else if is("jnp") || is("jpo") {
        Some(Cc::Np)
    } else {
        None
    }
}

/// ALU binary mnemonic `(rr_opcode, ri_modrm_ext)`.
fn alu_op(mnemonic: &[u8]) -> Option<(u8, u8)> {
    let is = |name: &str| mnemonic.eq_ignore_ascii_case(name.as_bytes());
    if is("add") {
        Some((0x01, 0))
    } else if is("or") {
        Some((0x09, 1))
    } else if is("and") {
        Some((0x21, 4))
    } else if is("sub") {
        Some((0x29, 5))
    } else if is("xor") {
        Some((0x31, 6))
    } else if is("cmp") {
        Some((0x39, 7))
    } else {
        None
    }
}

/// Splits a two-operand argument list `a, b`.
fn two_ops(rest: &[u8]) -> Result<(&[u8], &[u8]), &'static str> {
    let mut parts = rest.split(|&b| b == b',');
    let (Some(a), Some(b), None) = (parts.next(), parts.next(), parts.next()) else {
        return Err("an x86-64 `asm!` instruction of other than two operands");
    };
    Ok((a.trim_ascii(), b.trim_ascii()))
}

/// Checks a GPR token is 64- or 32-bit.
fn gpr_32_64(token: &[u8]) -> Result<Gpr, &'static str> {
    match gpr(token) {
        Some(g) if g.bits == 64 || g.bits == 32 => Ok(g),
        Some(_) => Err("a 16- or 8-bit register in an x86-64 `asm!` template (the assembler takes 64- and 32-bit ones)"),
        None => Err("an x86-64 `asm!` operand that is no general register"),
    }
}

/// One statement, its comments gone.
fn statement(stmt: &[u8], st: &mut State<'_, impl ByteSink>) -> Result<(), &'static str> using alloc: Alloc<'_> {
    // A colon ends a local numeric label even when the next token is adjacent.
    let mut stmt = stmt.trim_ascii();
    let (mnemonic, rest) = loop {
        if stmt.is_empty() {
            return Ok(());
        }
        let end = stmt.iter().position(|&b| b == b':' || b.is_ascii_whitespace()).unwrap_or(stmt.len());
        let (label, rest) = stmt.split_at_checked(end).ok_or("invalid x86-64 token boundary")?;
        let rest = rest.trim_ascii_start();
        let Some(tail) = rest.strip_prefix(b":") else {
            break (label, rest);
        };
        stmt = tail.trim_ascii_start();
        if label.is_empty() || !label.iter().all(u8::is_ascii_digit) {
            return Err("a non-numeric label in an x86-64 `asm!` template");
        }
        let num = parse_index(label).map_err(NumberError::why)?;
        st.define_label(num)?;
    };

    if mnemonic.first() == Some(&b'.') {
        return Err("an assembler directive in an x86-64 `asm!` template");
    }
    let is = |name: &str| mnemonic.eq_ignore_ascii_case(name.as_bytes());

    // Zero-operand instructions.
    if is("cpuid") || is("syscall") || is("rdtsc") || is("rdtscp") || is("ret") || is("ud2") || is("nop") || is("pause") {
        if !rest.is_empty() {
            return Err("a zero-operand x86-64 `asm!` instruction given an operand");
        }
        if is("cpuid") {
            x64::cpuid(st.code);
        } else if is("syscall") {
            x64::syscall(st.code);
            st.effects.0 |= AsmEffects::SYSCALL;
        } else if is("rdtsc") {
            x64::rdtsc(st.code);
            st.effects.0 |= AsmEffects::RDTSC;
        } else if is("rdtscp") {
            x64::rdtscp(st.code);
            st.effects.0 |= AsmEffects::RDTSCP;
        } else if is("ret") {
            x64::ret(st.code);
        } else if is("ud2") {
            x64::ud2(st.code);
        } else if is("nop") {
            x64::nop(st.code);
        } else {
            x64::pause(st.code);
        }
        return Ok(());
    }

    if is("rdrand") || is("rdseed") {
        let dst = gpr(rest).ok_or("rdrand/rdseed requires one general register")?;
        let seed = is("rdseed");
        x64::random_gpr(st.code, seed, dst.reg, dst.bits)?;
        st.effects.0 |= if seed { AsmEffects::RDSEED } else { AsmEffects::RDRAND };
        return Ok(());
    }

    // `push r64` / `pop r64`.
    if is("push") || is("pop") {
        let g = gpr(rest).ok_or("`push`/`pop` with an operand other than a 64-bit general register in an x86-64 `asm!` template")?;
        if g.bits != 64 {
            return Err("`push`/`pop` of a non-64-bit register in an x86-64 `asm!` template");
        }
        if is("push") {
            x64::push_r64(st.code, g.reg);
        } else {
            x64::pop_r64(st.code, g.reg);
        }
        return Ok(());
    }

    // Conditional branches to local numeric labels (`jz 2f`, `jne 1b`, ...).
    if let Some(cc) = jcc_cond(mnemonic) {
        let (num, forward) = parse_local_label_ref(rest).map_err(NumberError::why)?
            .ok_or("a conditional jump target other than a local numeric label (`Nf`/`Nb`) in an x86-64 `asm!` template")?;
        let disp_at = x64::jcc_rel32(st.code, cc);
        st.branch_local(disp_at, num, forward)?;
        return Ok(());
    }

    // `call` and `jmp` (`$symN`, local label for `jmp`, indirect memory `[base + disp]`, or `r64`).
    if is("call") || is("jmp") {
        let is_call = is("call");
        if let Some(sym) = parse_sym_ref(rest).map_err(NumberError::why)? {
            let disp_at = match (is_call, st.got_mode) {
                (true, true) => x64::call_rip_got(st.code),
                (true, false) => x64::call_rel32(st.code),
                (false, true) => x64::jmp_rip_got(st.code),
                (false, false) => x64::jmp_rel32(st.code),
            };
            st.record_sym(disp_at, sym)?;
            return Ok(());
        }
        if !is_call {
            if let Some((num, forward)) = parse_local_label_ref(rest).map_err(NumberError::why)? {
                let disp_at = x64::jmp_rel32(st.code);
                st.branch_local(disp_at, num, forward)?;
                return Ok(());
            }
        }
        if rest.contains(&b'[') {
            match parse_mem(rest)? {
                MemOp::BaseDisp { base, disp, size: None | Some(MemSize::Qword) } => {
                    if is_call {
                        x64::call_mem_disp(st.code, base, disp);
                    } else {
                        x64::jmp_mem_disp(st.code, base, disp);
                    }
                    return Ok(());
                }
                MemOp::FsZero | MemOp::BaseDisp { size: Some(MemSize::Word | MemSize::Dword | MemSize::Xmmword), .. } => {
                    return Err("an indirect `call`/`jmp` memory operand other than `qword ptr [base + disp]`");
                }
            }
        }
        if let Some(g) = gpr(rest) {
            if g.bits != 64 {
                return Err("an indirect `call`/`jmp` through a non-64-bit register");
            }
            if is_call {
                x64::call_r64(st.code, g.reg);
            } else {
                x64::jmp_r64(st.code, g.reg);
            }
            return Ok(());
        }
        return Err("a `call`/`jmp` target the x86-64 `asm!` assembler does not support");
    }

    // `mov`: reg-reg, reg-imm, `r64, qword ptr fs:[0]`, reg-mem load, mem-reg store.
    if is("mov") {
        let (a, b) = two_ops(rest)?;
        if a.contains(&b'[') {
            let src = gpr_32_64(b)?;
            match parse_mem(a)? {
                MemOp::BaseDisp { base, disp, size } => {
                    let bytes = mov_bytes(src.bits, size)
                        .ok_or("a `mov` store whose memory size does not match its source register")?;
                    x64::store_disp(st.code, bytes, src.reg, base, disp);
                    return Ok(());
                }
                MemOp::FsZero => return Err("a store to `fs:[0]` in an x86-64 `asm!` template"),
            }
        }
        let dst = gpr_32_64(a)?;
        if b.contains(&b'[') {
            match parse_mem(b)? {
                MemOp::FsZero => {
                    if dst.bits != 64 {
                        return Err("`mov` from `fs:[0]` into a non-64-bit register in an x86-64 `asm!` template");
                    }
                    x64::mov_fs_zero(st.code, dst.reg);
                    return Ok(());
                }
                MemOp::BaseDisp { base, disp, size } => {
                    let bytes = mov_bytes(dst.bits, size)
                        .ok_or("a `mov` load whose memory size does not match its destination register")?;
                    x64::load_disp(st.code, bytes, dst.reg, base, disp);
                    return Ok(());
                }
            }
        }
        if let Some(imm) = parse_int(b).map_err(NumberError::why)? {
            x64::mov_imm_exact(st.code, dst.bits == 64, dst.reg, imm)?;
            return Ok(());
        }
        let src = gpr_32_64(b)?;
        if dst.bits != src.bits {
            return Err("an x86-64 `asm!` `mov` of registers of two widths");
        }
        x64::mov_rr(st.code, dst.bits == 64, dst.reg, src.reg);
        return Ok(());
    }

    // `xchg r, r` (64 or 32).
    if is("xchg") {
        let (a, b) = two_ops(rest)?;
        let (a, b) = (gpr_32_64(a)?, gpr_32_64(b)?);
        if a.bits != b.bits {
            return Err("an x86-64 `asm!` `xchg` of registers of two widths");
        }
        x64::xchg_rr(st.code, a.bits == 64, a.reg, b.reg);
        return Ok(());
    }

    // `test r, r` (64 or 32).
    if is("test") {
        let (a, b) = two_ops(rest)?;
        let (a, b) = (gpr_32_64(a)?, gpr_32_64(b)?);
        if a.bits != b.bits {
            return Err("an x86-64 `asm!` `test` of registers of two widths");
        }
        x64::test_rr(st.code, a.bits == 64, a.reg, b.reg);
        return Ok(());
    }

    // `lea r64/r32, [base + disp]`.
    if is("lea") {
        let (a, b) = two_ops(rest)?;
        let dst = gpr_32_64(a)?;
        match parse_mem(b)? {
            MemOp::BaseDisp { base, disp, size: None } => {
                x64::lea_base_disp(st.code, dst.bits == 64, dst.reg, base, disp);
                return Ok(());
            }
            MemOp::FsZero | MemOp::BaseDisp { size: Some(_), .. } => {
                return Err("a `lea` source operand other than `[base (+|-) disp]` in an x86-64 `asm!` template");
            }
        }
    }

    // ALU `add`, `or`, `and`, `sub`, `xor`, `cmp`: `r, r` or `r, imm32`.
    if let Some((rr_opc, ri_ext)) = alu_op(mnemonic) {
        let (a, b) = two_ops(rest)?;
        let dst = gpr_32_64(a)?;
        if let Some(imm) = parse_int(b).map_err(NumberError::why)? {
            // Only a 64-bit destination sign-extends the imm32 field.
            let imm32 = if let Ok(value) = i32::try_from(imm) {
                value
            } else if dst.bits == 32 {
                let Ok(value) = u32::try_from(imm) else {
                    return Err("an x86-64 `asm!` ALU immediate outside signed or unsigned 32-bit range");
                };
                value.cast_signed()
            } else {
                return Err("an x86-64 `asm!` ALU immediate outside i32 range");
            };
            x64::alu_ri(st.code, dst.bits == 64, ri_ext, dst.reg, imm32);
            return Ok(());
        }
        let src = gpr_32_64(b)?;
        if dst.bits != src.bits {
            return Err("an x86-64 `asm!` ALU instruction of registers of two widths");
        }
        x64::alu_rr(st.code, dst.bits == 64, rr_opc, dst.reg, src.reg);
        return Ok(());
    }

    let fp_control = if is("stmxcsr") {
        Some((FpControlMem::StoreMxcsr, MemSize::Dword))
    } else if is("ldmxcsr") {
        Some((FpControlMem::LoadMxcsr, MemSize::Dword))
    } else if is("fnstcw") {
        Some((FpControlMem::StoreX87Control, MemSize::Word))
    } else if is("fldcw") {
        Some((FpControlMem::LoadX87Control, MemSize::Word))
    } else {
        None
    };
    if let Some((op, width)) = fp_control {
        let MemOp::BaseDisp { base, disp, size } = parse_mem(rest)? else {
            return Err(
                "a floating-point control operand other than `[base (+|-) disp]` in an x86-64 `asm!` template",
            );
        };
        if size.is_some_and(|size| size != width) {
            return Err(
                "a floating-point control operand of the wrong memory width in an x86-64 `asm!` template",
            );
        }
        x64::fp_control_mem(st.code, op, base, disp);
        return Ok(());
    }

    // 128-bit XMM unaligned load/store: `movups` / `movdqu`.
    if is("movups") || is("movdqu") {
        let is_ups = is("movups");
        let (a, b) = two_ops(rest)?;
        if a.contains(&b'[') {
            let src = xmm(b).ok_or("a `movups`/`movdqu` store source that is not an `xmm0`..`xmm15` register")?;
            match parse_mem(a)? {
                MemOp::BaseDisp { base, disp, size: None | Some(MemSize::Xmmword) } => {
                    if is_ups {
                        x64::movups_store(st.code, src, base, disp);
                    } else {
                        x64::movdqu_store(st.code, src, base, disp);
                    }
                    return Ok(());
                }
                MemOp::FsZero | MemOp::BaseDisp { size: Some(MemSize::Word | MemSize::Dword | MemSize::Qword), .. } => {
                    return Err("a `movups`/`movdqu` store memory operand other than `[xmmword ptr] [base + disp]`");
                }
            }
        }
        let dst = xmm(a).ok_or("a `movups`/`movdqu` load destination that is not an `xmm0`..`xmm15` register")?;
        match parse_mem(b)? {
            MemOp::BaseDisp { base, disp, size: None | Some(MemSize::Xmmword) } => {
                if is_ups {
                    x64::movups_load(st.code, dst, base, disp);
                } else {
                    x64::movdqu_load(st.code, dst, base, disp);
                }
                return Ok(());
            }
            MemOp::FsZero | MemOp::BaseDisp { size: Some(MemSize::Word | MemSize::Dword | MemSize::Qword), .. } => {
                return Err("a `movups`/`movdqu` load memory operand other than `[xmmword ptr] [base + disp]`");
            }
        }
    }

    Err("an x86-64 `asm!` mnemonic the assembler has not")
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_err, must_ok};
    use blaze_own::cap;
    use crate::ScratchVecGuard;

    use super::{SymSite, assemble, scratch_vec};

    fn bytes(text: &str) -> Result<ScratchVecGuard<'static, u8>, &'static str> {
        let (code, _syms) = bytes_with_syms(text, false)?;
        Ok(code)
    }

    fn bytes_with_syms(
        text: &str, got_mode: bool,
    ) -> Result<(ScratchVecGuard<'static, u8>, ScratchVecGuard<'static, SymSite>), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut code = with alloc = alloc { scratch_vec(cap::Vec::new()) };
        let mut syms = with alloc = alloc { scratch_vec(cap::Vec::new()) };
        with alloc = alloc { assemble(text.as_bytes(), got_mode, &mut (&mut code.0, alloc), &mut syms.0) }?;
        Ok((code, syms))
    }

    #[test]
    fn numeric_errors_do_not_turn_into_register_or_target_misses() {
        assert!(must_err(bytes("mov rax, 0xz")).contains("invalid digit"));
        assert!(must_err(bytes("add eax, 0x")).contains("missing"));
        assert!(must_err(bytes("jmp 4294967296f")).contains("overflow"));
        assert!(must_err(bytes("call $sym4294967296")).contains("overflow"));
        assert!(must_err(bytes("mov rax, 0x80000000000000000000000000000000")).contains("i128"));
        assert_eq!(must_ok(super::parse_int(b"-0x80000000000000000000000000000000")), Some(i128::MIN));
    }

    /// The bytes LLVM's assembler gives (`llvm-mc -x86-asm-syntax=intel`).
    #[test]
    fn assembles_the_cpuid_template_and_its_forms() {
        assert_eq!(must_ok(bytes("mov rsi, rbx\ncpuid\nxchg rsi, rbx")).as_slice(), &[0x48, 0x89, 0xde, 0x0f, 0xa2, 0x48, 0x87, 0xde]);
        assert_eq!(must_ok(bytes("mov r9, r12 ; MOV EAX, R10D")).as_slice(), &[0x4d, 0x89, 0xe1, 0x44, 0x89, 0xd0]);
        assert_eq!(must_ok(bytes("xchg ecx, edx")).as_slice(), &[0x87, 0xd1]);
        assert_eq!(must_ok(bytes("  # only a comment\n/* a\nblock */ // and a line\n")).as_slice(), &[]);
        assert_eq!(must_ok(bytes("cpuid /* x */ # y")).as_slice(), &[0x0f, 0xa2]);
        assert_eq!(must_ok(bytes("syscall\nmov rdx, rbp\nmov r8, rsp")).as_slice(), &[0x0f, 0x05, 0x48, 0x89, 0xea, 0x49, 0x89, 0xe0]);
        assert_eq!(must_ok(bytes("rdtsc")).as_slice(), &[0x0f, 0x31]);
        assert_eq!(must_ok(bytes("mov rax, qword ptr fs:[0]")).as_slice(), &[0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]);
    }

    #[test]
    fn alu_immediate_range_depends_on_destination_width() {
        let mask = &[0x81, 0xe0, 0x00, 0x00, 0x00, 0x80];
        assert_eq!(must_ok(bytes("and eax, 0x80000000")).as_slice(), mask);
        assert_eq!(must_ok(bytes("and eax, -2147483648")).as_slice(), mask);
        assert_eq!(must_ok(bytes("and eax, 0xffffffff")).as_slice(), &[0x83, 0xe0, 0xff]);
        assert!(bytes("and eax, 0x100000000").is_err());
        assert!(bytes("and eax, -2147483649").is_err());
        assert_eq!(bytes("and rax, 0x80000000").err(), Some("an x86-64 `asm!` ALU immediate outside i32 range"));
    }

    #[test]
    fn timestamp_and_random_register_encodings() {
        assert_eq!(must_ok(bytes("RDTSCP")).as_slice(), &[0x0f, 0x01, 0xf9]);
        assert_eq!(must_ok(bytes("rdrand eax")).as_slice(), &[0x0f, 0xc7, 0xf0]);
        assert_eq!(must_ok(bytes("rdseed r9")).as_slice(), &[0x49, 0x0f, 0xc7, 0xf9]);
        assert_eq!(must_ok(bytes("rdrand r10w")).as_slice(), &[0x66, 0x41, 0x0f, 0xc7, 0xf2]);
        for invalid in ["rdtscp eax", "rdrand al", "rdseed [rax]", "rdrand ax, bx"] {
            assert!(bytes(invalid).is_err());
        }
    }

    /// Exact machine code for `blaze-sys::linux::vfork::vfork_call` and `signal::restore_rt`.
    #[test]
    fn assembles_vfork_call_and_restore_rt() {
        let vfork = must_ok(bytes(
            "mov rax, r9\n\
             mov r10, rcx\n\
             syscall\n\
             test rax, rax\n\
             jz 2f\n\
             ret\n\
             2:\n\
             xor ebp, ebp\n\
             lea rdi, [rsp + 16]\n\
             call qword ptr [rsp]\n\
             mov edi, eax\n\
             mov eax, 231\n\
             syscall\n\
             ud2",
        ));
        assert_eq!(
            vfork.as_slice(),
            &[
                0x4c, 0x89, 0xc8, // mov rax, r9
                0x49, 0x89, 0xca, // mov r10, rcx
                0x0f, 0x05, // syscall
                0x48, 0x85, 0xc0, // test rax, rax
                0x0f, 0x84, 0x01, 0x00, 0x00, 0x00, // jz +1 (skips `ret`)
                0xc3, // ret
                0x31, 0xed, // xor ebp, ebp
                0x48, 0x8d, 0x7c, 0x24, 0x10, // lea rdi, [rsp + 16]
                0xff, 0x14, 0x24, // call qword ptr [rsp]
                0x89, 0xc7, // mov edi, eax
                0xb8, 0xe7, 0x00, 0x00, 0x00, // mov eax, 231
                0x0f, 0x05, // syscall
                0x0f, 0x0b, // ud2
            ]
        );
        let rt = must_ok(bytes("mov rax, 15\nsyscall"));
        assert_eq!(rt.as_slice(), &[0x48, 0xc7, 0xc0, 0x0f, 0x00, 0x00, 0x00, 0x0f, 0x05]);
    }

    /// Exact machine code for the x86-64 stack switch in `blaze-check::coro`.
    #[test]
    fn assembles_coroutine_stack_switch() {
        let switch = must_ok(bytes(
            "push rbp\n\
             push rbx\n\
             push r12\n\
             push r13\n\
             push r14\n\
             push r15\n\
             sub rsp, 8\n\
             stmxcsr dword ptr [rsp]\n\
             fnstcw word ptr [rsp + 4]\n\
             mov [rdi], rsp\n\
             mov rsp, rsi\n\
             ldmxcsr dword ptr [rsp]\n\
             fldcw word ptr [rsp + 4]\n\
             add rsp, 8\n\
             pop r15\n\
             pop r14\n\
             pop r13\n\
             pop r12\n\
             pop rbx\n\
             pop rbp\n\
             ret",
        ));
        assert_eq!(
            switch.as_slice(),
            &[
                0x55, 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, // push registers
                0x48, 0x83, 0xec, 0x08, // sub rsp, 8
                0x0f, 0xae, 0x1c, 0x24, // stmxcsr [rsp]
                0xd9, 0x7c, 0x24, 0x04, // fnstcw [rsp + 4]
                0x48, 0x89, 0x27, // mov [rdi], rsp
                0x48, 0x89, 0xf4, // mov rsp, rsi
                0x0f, 0xae, 0x14, 0x24, // ldmxcsr [rsp]
                0xd9, 0x6c, 0x24, 0x04, // fldcw [rsp + 4]
                0x48, 0x83, 0xc4, 0x08, // add rsp, 8
                0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0x5d, // pop registers
                0xc3, // ret
            ]
        );
        assert_eq!(must_ok(bytes("fldcw [r12 + 4]")).as_slice(), &[0x41, 0xd9, 0x6c, 0x24, 0x04]);
        assert!(must_err(bytes("ldmxcsr word ptr [rsp]")).contains("wrong memory width"));
        assert!(must_err(bytes("fnstcw dword ptr [rsp]")).contains("wrong memory width"));
    }

    /// Exact machine code for `blaze-launch-rt::arch::resolver` (Unix x86-64) in DirectBl and GotSlot modes.
    #[test]
    fn assembles_launcher_resolver_with_sym() {
        let tpl = "\
            push rdi\npush rsi\npush rdx\npush rcx\npush r8\npush r9\npush rax\npush r10\n\
            sub rsp, 128\n\
            movups xmmword ptr [rsp], xmm0\n\
            movups xmmword ptr [rsp + 16], xmm1\n\
            movups xmmword ptr [rsp + 112], xmm7\n\
            mov rdi, r11\n\
            mov rsi, qword ptr [rsp + 192]\n\
            call $sym0\n\
            mov r11, rax\n\
            movups xmm7, xmmword ptr [rsp + 112]\n\
            movups xmm0, xmmword ptr [rsp]\n\
            add rsp, 128\n\
            pop r10\npop rax\npop r9\npop r8\npop rcx\npop rdx\npop rsi\npop rdi\n\
            add rsp, 8\n\
            jmp qword ptr [r11]";
        let (direct_code, direct_syms) = must_ok(bytes_with_syms(tpl, false));
        assert_eq!(direct_syms.len(), 1);
        assert_eq!(direct_syms.as_slice()[0].sym, 0);
        let d_off = must_ok(usize::try_from(direct_syms.as_slice()[0].disp_at));
        assert_eq!(direct_code.as_slice()[d_off - 1], 0xe8); // `call rel32`
        assert_eq!(&direct_code.as_slice()[direct_code.len() - 3..], &[0x41, 0xff, 0x23]); // `jmp qword ptr [r11]`

        let (got_code, got_syms) = must_ok(bytes_with_syms(tpl, true));
        assert_eq!(got_syms.len(), 1);
        assert_eq!(got_syms.as_slice()[0].sym, 0);
        let g_off = must_ok(usize::try_from(got_syms.as_slice()[0].disp_at));
        assert_eq!(&got_code.as_slice()[g_off - 2..g_off], &[0xff, 0x15]); // `call qword ptr [rip + disp32]`
        assert_eq!(got_code.len(), direct_code.len() + 1);
    }

    #[test]
    fn interleaved_and_repeated_numeric_labels() {
        for (text, opcode) in [
            ("2:nop; jp 2b", 0x8a_u8),
            ("2:nop; jpe 2b", 0x8a),
            ("2:nop; jnp 2b", 0x8b),
            ("2:nop; jpo 2b", 0x8b),
        ] {
            assert_eq!(
                must_ok(bytes(text)).as_slice(),
                &[0x90, 0x0f, opcode, 0xf9, 0xff, 0xff, 0xff],
            );
        }
        assert_eq!(must_ok(bytes("  2 :\t3: 4 :nop  ; jmp 2b")).as_slice(),
            must_ok(bytes("2: nop; jmp 2b")).as_slice());
        let code = must_ok(bytes("jmp 2f; jmp 3f; jmp 2f; 2: jmp 2b; jmp 2f; 3: 2: jmp 2b"));
        assert_eq!(code.len(), 30);
        for (jump, delta) in code.as_slice().chunks_exact(5).zip([10i32, 15, 0, -5, 0, -5]) {
            assert_eq!(jump[0], 0xe9);
            assert_eq!(&jump[1..], &delta.to_le_bytes());
        }
        assert!(must_err(bytes("jmp 2f; jmp 3f; 2: ret")).contains("undefined forward local label"));
    }

    #[test]
    fn refuses_by_name() {
        assert!(must_err(bytes("wbinvd")).contains("mnemonic"));
        assert!(must_err(bytes("mov rax, ecx")).contains("two widths"));
        assert!(must_err(bytes("mov ax, cx")).contains("16- or 8-bit"));
        assert!(must_err(bytes("foo: cpuid")).contains("non-numeric label"));
        assert!(must_err(bytes("jz 9f")).contains("undefined forward local label"));
        assert!(must_err(bytes("jz 9b")).contains("undefined backward local label"));
        assert!(must_err(bytes(".byte 0x90")).contains("directive"));
        assert!(must_err(bytes("cpuid /* open")).contains("unterminated"));
    }
}
