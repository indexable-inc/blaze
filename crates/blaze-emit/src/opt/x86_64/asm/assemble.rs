//! The x86-64 `asm!` template reader: the template's text, its placeholders already rendered as
//! register names (asm.rs), read as Rust's x86 `asm!` reads it, Intel syntax without `%`
//! prefixes (LLVM's `.intel_syntax noprefix`), and each statement assembled.
//!
//! Comments (LLVM's X86 MCAsmInfo comment string `#`, and its AsmLexer's `//` and `/* .. */`):
//! `#` and `//` run to the end of the line; `/* .. */` anywhere, also across lines, an
//! unterminated one refused. Statements end at a newline (the Reference: several template
//! strings are joined with `\n`) or at `;`, the separator. A statement left blank once its
//! comments are gone assembles to nothing.
//!
//! The instructions are the ones the `asm!` std and core reach on x86-64 Linux use (stdarch's
//! `__cpuid_count`: `mov r64, rbx`, `cpuid`, `xchg r64, rbx`), and blaze-sys's (its raw
//! `syscall`, its backtrace's `mov r64, rbp` / `mov r64, rsp`):
//! - `cpuid`, `syscall`;
//! - `mov` and `xchg` of two general registers of one width, 64 or 32 bits.
//!
//! Anything else (another mnemonic, a directive, a label, a memory or immediate operand, a
//! 16- or 8-bit register) is refused by name, never guessed.

use blaze_own::{Alloc, Vec};

use super::super::super::enc_x64::{self as x64, XReg};

/// The most bytes one statement holds once its comments are gone.
const STATEMENT_MOST: usize = 256;

/// A general register named in a statement: its number and width in bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Gpr {
    pub(super) reg: XReg,
    pub(super) bits: u32,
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
    let row = NAMES.get(usize::from(reg))?;
    match bits {
        64 => Some(row[0]),
        32 => Some(row[1]),
        16 => Some(row[2]),
        8 => Some(row[3]),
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
        Some(Gpr { reg: XReg::try_from(n).ok()?, bits: [64, 32, 16, 8][width] })
    })
}

/// Assembles template `text` (placeholders rendered) onto `code`.
pub(super) fn assemble(text: &[u8], code: &mut Vec<u8, Alloc<'_>>) -> Result<(), &'static str> {
    let mut stmt = [0u8; STATEMENT_MOST];
    let mut len = 0usize;
    let mut i = 0usize;
    while i < text.len() {
        let byte = text[i];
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
                while i < text.len() && text[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            (b'\n' | b';', _) => {
                statement(&stmt[..len], code)?;
                len = 0;
            }
            _ => push(&mut stmt, &mut len, byte)?,
        }
        i += 1;
    }
    statement(&stmt[..len], code)
}

fn push(stmt: &mut [u8; STATEMENT_MOST], len: &mut usize, byte: u8) -> Result<(), &'static str> {
    let slot = stmt.get_mut(*len).ok_or("an x86-64 `asm!` statement of more than 256 bytes")?;
    *slot = byte;
    *len += 1;
    Ok(())
}

/// One statement, its comments gone.
fn statement(stmt: &[u8], code: &mut Vec<u8, Alloc<'_>>) -> Result<(), &'static str> {
    let stmt = stmt.trim_ascii();
    if stmt.is_empty() {
        return Ok(());
    }
    if stmt.first() == Some(&b'.') {
        return Err("an assembler directive in an x86-64 `asm!` template");
    }
    let split = stmt.iter().position(u8::is_ascii_whitespace).unwrap_or(stmt.len());
    let (mnemonic, rest) = stmt.split_at(split);
    if mnemonic.last() == Some(&b':') || rest.trim_ascii_start().first() == Some(&b':') {
        return Err("a label in an x86-64 `asm!` template");
    }
    let rest = rest.trim_ascii();
    let is = |name: &str| mnemonic.eq_ignore_ascii_case(name.as_bytes());
    if is("cpuid") || is("syscall") {
        if !rest.is_empty() {
            return Err("`cpuid` or `syscall` with an operand in an x86-64 `asm!` template");
        }
        match is("cpuid") {
            true => x64::cpuid(code),
            false => x64::syscall(code),
        }
        return Ok(());
    }
    if is("mov") || is("xchg") {
        let (a, b) = two_gprs(rest)?;
        let w64 = a.bits == 64;
        match is("mov") {
            true => x64::mov_rr(code, w64, a.reg, b.reg),
            false => x64::xchg_rr(code, w64, a.reg, b.reg),
        }
        return Ok(());
    }
    Err("an x86-64 `asm!` mnemonic the assembler has not (it takes `mov` and `xchg` of two general registers, `cpuid` and `syscall`)")
}

/// The two register operands `a, b` of one width (64 or 32 bits).
fn two_gprs(rest: &[u8]) -> Result<(Gpr, Gpr), &'static str> {
    if rest.contains(&b'[') {
        return Err("a memory operand in an x86-64 `asm!` template (the assembler takes register operands only)");
    }
    let mut parts = rest.split(|&b| b == b',');
    let (Some(a), Some(b), None) = (parts.next(), parts.next(), parts.next()) else {
        return Err("an x86-64 `asm!` `mov`/`xchg` of other than two operands");
    };
    let operand = |token: &[u8]| -> Result<Gpr, &'static str> {
        let token = token.trim_ascii();
        match gpr(token) {
            Some(g) if g.bits == 64 || g.bits == 32 => Ok(g),
            Some(_) => Err("a 16- or 8-bit register in an x86-64 `asm!` template (the assembler takes 64- and 32-bit ones)"),
            None if token.first().is_some_and(|c| c.is_ascii_digit() || *c == b'-') => {
                Err("an immediate operand in an x86-64 `asm!` template (the assembler takes register operands only)")
            }
            None => Err("an x86-64 `asm!` operand that is no general register"),
        }
    };
    let (a, b) = (operand(a)?, operand(b)?);
    if a.bits != b.bits {
        return Err("an x86-64 `asm!` `mov`/`xchg` of registers of two widths");
    }
    Ok((a, b))
}

#[cfg(test)]
mod tests {
    use blaze_own::{AVec, Vec};

    use super::assemble;

    fn bytes(text: &str) -> Result<AVec<'static, u8>, &'static str> {
        let mut code: AVec<'static, u8> = Vec::new_in(blaze_own::testing::heap().alloc());
        assemble(text.as_bytes(), &mut code)?;
        Ok(code)
    }

    /// The bytes LLVM's assembler gives (`llvm-mc -x86-asm-syntax=intel`).
    #[test]
    fn assembles_the_cpuid_template_and_its_forms() {
        assert_eq!(bytes("mov rsi, rbx\ncpuid\nxchg rsi, rbx").unwrap().as_slice(), &[0x48, 0x89, 0xde, 0x0f, 0xa2, 0x48, 0x87, 0xde]);
        assert_eq!(bytes("mov r9, r12 ; MOV EAX, R10D").unwrap().as_slice(), &[0x4d, 0x89, 0xe1, 0x44, 0x89, 0xd0]);
        assert_eq!(bytes("xchg ecx, edx").unwrap().as_slice(), &[0x87, 0xd1]);
        assert_eq!(bytes("  # only a comment\n/* a\nblock */ // and a line\n").unwrap().as_slice(), &[]);
        assert_eq!(bytes("cpuid /* x */ # y").unwrap().as_slice(), &[0x0f, 0xa2]);
        assert_eq!(bytes("syscall\nmov rdx, rbp\nmov r8, rsp").unwrap().as_slice(), &[0x0f, 0x05, 0x48, 0x89, 0xea, 0x49, 0x89, 0xe0]);
    }

    #[test]
    fn refuses_by_name() {
        assert!(bytes("rdtsc").unwrap_err().contains("mnemonic"));
        assert!(bytes("mov rax, [rbx]").unwrap_err().contains("memory operand"));
        assert!(bytes("mov rax, 1").unwrap_err().contains("immediate"));
        assert!(bytes("mov rax, ecx").unwrap_err().contains("two widths"));
        assert!(bytes("mov ax, cx").unwrap_err().contains("16- or 8-bit"));
        assert!(bytes("1: cpuid").unwrap_err().contains("label"));
        assert!(bytes(".byte 0x90").unwrap_err().contains("directive"));
        assert!(bytes("cpuid /* open").unwrap_err().contains("unterminated"));
    }
}
