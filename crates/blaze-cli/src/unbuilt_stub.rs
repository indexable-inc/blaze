//! The one home of the trap stub blaze puts in place of a function it could not build: a
//! position-free record (AArch64 `CodeRecord` / `bzcode09`, or SysV AMD64 `TierRecord` /
//! `bzcode10`) that writes its message to stderr (fd 2) and ends the process with
//! [`program::NOT_RUN`] (125). Both the native module walk (native_module_compile.rs) and the
//! export walk (build/walk.rs) make it here, and [`reason`] reads the message back out of a
//! stub's bytes.
//!
//! The message is the user's only account of why their program stopped, so it is kept whole up
//! to [`MOST_MESSAGE`] bytes; a longer one is cut at a char boundary and says so in its own words
//! (`… (cut at N of M bytes)`), never silently.

use core::fmt::{self, Write as _};

use blaze_code::record::{CodeRecord, CodeView, NO_TARGET, OWN_RELRO, RecordError, Site, SiteKind, Space, Symbol, Target};
use blaze_emit::Arch;
use blaze_export::{FormError, TierEmitted, TierReloc, TierRelocKind, encode_record, read_record, seal_x86_64_record};
use blaze_own::{AVec, Alloc, FixedString};

use crate::program;

/// Sealing error returned by [`encode`].
#[derive(Debug)]
pub(crate) enum StubError {
    Arm64(RecordError),
    X86_64(FormError),
    UnsupportedArch(Arch),
}

impl fmt::Display for StubError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Arm64(why) => write!(f, "{why}"),
            Self::X86_64(why) => write!(f, "{why}"),
            Self::UnsupportedArch(arch) => write!(f, "unbuilt stub is unsupported for target arch {arch:?}"),
        }
    }
}

/// The most bytes of a stub's message kept before it is cut (and says so).
pub(crate) const MOST_MESSAGE: usize = 4096;

/// Room for the cut note: ` … (cut at N of M bytes)` with two `u64` counts is 48 bytes.
const CUT_NOTE_ROOM: usize = 64;

// The AArch64 stub loads its message length with `movz w2, #len`, a 16-bit immediate: the longest
// message, its cut note and its closing newline must fit in it.
const _: () = assert!(MOST_MESSAGE + CUT_NOTE_ROOM + 1 <= u16::MAX as usize, "an unbuilt stub's message length must fit `movz w2`'s 16-bit immediate");

/// What [`reason`] says of bytes that are not a stub with a UTF-8 message.
pub(crate) const UNREADABLE: &str = "<unreadable unbuilt stub>";

/// Encodes into `out` the sealed stub record (`bzcode09` on AArch64, `bzcode10` on x86-64) for an
/// unbuilt function whose call prints `message` (kept whole up to [`MOST_MESSAGE`] bytes, see the
/// module docs) and exits [`program::NOT_RUN`]. Transient record building uses `alloc`.
pub(crate) fn encode(arch: Arch, message: &str, alloc: Alloc<'_>, out: &mut AVec<'_, u8>) -> Result<(), StubError> {
    match arch {
        Arch::Arm64 => encode_arm64(message, alloc, out),
        Arch::X86_64 => encode_x86_64(message, alloc, out),
        other => Err(StubError::UnsupportedArch(other)),
    }
}

fn encode_arm64(message: &str, alloc: Alloc<'_>, out: &mut AVec<'_, u8>) -> Result<(), StubError> {
    let mut rec = CodeRecord::new_in(alloc);
    push_message(&mut rec.relro, message);
    let len = u16::try_from(rec.relro.len())
        .map_err(|_| StubError::Arm64(RecordError::TooLarge { what: "unbuilt stub message" }))?;
    let mov_w2_len = 0x5280_0002u32 | (u32::from(len) << 5);
    let mov_w0_exit = 0x5280_0000u32 | (u32::from(program::NOT_RUN) << 5);
    let insts: [u32; 14] = [
        0xA9BF_7BFD, // 0:  stp x29, x30, [sp, #-16]!
        0x9100_03FD, // 4:  mov x29, sp
        0x5280_0040, // 8:  mov w0, #2 (stderr)
        0x9000_0001, // 12: adrp x1, relro
        0x9100_0021, // 16: add x1, x1, #0
        mov_w2_len,  // 20: movz w2, #len
        0x9000_0010, // 24: adrp x16, write
        0xF940_0210, // 28: ldr x16, [x16, #0]
        0xD63F_0200, // 32: blr x16
        mov_w0_exit, // 36: mov w0, #125 (NOT_RUN)
        0x9000_0010, // 40: adrp x16, _exit
        0xF940_0210, // 44: ldr x16, [x16, #0]
        0xD63F_0200, // 48: blr x16
        0xD420_0000, // 52: brk #0
    ];
    for inst in insts {
        rec.code.extend_from_slice(&inst.to_le_bytes());
    }
    let write_idx = rec.outside("write");
    let exit_idx = rec.outside("_exit");
    rec.sites.push(Site { at: 12, kind: SiteKind::Relro, target: NO_TARGET, addend: 0 });
    rec.sites.push(Site { at: 24, kind: SiteKind::Call, target: write_idx, addend: 0 });
    rec.sites.push(Site { at: 40, kind: SiteKind::Call, target: exit_idx, addend: 0 });
    rec.seal().map_err(StubError::Arm64)?.encode(out);
    Ok(())
}

fn encode_x86_64(message: &str, alloc: Alloc<'_>, out: &mut AVec<'_, u8>) -> Result<(), StubError> {
    let mut e = TierEmitted::new_in(alloc);
    push_message(&mut e.relro, message);
    let len_u32 = u32::try_from(e.relro.len())
        .map_err(|_| StubError::Arm64(RecordError::TooLarge { what: "unbuilt stub message" }))?;
    let push_outside = |e: &mut TierEmitted<'_>, name: &str| -> u32 {
        let sym = Symbol::of_name(name);
        let start = u32::try_from(e.text.len()).unwrap_or(0);
        e.text.extend_from_slice(name.as_bytes());
        e.names.push((sym, start, u32::try_from(name.len()).unwrap_or(0)));
        let idx = u32::try_from(e.targets.len()).unwrap_or(0);
        e.targets.push(Target { space: Space::Outside, symbol: sym });
        idx
    };
    let write_idx = push_outside(&mut e, "write");
    let exit_idx = push_outside(&mut e, "_exit");
    // SysV AMD64: push rbp; mov rbp, rsp (16-byte stack align before call);
    // mov edi, 2; lea rsi, [rip + relro]; mov edx, len;
    // call [rip + write@GOTPCREL]; mov edi, NOT_RUN; call [rip + _exit@GOTPCREL]; ud2
    e.code.extend_from_slice(&[0x55, 0x48, 0x89, 0xE5]);
    e.code.extend_from_slice(&[0xBF, 0x02, 0x00, 0x00, 0x00]);
    e.code.extend_from_slice(&[0x48, 0x8D, 0x35]);
    let relro_disp_at = u32::try_from(e.code.len()).unwrap_or(0);
    e.code.extend_from_slice(&0u32.to_le_bytes());
    e.code.push(0xBA);
    e.code.extend_from_slice(&len_u32.to_le_bytes());
    e.code.extend_from_slice(&[0xFF, 0x15]);
    let write_disp_at = u32::try_from(e.code.len()).unwrap_or(0);
    e.code.extend_from_slice(&0u32.to_le_bytes());
    e.code.push(0xBF);
    e.code.extend_from_slice(&u32::from(program::NOT_RUN).to_le_bytes());
    e.code.extend_from_slice(&[0xFF, 0x15]);
    let exit_disp_at = u32::try_from(e.code.len()).unwrap_or(0);
    e.code.extend_from_slice(&0u32.to_le_bytes());
    e.code.extend_from_slice(&[0x0F, 0x0B]);
    e.relocs.push(TierReloc { at: relro_disp_at, in_relro: false, kind: TierRelocKind::Pc32, target: OWN_RELRO, addend: -4 });
    e.relocs.push(TierReloc { at: write_disp_at, in_relro: false, kind: TierRelocKind::GotPc32, target: write_idx, addend: -4 });
    e.relocs.push(TierReloc { at: exit_disp_at, in_relro: false, kind: TierRelocKind::GotPc32, target: exit_idx, addend: -4 });
    let sealed = seal_x86_64_record(e).map_err(StubError::X86_64)?;
    encode_record(&sealed, out);
    Ok(())
}

/// The trimmed message a stub's bytes carry (supporting both AArch64 `bzcode09` and x86-64
/// `bzcode10` records), or [`UNREADABLE`].
pub(crate) fn reason(bytes: &[u8]) -> &str {
    let relro = if let Ok(v) = CodeView::read(bytes) {
        v.relro()
    } else if let Ok(v) = read_record(bytes) {
        v.relro()
    } else {
        return UNREADABLE;
    };
    core::str::from_utf8(relro)
        .ok()
        .map(str::trim_end)
        .filter(|s| !s.is_empty())
        .unwrap_or(UNREADABLE)
}

/// `message` (cut to [`MOST_MESSAGE`] at a char boundary, with a note saying so) and a closing
/// newline, onto `relro`.
fn push_message(relro: &mut AVec<'_, u8>, message: &str) {
    let mut kept = message.len().min(MOST_MESSAGE);
    while kept > 0 && !message.is_char_boundary(kept) {
        kept -= 1;
    }
    let head = message.get(..kept).unwrap_or("");
    relro.extend_from_slice(head.as_bytes());
    if kept < message.len() {
        let mut note: FixedString<CUT_NOTE_ROOM> = FixedString::new();
        // Fits: the note is at most 48 bytes (see `CUT_NOTE_ROOM`).
        let _ = write!(note, " … (cut at {kept} of {} bytes)", message.len());
        relro.extend_from_slice(note.as_bytes());
    }
    if relro.last() != Some(&b'\n') {
        relro.push(b'\n');
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stub_reason(arch: Arch, message: &str) -> std::string::String {
        let heap = blaze_own::testing::heap();
        let mut out = blaze_own::Vec::new_in(heap.alloc());
        encode(arch, message, heap.alloc(), &mut out).expect("stub record");
        match arch {
            Arch::Arm64 => {
                let view = CodeView::read(out.as_slice()).expect("decode AArch64 stub CodeView");
                assert_eq!(view.code().len(), 14 * 4);
            }
            Arch::X86_64 => {
                let view = read_record(out.as_slice()).expect("decode x86-64 stub RecordView");
                assert!(view.is_x86_64(), "x86-64 stub must carry FLAG_X86_64");
                assert!(!view.code().is_empty());
            }
            other => panic!("unexpected stub arch in test: {other:?}"),
        }
        std::string::String::from(reason(out.as_slice()))
    }

    /// A message past the old caps (256 and 512 bytes) survives whole on both architectures: the
    /// whole why of an unbuilt function reaches the user (issue #3043).
    #[test]
    fn a_long_message_survives_whole() {
        let mut message = std::string::String::from("blaze native module: called unbuilt function: ");
        while message.len() < 3000 {
            message.push_str("the head of `variadics_please::AllTuplesParsed` could not be frozen; ");
        }
        message.push_str("END");
        assert!(message.len() > 512);
        for arch in [Arch::Arm64, Arch::X86_64] {
            assert_eq!(stub_reason(arch, &message), message.trim_end());
        }
    }

    /// A message past [`MOST_MESSAGE`] is cut at a char boundary and says where, never silently.
    #[test]
    fn a_message_past_the_most_says_it_was_cut() {
        // `a` then 2-byte chars: every char starts at an odd offset, so byte MOST_MESSAGE (even)
        // is inside one and the cut steps back a byte.
        let message = std::format!("a{}", "é".repeat(MOST_MESSAGE));
        let kept = MOST_MESSAGE - 1;
        let note = std::format!(" … (cut at {kept} of {} bytes)", message.len());
        for arch in [Arch::Arm64, Arch::X86_64] {
            let said = stub_reason(arch, &message);
            assert!(said.ends_with(&note), "{arch:?}: {said:?}");
            assert_eq!(said.len(), kept + note.len());
            assert_eq!(said.get(..kept), message.get(..kept));
        }
    }

    #[test]
    fn reason_of_bytes_that_are_no_stub_is_unreadable() {
        assert_eq!(reason(&[]), UNREADABLE);
    }
}
