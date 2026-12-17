//! The one home of the trap stub blaze puts in place of a function it could not build: a
//! position-free record (AArch64 `CodeRecord` / `bzcode09`, or SysV AMD64 `TierRecord` /
//! `bzcode10`) that writes its message to stderr (fd 2) and ends the process with
//! [`NOT_RUN`] (125). Both the native module walk (native_module_compile.rs) and the
//! export walk (build/walk.rs) make it here, and [`reason`] reads the message back out of a
//! stub's bytes.
//!
//! The message is the user's only account of why their program stopped, so it is kept whole up
//! to [`MOST_MESSAGE`] bytes; a longer one is cut at a char boundary and says so in its own words
//! (`… (cut at N of M bytes)`), never silently.

use core::fmt::{self, Write as _};

use blaze_code::record::OWN_RELRO;
use blaze_own::{Alloc, FixedString};
use blaze_tier::Arch;
use blaze_tier::record::{Emitted, FormError, Reloc, RelocKind, Sealed, read as read_record, seal, seal_x86_64};

/// Exit status when a function could not be built, matching the CLI’s `program::NOT_RUN`.
pub const NOT_RUN: u8 = 125;

/// Sealing error returned by [`record`].
#[derive(Debug)]
pub enum StubError {
    Form(FormError),
    MessageLength { len: usize, why: core::num::TryFromIntError },
    CutNote(fmt::Error),
    UnsupportedArch(Arch),
}

impl fmt::Display for StubError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Form(why) => write!(f, "{why}"),
            Self::MessageLength { len, why } => write!(f, "unbuilt stub message of {len} bytes: {why}"),
            Self::CutNote(why) => write!(f, "formatting the unbuilt stub truncation note: {why}"),
            Self::UnsupportedArch(arch) => write!(f, "unbuilt stub is unsupported for target arch {arch:?}"),
        }
    }
}

/// The most bytes of a stub's message kept before it is cut (and says so).
pub const MOST_MESSAGE: usize = 4096;

/// Room for the cut note: ` … (cut at N of M bytes)` with two `u64` counts is 48 bytes.
const CUT_NOTE_ROOM: usize = 64;

// The AArch64 stub loads its message length with `movz w2, #len`, a 16-bit immediate: the longest
// message, its cut note and its closing newline must fit in it.
const _: () = assert!(MOST_MESSAGE + CUT_NOTE_ROOM + 1 < 1 << 16, "an unbuilt stub's message length must fit `movz w2`'s 16-bit immediate");

/// What [`reason`] says of bytes that are not a stub with a UTF-8 message.
pub const UNREADABLE: &str = "<unreadable unbuilt stub>";

/// Builds the sealed `bzcode10` stub record (AArch64 or SysV AMD64) for an
/// unbuilt function whose call prints `message` (kept whole up to [`MOST_MESSAGE`] bytes, see the
/// module docs) and exits [`NOT_RUN`]. Transient record building uses `alloc`.
pub fn record<'a>(arch: Arch, message: &str) -> Result<Sealed<'a>, StubError> using alloc: Alloc<'a> {
    match arch {
        Arch::Arm64 => encode_arm64(message),
        Arch::X86_64 => encode_x86_64(message),
        Arch::Nvptx64 | Arch::Amdgpu => Err(StubError::UnsupportedArch(arch)),
    }
}

fn encode_arm64<'a>(message: &str) -> Result<Sealed<'a>, StubError> using alloc: Alloc<'a> {
    let mut rec = Emitted::new_in(alloc);
    push_message(&mut rec, message)?;
    let len = u16::try_from(rec.relro.len())
        .map_err(|why| StubError::MessageLength { len: rec.relro.len(), why })?;
    let mov_w2_len = 0x5280_0002u32 | (u32::from(len) << 5);
    let mov_w0_exit = 0x5280_0000u32 | (u32::from(NOT_RUN) << 5);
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
    rec.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::Page21, target: OWN_RELRO, addend: 0 });
    rec.relocs.push(Reloc { at: 16, in_relro: false, kind: RelocKind::PageOff12 { scale: 0 }, target: OWN_RELRO, addend: 0 });
    rec.relocs.push(Reloc { at: 24, in_relro: false, kind: RelocKind::GotPage21, target: write_idx, addend: 0 });
    rec.relocs.push(Reloc { at: 28, in_relro: false, kind: RelocKind::GotPageOff12, target: write_idx, addend: 0 });
    rec.relocs.push(Reloc { at: 40, in_relro: false, kind: RelocKind::GotPage21, target: exit_idx, addend: 0 });
    rec.relocs.push(Reloc { at: 44, in_relro: false, kind: RelocKind::GotPageOff12, target: exit_idx, addend: 0 });
    seal(rec).map_err(StubError::Form)
}

fn encode_x86_64<'a>(message: &str) -> Result<Sealed<'a>, StubError> using alloc: Alloc<'a> {
    let mut e = Emitted::new_in(alloc);
    e.is_x86_64 = true;
    push_message(&mut e, message)?;
    let len_u32 = u32::try_from(e.relro.len())
        .map_err(|why| StubError::MessageLength { len: e.relro.len(), why })?;
    let write_idx = e.outside("write");
    let exit_idx = e.outside("_exit");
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
    e.code.extend_from_slice(&u32::from(NOT_RUN).to_le_bytes());
    e.code.extend_from_slice(&[0xFF, 0x15]);
    let exit_disp_at = u32::try_from(e.code.len()).unwrap_or(0);
    e.code.extend_from_slice(&0u32.to_le_bytes());
    e.code.extend_from_slice(&[0x0F, 0x0B]);
    e.relocs.push(Reloc { at: relro_disp_at, in_relro: false, kind: RelocKind::Pc32, target: OWN_RELRO, addend: -4 });
    e.relocs.push(Reloc { at: write_disp_at, in_relro: false, kind: RelocKind::GotPc32, target: write_idx, addend: -4 });
    e.relocs.push(Reloc { at: exit_disp_at, in_relro: false, kind: RelocKind::GotPc32, target: exit_idx, addend: -4 });
    seal_x86_64(e).map_err(StubError::Form)
}

/// Failure to decode a stub record or its message.
#[derive(Debug)]
pub enum ReadStubError {
    Record(FormError),
    Utf8(core::str::Utf8Error),
}

/// Read the stub's message without trailing whitespace, preserving decoding errors.
pub fn read_reason(bytes: &[u8]) -> Result<&str, ReadStubError> {
    let view = read_record(bytes).map_err(ReadStubError::Record)?;
    let message = core::str::from_utf8(view.relro()).map_err(ReadStubError::Utf8)?;
    Ok(message.trim_end())
}

/// The trimmed message a stub's `bzcode10` bytes carry, or [`UNREADABLE`] for an empty or invalid message.
pub fn reason(bytes: &[u8]) -> &str {
    match read_reason(bytes) {
        Ok("") | Err(_) => UNREADABLE,
        Ok(message) => message,
    }
}

/// `message` (cut to [`MOST_MESSAGE`] at a char boundary, with a note saying so) and a closing
/// newline, onto `relro`.
fn push_message(record: &mut Emitted<'_>, message: &str) -> Result<(), StubError> using alloc: Alloc<'_> {
    let relro = &mut record.relro;
    let head = bstd::safety::truncate_utf8(message, MOST_MESSAGE);
    let kept = head.len();
    relro.extend_from_slice(head.as_bytes());
    if kept < message.len() {
        let mut note: FixedString<CUT_NOTE_ROOM> = FixedString::new();
        // Fits: the note is at most 48 bytes (see `CUT_NOTE_ROOM`).
        write!(note, " … (cut at {kept} of {} bytes)", message.len()).map_err(StubError::CutNote)?;
        relro.extend_from_slice(note.as_bytes());
    }
    if relro.last() != Some(&b'\n') {
        relro.push(b'\n');
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Arch, MOST_MESSAGE, ReadStubError, UNREADABLE, read_reason, read_record, reason, record};

    fn stub_reason(arch: Arch, message: &str) -> std::string::String {
        let heap = blaze_own::testing::heap();
        let mut out = blaze_own::Vec::new_in(heap.alloc());
        let sealed = with alloc = heap.alloc() { record(arch, message) }.unwrap_or_else(|e| panic!("stub record: {e:?}"));
        blaze_tier::record::encode(&sealed, &mut out);
        let view = read_record(out.as_slice()).unwrap_or_else(|e| panic!("decode stub RecordView: {e:?}"));
        match arch {
            Arch::Arm64 => {
                assert!(!view.is_x86_64());
                assert_eq!(view.code().len(), 14 * 4);
            }
            Arch::X86_64 => {
                assert!(view.is_x86_64(), "x86-64 stub must carry FLAG_X86_64");
                assert!(!view.code().is_empty());
            }
            Arch::Nvptx64 | Arch::Amdgpu => panic!("unexpected stub arch in test: {arch:?}"),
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
        assert!(matches!(read_reason(&[]), Err(ReadStubError::Record(_))));
        assert_eq!(reason(&[]), UNREADABLE);
        assert_eq!(stub_reason(Arch::Arm64, " \n"), UNREADABLE);
    }
}
