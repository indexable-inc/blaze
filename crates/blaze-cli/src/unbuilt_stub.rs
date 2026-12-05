//! The one home of the trap stub blaze puts in place of a function it could not build: a
//! position-free AArch64 `CodeRecord` that writes its message to stderr (fd 2) and ends the
//! process with [`program::NOT_RUN`] (125). Both the native module walk
//! (native_module_compile.rs) and the export walk (build/walk.rs) make it here, and
//! [`reason`] reads the message back out of a stub's bytes.
//!
//! The message is the user's only account of why their program stopped, so it is kept whole up
//! to [`MOST_MESSAGE`] bytes; a longer one is cut at a char boundary and says so in its own words
//! (`… (cut at N of M bytes)`), never silently.

use core::fmt::Write as _;

use blaze_code::record::{CodeRecord, CodeView, NO_TARGET, RecordError, Site, SiteKind};
use blaze_own::{AVec, Alloc, FixedString};

use crate::program;

/// The most bytes of a stub's message kept before it is cut (and says so).
pub(crate) const MOST_MESSAGE: usize = 4096;

/// Room for the cut note: ` … (cut at N of M bytes)` with two `u64` counts is 48 bytes.
const CUT_NOTE_ROOM: usize = 64;

// The stub loads its message length with `movz w2, #len`, a 16-bit immediate: the longest
// message, its cut note and its closing newline must fit in it.
const _: () = assert!(MOST_MESSAGE + CUT_NOTE_ROOM + 1 <= u16::MAX as usize, "an unbuilt stub's message length must fit `movz w2`'s 16-bit immediate");

/// What [`reason`] says of bytes that are not a stub with a UTF-8 message.
pub(crate) const UNREADABLE: &str = "<unreadable unbuilt stub>";

/// Encodes into `out` the sealed stub `CodeRecord` for an unbuilt function whose call prints
/// `message` (kept whole up to [`MOST_MESSAGE`] bytes, see the module docs) and exits
/// [`program::NOT_RUN`]. Transient record building uses `alloc`.
pub(crate) fn encode(message: &str, alloc: Alloc<'_>, out: &mut AVec<'_, u8>) -> Result<(), RecordError> {
    let mut rec = CodeRecord::new_in(alloc);
    push_message(&mut rec.relro, message);
    let len = u16::try_from(rec.relro.len()).map_err(|_| RecordError::TooLarge { what: "unbuilt stub message" })?;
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
    rec.seal()?.encode(out);
    Ok(())
}

/// The trimmed message a stub's bytes carry, or [`UNREADABLE`].
pub(crate) fn reason(bytes: &[u8]) -> &str {
    CodeView::read(bytes)
        .ok()
        .and_then(|v| core::str::from_utf8(v.relro()).ok())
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

    fn stub_reason(message: &str) -> std::string::String {
        let heap = blaze_own::testing::heap();
        let mut out = blaze_own::Vec::new_in(heap.alloc());
        encode(message, heap.alloc(), &mut out).expect("stub record");
        let view = CodeView::read(out.as_slice()).expect("decode stub CodeView");
        assert_eq!(view.code().len(), 14 * 4);
        std::string::String::from(reason(out.as_slice()))
    }

    /// A message past the old caps (256 and 512 bytes) survives whole: the whole why of an
    /// unbuilt function reaches the user (issue #3043).
    #[test]
    fn a_long_message_survives_whole() {
        let mut message = std::string::String::from("blaze native module: called unbuilt function: ");
        while message.len() < 3000 {
            message.push_str("the head of `variadics_please::AllTuplesParsed` could not be frozen; ");
        }
        message.push_str("END");
        assert!(message.len() > 512);
        assert_eq!(stub_reason(&message), message.trim_end());
    }

    /// A message past [`MOST_MESSAGE`] is cut at a char boundary and says where, never silently.
    #[test]
    fn a_message_past_the_most_says_it_was_cut() {
        // `a` then 2-byte chars: every char starts at an odd offset, so byte MOST_MESSAGE (even)
        // is inside one and the cut steps back a byte.
        let message = std::format!("a{}", "é".repeat(MOST_MESSAGE));
        let said = stub_reason(&message);
        let kept = MOST_MESSAGE - 1;
        let note = std::format!(" … (cut at {kept} of {} bytes)", message.len());
        assert!(said.ends_with(&note), "{said:?}");
        assert_eq!(said.len(), kept + note.len());
        assert_eq!(said.get(..kept), message.get(..kept));
    }

    #[test]
    fn reason_of_bytes_that_are_no_stub_is_unreadable() {
        assert_eq!(reason(&[]), UNREADABLE);
    }
}
