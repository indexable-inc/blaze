//! A placed function's unwind entry as bytes: its record's call frame information
//! ([`Unwind`]) made a CIE and an FDE at the function's address, as `.eh_frame` has them.
//!
//! Every address in it is absolute (`DW_EH_PE_absptr`): the function, its language-specific
//! data area and its personality routine, which is the routine's entry thunk. So the bytes
//! may lie anywhere, and where each address is in them is told ([`Entry`]): an image of
//! placed code ([`crate::image`]) holds the entry with the addresses of one process and says
//! which words to move for another.
//!
//! Nothing here knows an unwinder: the driver tells the system's of the entry
//! (`blaze-launch-rt`'s `unwind`).

use core::fmt;

use crate::record::Unwind;
use crate::sink::Bytes;

/// Why an unwind entry cannot be written: which part of the record's call frame information
/// the version-1 CIE this module writes cannot hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrameError {
    /// The return address register is past the 255 a version-1 CIE's one byte holds.
    ReturnAddress { register: u16 },
    /// A language-specific data area with no personality routine to read it.
    DataAreaWithoutRoutine,
    /// A length or a CIE offset exceeds the 32-bit entry format.
    EntryTooLong,
    /// The function extends beyond the address space.
    RangeOverflow,
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            FrameError::EntryTooLong => f.write_str("unwind entry exceeds its 32-bit format"),
            FrameError::RangeOverflow => f.write_str("unwind range exceeds the address space"),
            FrameError::ReturnAddress { register } => {
                write!(f, "return address register {register} is past the 255 a version 1 CIE holds")
            }
            FrameError::DataAreaWithoutRoutine => {
                f.write_str("a data area for a personality routine, and no routine")
            }
        }
    }
}

impl core::error::Error for FrameError {}

/// Where the parts of an entry [`entry`] wrote are, as offsets in its bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry {
    /// The FDE: what Apple's unwinder is told of; an ELF unwinder is told of the whole.
    pub fde: usize,
    /// The 8 bytes that hold the function's address.
    pub start: usize,
    /// The 8 bytes that hold the personality routine's address, when the entry has one.
    pub personality: Option<usize>,
    /// The 8 bytes that hold the data area's address, when the entry has one.
    pub lsda: Option<usize>,
}

fn uleb<O: Bytes>(out: &mut O, value: u64) -> Result<(), FrameError> {
    let (bytes, len) = blaze_leb128::encode_u64(value);
    out.extend_from_slice(bytes.get(..len).ok_or(FrameError::EntryTooLong)?);
    Ok(())
}

fn sleb<O: Bytes>(out: &mut O, value: i64) -> Result<(), FrameError> {
    let (bytes, len) = blaze_leb128::encode_i64(value);
    out.extend_from_slice(bytes.get(..len).ok_or(FrameError::EntryTooLong)?);
    Ok(())
}

/// The encoded length excludes its own four bytes, but includes the DW_CFA_nop padding.
fn record_size(header: usize, instructions: usize) -> Result<(usize, u32), FrameError> {
    let size = header.checked_add(instructions)
        .and_then(crate::bundle_archive::padded_len)
        .ok_or(FrameError::EntryTooLong)?;
    let payload = size.checked_sub(4).ok_or(FrameError::EntryTooLong)?;
    let Ok(length) = u32::try_from(payload) else { return Err(FrameError::EntryTooLong) };
    Ok((size, length))
}

/// `DW_EH_PE_absptr`: an address as it is, 8 bytes.
const ABSPTR: u8 = 0x00;

/// [`write_entry`] with its refusal as text.
///
/// Deprecated (D170 C4): call [`write_entry`], whose refusal is a [`FrameError`]. Kept only for
/// its caller blaze-launch-rt unwind.rs:34 (`unwind::entry`, which returns `Result<usize,
/// String>`), until that takes the typed error.
pub fn entry<O: Bytes>(
    unwind: &Unwind<'_>,
    start: u64,
    len: u64,
    personality: Option<u64>,
    lsda: Option<u64>,
    out: &mut O,
) -> Result<Entry, alloc::string::String> {
    use alloc::string::ToString;
    write_entry(unwind, start, len, personality, lsda, out).map_err(|why| why.to_string())
}

/// Clears `out` and writes the entry of a function at `start`, `len` bytes long: a CIE, its
/// FDE, and the zero length that ends a run. `personality` and `lsda` are the addresses of
/// the record's personality routine and data area. Gives where each part is.
pub fn write_entry<O: Bytes>(
    unwind: &Unwind<'_>,
    start: u64,
    len: u64,
    personality: Option<u64>,
    lsda: Option<u64>,
    out: &mut O,
) -> Result<Entry, FrameError> {
    let Ok(return_address) = u8::try_from(unwind.return_address) else {
        return Err(FrameError::ReturnAddress { register: unwind.return_address });
    };
    if lsda.is_some() && personality.is_none() {
        return Err(FrameError::DataAreaWithoutRoutine);
    }
    start.checked_add(len).ok_or(FrameError::RangeOverflow)?;
    out.clear();
    // The CIE: its length (filled below), id 0, version 1.
    out.extend_from_slice(&[0; 8]);
    out.push(1);
    out.extend_from_slice(if personality.is_some() { b"zPLR\0" } else { b"zR\0" });
    uleb(out, u64::from(unwind.code_align))?;
    sleb(out, i64::from(unwind.data_align))?;
    out.push(return_address);
    let mut personality_at = None;
    match personality {
        Some(routine) => {
            // `P` (its encoding, the address), `L`, `R`.
            uleb(out, 11)?;
            out.push(ABSPTR);
            personality_at = Some(out.as_mut_slice().len());
            out.extend_from_slice(&routine.to_le_bytes());
            out.extend_from_slice(&[ABSPTR, ABSPTR]);
        }
        None => {
            uleb(out, 1)?;
            out.push(ABSPTR);
        }
    }
    // Check both records and the terminator before copying either instruction stream.
    // FDE header: two u32s, two addresses, a one-byte augmentation length and optional LSDA.
    let (fde, cie_len) = record_size(out.as_mut_slice().len(), unwind.cie.len())?;
    let fde_header = 4 + 4 + 8 + 8 + 1 + if personality.is_some() { 8 } else { 0 };
    let (fde_size, fde_len) = record_size(fde_header, unwind.fde.len())?;
    let back = fde.checked_add(4).ok_or(FrameError::EntryTooLong)?;
    let Ok(back) = u32::try_from(back) else { return Err(FrameError::EntryTooLong) };
    let end = fde.checked_add(fde_size).ok_or(FrameError::EntryTooLong)?;
    let total = end.checked_add(4).ok_or(FrameError::EntryTooLong)?;
    if isize::try_from(total).is_err() {
        return Err(FrameError::EntryTooLong);
    }
    let length = out.as_mut_slice().get_mut(..4).ok_or(FrameError::EntryTooLong)?;
    length.copy_from_slice(&cie_len.to_le_bytes());
    out.extend_from_slice(unwind.cie);
    out.resize(fde, 0);
    // The FDE: its length, then how far back its CIE begins, counted from this field.
    out.extend_from_slice(&fde_len.to_le_bytes());
    out.extend_from_slice(&back.to_le_bytes());
    let start_at = out.as_mut_slice().len();
    out.extend_from_slice(&start.to_le_bytes());
    out.extend_from_slice(&len.to_le_bytes());
    let mut lsda_at = None;
    match personality {
        Some(_) => {
            uleb(out, 8)?;
            // A routine with no data area has a zero there, which is no address.
            if lsda.is_some() {
                lsda_at = Some(out.as_mut_slice().len());
            }
            out.extend_from_slice(&lsda.unwrap_or(0).to_le_bytes());
        }
        None => uleb(out, 0)?,
    }
    out.extend_from_slice(unwind.fde);
    // Pad the FDE and append the four-byte terminator.
    out.resize(total, 0);
    Ok(Entry { fde, start: start_at, personality: personality_at, lsda: lsda_at })
}
