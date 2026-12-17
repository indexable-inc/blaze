//! A launcher followed by a boot image and its BZBUNDL1 trailer. On signed
//! Mach-O the trailer ends at the code signature, which covers the boot image.

use core::ops::Range;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_text::{Put, PutDisplay, Show, Writes};

use crate::{bytes, commands, macho, sign};

pub const MAGIC: [u8; 8] = *b"BZBUNDL1";
pub const TRAILER_LEN: usize = 32;
/// Kept in launchers that know how to start an embedded `BZBA01` bundle archive.
pub const BUNDLE_LAUNCHER_MARKER: [u8; 32] = *b"BZBUNDL1-LAUNCHER-CAPABILITY-V03";
/// Assembly changes the marker's last byte before signing the executable.
pub const BUNDLE_REQUIRED_BYTE: u8 = b'!';
const SIGNATURE_ID: &str = "blaze-bundle";

fn bundle_size(what: &'static str, size: usize) -> Result<u64, BundleError> {
    u64::try_from(size).map_err(|cause| BundleError::Integer { what, cause })
}

fn launcher_marker(launcher: &[u8]) -> Result<usize, BundleError> {
    let mut markers = launcher.windows(BUNDLE_LAUNCHER_MARKER.len())
        .enumerate()
        .filter(|(_, window)| *window == BUNDLE_LAUNCHER_MARKER);
    match (markers.next(), markers.next()) {
        (Some((offset, _)), None) => Ok(offset),
        (None, None | Some(_)) | (Some(_), Some(_)) => Err(BundleError::LauncherMarker),
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub struct Trailer {
    pub payload_offset: u64,
    pub payload_len: u64,
    pub digest_prefix: [u8; 8],
}

impl Trailer {
    pub fn encode(self) -> [u8; TRAILER_LEN] {
        let mut bytes = [0; TRAILER_LEN];
        let words = [MAGIC, self.payload_offset.to_le_bytes(), self.payload_len.to_le_bytes(), self.digest_prefix];
        for (byte, value) in bytes.iter_mut().zip(words.iter().flatten()) {
            *byte = *value;
        }
        bytes
    }

    pub fn decode(bytes: &[u8; TRAILER_LEN]) -> Option<Self> {
        if !bytes.starts_with(&MAGIC) {
            return None;
        }
        Some(Self {
            payload_offset: bytes::rd_u64(bytes, 8)?,
            payload_len: bytes::rd_u64(bytes, 16)?,
            digest_prefix: bytes::rd_u64(bytes, 24)?.to_le_bytes(),
        })
    }

    /// Validate the bounds ahead of any payload read or allocation.
    pub fn payload_range(self, trailer_offset: u64) -> Result<Range<u64>, BundleError> {
        let end = self.payload_offset.checked_add(self.payload_len).ok_or(BundleError::Bounds)?;
        if self.payload_offset == 0 || self.payload_len == 0 || end > trailer_offset {
            return Err(BundleError::Bounds);
        }
        Ok(self.payload_offset..end)
    }

    /// Match the BLAKE3 prefix in one pass over the payload.
    pub fn verify(&self, payload: &[u8]) -> Result<(), BundleError> {
        let len = bundle_size("payload length", payload.len())?;
        if len != self.payload_len {
            return Err(BundleError::Bounds);
        }
        if digest_prefix(payload) != self.digest_prefix {
            return Err(BundleError::Digest);
        }
        Ok(())
    }
}

fn digest_prefix(payload: &[u8]) -> [u8; 8] {
    let [a, b, c, d, e, f, g, h, ..] = blaze_ids::b3::hash(payload);
    [a, b, c, d, e, f, g, h]
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BundleError {
    Allocation(blaze_own::AllocFailure),
    Alignment { offset: u64, alignment: u64 },
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    LauncherMarker,
    MissingTrailer,
    Bounds,
    Digest,
    MachoCommands,
    MachoSignature,
    TooLarge,
}

impl Show for BundleError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let message = match self {
            Self::Allocation(cause) => {
                out.str("allocating BZBUNDL1 executable: ").put_display(cause);
                return;
            }
            Self::Alignment { offset, alignment } => {
                out.str("cannot align BZBUNDL1 offset ").put_display(offset).str(" to ").put_display(alignment);
                return;
            }
            Self::Integer { what, cause } => {
                out.str("BZBUNDL1 ").str(what).str(": ").put_display(cause);
                return;
            }
            Self::LauncherMarker => "expected one BZBUNDL1 launcher capability marker in the executable",
            Self::MissingTrailer => "required BZBUNDL1 trailer is missing or corrupt",
            Self::Bounds => "BZBUNDL1 payload bounds are invalid",
            Self::Digest => "BZBUNDL1 payload BLAKE3 digest mismatch",
            Self::MachoCommands => "invalid Mach-O load commands in bundle launcher",
            Self::MachoSignature => "invalid Mach-O __LINKEDIT or LC_CODE_SIGNATURE in bundle launcher",
            Self::TooLarge => "BZBUNDL1 executable exceeds the format size limit",
        };
        out.str(message);
    }
}

pub enum LocateError<E> {
    Read(E),
    Format(BundleError),
}

impl<E: Show> Show for LocateError<E> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Read(error) => out.str("cannot read BZBUNDL1 trailer: ").show(error),
            Self::Format(error) => out.show(error),
        };
    }
}

#[derive(Clone, Copy)]
struct Segment {
    command: u64,
    vmaddr: u64,
    offset: u64,
    size: u64,
}

#[derive(Clone, Copy)]
struct Signature {
    command: u64,
    offset: u64,
    size: u64,
}

// LC_CODE_SIGNATURE fields are individually 32-bit. Their end is a 64-bit
// segment boundary and may cross 4 GiB.
fn signature_end(dataoff: u32, datasize: u32) -> u64 {
    u64::from(dataoff) + u64::from(datasize)
}

#[derive(Default)]
struct MachoLayout {
    arm64: bool,
    commands_end: u64,
    tables_end: u64,
    text: Option<Segment>,
    linkedit: Option<Segment>,
    signature: Option<Signature>,
}

impl MachoLayout {
    fn signed_segments(&self, signature: Signature, file_len: u64) -> Result<(Segment, Segment), BundleError> {
        let text = self.text.ok_or(BundleError::MachoSignature)?;
        let linkedit = self.linkedit.ok_or(BundleError::MachoSignature)?;
        if text.offset != 0 || text.size < self.commands_end || text.size > linkedit.offset
            || signature.offset < linkedit.offset.max(self.tables_end)
            || signature.offset % bundle_size("signature alignment", sign::ALIGNMENT)? != 0
            || signature.size == 0 || signature.offset.checked_add(signature.size) != Some(file_len)
            || linkedit.offset.checked_add(linkedit.size) != Some(file_len)
        {
            return Err(BundleError::MachoSignature);
        }
        Ok((text, linkedit))
    }
}

/// Read the fixed header and bounded windows of load commands, even when the
/// executable or payload is too large to read into memory at startup.
fn macho_layout<E>(
    file_len: u64,
    mut read_at: impl FnMut(u64, &mut [u8]) -> Result<(), E>,
) -> Result<MachoLayout, LocateError<E>> {
    let mut layout = MachoLayout::default();
    let mut header = [0; 32];
    if file_len < commands::HEADER {
        return Ok(layout);
    }
    let bad_commands = || LocateError::<E>::Format(BundleError::MachoCommands);
    read_at(0, &mut header).map_err(LocateError::Read)?;
    if bytes::rd_u32(&header, 0).ok_or_else(bad_commands)? != macho::MH_MAGIC_64 {
        return Ok(layout);
    }

    let mut command_offset = commands::HEADER;
    let count = u64::from(bytes::rd_u32(&header, 16).ok_or_else(bad_commands)?);
    let commands_size = u64::from(bytes::rd_u32(&header, 20).ok_or_else(bad_commands)?);
    let commands_end = command_offset + commands_size;
    if commands_end > file_len || count * 8 > commands_size {
        return Err(bad_commands());
    }
    layout.arm64 = bytes::rd_u32(&header, 4).ok_or_else(bad_commands)? == macho::CPU_TYPE_ARM64;
    layout.commands_end = commands_end;

    let mut buffer = [0; 4096];
    let mut buffer_at = 0;
    let mut buffer_len = 0;
    let mut file_end = 0;
    let mut vm_end = 0;
    for _ in 0..count {
        let peek_len = (commands_end - command_offset).min(commands::table_prefix());
        if peek_len < 8 {
            return Err(bad_commands());
        }
        if command_offset + peek_len > buffer_at + buffer_len {
            buffer_at = command_offset;
            buffer_len = (commands_end - buffer_at).min(4096);
            let len = usize::try_from(buffer_len)
                .map_err(|cause| LocateError::Format(BundleError::Integer { what: "load command buffer length", cause }))?;
            let window = buffer.get_mut(..len).ok_or_else(bad_commands)?;
            read_at(buffer_at, window).map_err(LocateError::Read)?;
        }
        let start = usize::try_from(command_offset - buffer_at)
            .map_err(|cause| LocateError::Format(BundleError::Integer { what: "load command offset", cause }))?;
        let len = usize::try_from(peek_len)
            .map_err(|cause| LocateError::Format(BundleError::Integer { what: "load command length", cause }))?;
        let command = buffer.get(start..start + len).ok_or_else(bad_commands)?;
        let size = u64::from(bytes::rd_u32(command, 4).ok_or_else(bad_commands)?);
        let next = command_offset + size;
        if size < 8 || size % 8 != 0 || next > commands_end {
            return Err(bad_commands());
        }
        let span = commands::table_span(command).ok_or_else(bad_commands)?;
        layout.tables_end = layout.tables_end.max(span.end);
        match bytes::rd_u32(command, 0).ok_or_else(bad_commands)? {
            macho::LC_SEGMENT_64 => {
                let sections = bytes::rd_u32(command, 64).ok_or_else(bad_commands)?;
                if size < commands::SEGMENT || size != commands::segment_size(u64::from(sections)) {
                    return Err(bad_commands());
                }
                let segment = Segment {
                    command: command_offset,
                    vmaddr: bytes::rd_u64(command, 24).ok_or_else(bad_commands)?,
                    offset: bytes::rd_u64(command, 40).ok_or_else(bad_commands)?,
                    size: bytes::rd_u64(command, 48).ok_or_else(bad_commands)?,
                };
                let vm_size = bytes::rd_u64(command, 32).ok_or_else(bad_commands)?;
                if layout.linkedit.is_some() || segment.vmaddr < vm_end || (segment.size != 0 && segment.offset < file_end)
                    || segment.size > vm_size || segment.vmaddr.checked_add(vm_size).is_none()
                    || segment.offset.checked_add(segment.size).map_or(true, |end| end > file_len)
                {
                    return Err(bad_commands());
                }
                vm_end = segment.vmaddr + vm_size;
                if segment.size != 0 {
                    file_end = segment.offset + segment.size;
                }
                let name = command.get(8..24).ok_or_else(bad_commands)?;
                let field = match name {
                    b"__TEXT\0\0\0\0\0\0\0\0\0\0" => Some(&mut layout.text),
                    b"__LINKEDIT\0\0\0\0\0\0" => Some(&mut layout.linkedit),
                    _ => None,
                };
                if let Some(field) = field {
                    if field.replace(segment).is_some() {
                        return Err(bad_commands());
                    }
                }
            }
            macho::LC_CODE_SIGNATURE => {
                if size != 16 || layout.signature.is_some() {
                    return Err(bad_commands());
                }
                layout.signature = Some(Signature {
                    command: command_offset,
                    offset: u64::from(bytes::rd_u32(command, 8).ok_or_else(bad_commands)?),
                    size: u64::from(bytes::rd_u32(command, 12).ok_or_else(bad_commands)?),
                });
            }
            _ => {}
        }
        command_offset = next;
    }
    if command_offset != commands_end {
        return Err(bad_commands());
    }
    Ok(layout)
}

/// Find the trailer of a launcher marked as bundled, without reading its payload.
/// The driver supplies exact positioned reads.
pub fn locate<E>(
    file_len: u64,
    required: bool,
    mut read_at: impl FnMut(u64, &mut [u8]) -> Result<(), E>,
) -> Result<Option<Trailer>, LocateError<E>> {
    if !required {
        return Ok(None);
    }
    let layout = macho_layout(file_len, &mut read_at)?;
    let trailer_len = bundle_size("trailer length", TRAILER_LEN).map_err(LocateError::Format)?;
    let mut trailer_at = |end: u64| {
        let Some(offset) = end.checked_sub(trailer_len) else {
            return Ok(None);
        };
        let mut bytes = [0; TRAILER_LEN];
        read_at(offset, &mut bytes).map_err(LocateError::Read)?;
        let Some(trailer) = Trailer::decode(&bytes) else {
            return Ok(None);
        };
        trailer.payload_range(offset).map_err(LocateError::Format)?;
        Ok(Some(trailer))
    };
    if let Some(signature) = layout.signature {
        let (_, linkedit) = layout.signed_segments(signature, file_len).map_err(LocateError::Format)?;
        if let Some(trailer) = trailer_at(signature.offset)? {
            if trailer.payload_offset < linkedit.offset.max(layout.tables_end) {
                return Err(LocateError::Format(BundleError::Bounds));
            }
            return Ok(Some(trailer));
        }
    } else if let Some(trailer) = trailer_at(file_len)? {
        return Ok(Some(trailer));
    }
    Err(LocateError::Format(BundleError::MissingTrailer))
}

/// Append a boot image to a launcher, replacing a thin Mach-O signature when
/// present. Existing load commands and link-edit data keep their file offsets.
pub fn assemble(
    launcher: &[u8],
    payload: &[u8],
) -> Result<Vec<u8>, BundleError> using alloc: Alloc<'_> {
    let file_len = bundle_size("launcher length", launcher.len())?;
    let layout = macho_layout(file_len, |offset, bytes| {
        let offset = usize::try_from(offset)
            .map_err(|cause| BundleError::Integer { what: "launcher offset", cause })?;
        let end = offset.checked_add(bytes.len()).ok_or(BundleError::Bounds)?;
        let source = launcher.get(offset..end).ok_or(BundleError::Bounds)?;
        for (dst, src) in bytes.iter_mut().zip(source) {
            *dst = *src;
        }
        Ok::<(), BundleError>(())
    }).map_err(|error| match error {
        LocateError::Format(error) | LocateError::Read(error) => error,
    })?;
    let payload_offset = layout.signature.map_or(file_len, |signature| signature.offset);
    let trailer = Trailer {
        payload_offset,
        payload_len: bundle_size("payload length", payload.len())?,
        digest_prefix: digest_prefix(payload),
    };
    let payload_end = payload_offset.checked_add(trailer.payload_len).ok_or(BundleError::TooLarge)?;
    trailer.payload_range(payload_end)?;
    let mut code_limit = payload_end.checked_add(bundle_size("trailer length", TRAILER_LEN)?).ok_or(BundleError::TooLarge)?;

    let signature = if let Some(signature) = layout.signature {
        let (text, linkedit) = layout.signed_segments(signature, file_len)?;
        let alignment = bundle_size("signature alignment", sign::ALIGNMENT)?;
        code_limit = crate::error::aligned(code_limit, alignment)
            .ok_or(BundleError::Alignment { offset: code_limit, alignment })?;
        let dataoff = u32::try_from(code_limit)
            .map_err(|cause| BundleError::Integer { what: "signature offset", cause })?;
        let datasize = u32::try_from(sign::len(SIGNATURE_ID, code_limit))
            .map_err(|cause| BundleError::Integer { what: "signature size", cause })?;
        let file_end = signature_end(dataoff, datasize);
        let filesize = file_end.checked_sub(linkedit.offset).ok_or(BundleError::MachoSignature)?;
        let page = if layout.arm64 { macho::PAGE } else { 4096 };
        let vmsize = crate::error::aligned(filesize, page)
            .ok_or(BundleError::Alignment { offset: filesize, alignment: page })?;
        linkedit.vmaddr.checked_add(vmsize).ok_or(BundleError::TooLarge)?;
        Some((signature, text, linkedit, dataoff, datasize, filesize, vmsize))
    } else {
        None
    };

    let final_len = code_limit.checked_add(signature.map_or(0, |(_, _, _, _, size, _, _)| u64::from(size)))
        .ok_or(BundleError::TooLarge)?;
    let signed_len = isize::try_from(final_len)
        .map_err(|cause| BundleError::Integer { what: "executable length", cause })?;
    let final_len = usize::try_from(signed_len)
        .map_err(|cause| BundleError::Integer { what: "executable length", cause })?;
    let payload_offset = usize::try_from(payload_offset)
        .map_err(|cause| BundleError::Integer { what: "payload offset", cause })?;
    let launcher = launcher.get(..payload_offset).ok_or(BundleError::Bounds)?;
    let marker = launcher_marker(launcher)?;
    let mut out = LinearGuard::new(Vec::try_with_capacity(final_len).map_err(BundleError::Allocation)?, move |v| v.drop_with(alloc));
    out.extend_from_slice(launcher);
    *out.get_mut(marker + BUNDLE_LAUNCHER_MARKER.len() - 1).ok_or(BundleError::LauncherMarker)? = BUNDLE_REQUIRED_BYTE;
    out.extend_from_slice(payload);
    let trailer_offset = usize::try_from(code_limit)
        .map_err(|cause| BundleError::Integer { what: "trailer offset", cause })?
        .checked_sub(TRAILER_LEN).ok_or(BundleError::Bounds)?;
    out.resize(trailer_offset, 0);
    out.extend_from_slice(&trailer.encode());
    if let Some((signature, text, linkedit, dataoff, datasize, filesize, vmsize)) = signature {
        let linkedit_command = usize::try_from(linkedit.command)
            .map_err(|cause| BundleError::Integer { what: "__LINKEDIT command offset", cause })?;
        let signature_command = usize::try_from(signature.command)
            .map_err(|cause| BundleError::Integer { what: "signature command offset", cause })?;
        let segment = out.as_mut_slice().get_mut(linkedit_command..).and_then(|tail| tail.get_mut(..56))
            .ok_or(BundleError::MachoCommands)?;
        bytes::put64(segment, 32, vmsize).ok_or(BundleError::MachoCommands)?;
        bytes::put64(segment, 48, filesize).ok_or(BundleError::MachoCommands)?;
        let signature = out.as_mut_slice().get_mut(signature_command..).and_then(|tail| tail.get_mut(..16))
            .ok_or(BundleError::MachoCommands)?;
        bytes::put32(signature, 8, dataoff).ok_or(BundleError::MachoCommands)?;
        bytes::put32(signature, 12, datasize).ok_or(BundleError::MachoCommands)?;
        if !sign::sign(&mut out, SIGNATURE_ID, text.size, true) {
            return Err(BundleError::TooLarge);
        }
    }
    Ok(LinearGuard::dismiss(out))
}

#[cfg(test)]
mod tests {
    use core::fmt;
    use crate::par::usize_to_u64;

    use super::{
        BUNDLE_LAUNCHER_MARKER, BUNDLE_REQUIRED_BYTE, BundleError, DropWith, LinearGuard,
        LocateError, MAGIC, TRAILER_LEN, Trailer, Vec, assemble, bytes, commands, locate,
        macho, sign, signature_end,
    };

    // The existing core assertions and Result checks are foreign Debug consumers.
    // Keep their bridges in test code; production diagnostics use Show directly.
    impl fmt::Debug for Trailer {
        fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(&blaze_text::Shown(blaze_text::Dbg(self)), out)
        }
    }

    impl fmt::Debug for LocateError<BundleError> {
        fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(&blaze_text::Shown(blaze_text::Dbg(self)), out)
        }
    }

    #[track_caller]
    fn must_ok<#[blaze::linear] T, E: fmt::Debug>(result: Result<T, E>, context: &str) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("{context}: {error:?}"),
        }
    }

    fn locate_bytes(file: &[u8], required: bool) -> Result<Option<Trailer>, LocateError<BundleError>> {
        locate(usize_to_u64(file.len()), required, |offset, bytes| {
            let offset = usize::try_from(offset)
                .map_err(|cause| BundleError::Integer { what: "file offset", cause })?;
            let end = offset.checked_add(bytes.len()).ok_or(BundleError::Bounds)?;
            bytes.copy_from_slice(file.get(offset..end).ok_or(BundleError::Bounds)?);
            Ok(())
        })
    }

    #[track_caller]
    fn required_trailer(file: &[u8]) -> Trailer {
        let Some(trailer) = must_ok(locate_bytes(file, true), "locate bundle trailer") else {
            panic!("missing required bundle trailer");
        };
        trailer
    }

    #[test]
    fn trailer_round_trip_and_blake3_prefix() {
        let trailer = Trailer {
            payload_offset: 0x0807_0605_0403_0201,
            payload_len: 3,
            digest_prefix: [0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33],
        };
        let mut wire = trailer.encode();
        assert_eq!(&wire[..8], &MAGIC);
        assert_eq!(&wire[8..16], &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(&wire[16..24], &[3, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(Trailer::decode(&wire), Some(trailer));
        assert_eq!(trailer.verify(b"abc"), Ok(()));
        assert_eq!(trailer.verify(b"abD"), Err(BundleError::Digest));
        assert_eq!(trailer.verify(b"abcd"), Err(BundleError::Bounds));
        wire[0] ^= 1;
        assert_eq!(Trailer::decode(&wire), None);
    }

    #[test]
    fn eof_discovery_rejects_bad_bounds_and_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut launcher = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
        with alloc = alloc {
            launcher.reserve_exact(64);
            launcher.extend_from_slice(b"\x7fELF native launcher");
            launcher.extend_from_slice(&BUNDLE_LAUNCHER_MARKER);
        }
        let payload = b"BZEX01 payload";
        let bytes = with alloc = alloc { must_ok(assemble(&launcher, payload), "assemble EOF trailer") };
        let mut file = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
        assert_eq!(must_ok(locate_bytes(&launcher, false), "inspect launcher"), None);
        assert_eq!(file[launcher.len() - 1], BUNDLE_REQUIRED_BYTE);
        let trailer = required_trailer(&file);
        assert_eq!(trailer.payload_offset, usize_to_u64(launcher.len()));
        assert_eq!(trailer.payload_len, usize_to_u64(payload.len()));
        let payload_end = launcher.len() + payload.len();
        assert_eq!(file.len(), payload_end + TRAILER_LEN);
        assert_eq!(trailer.verify(&file[launcher.len()..payload_end]), Ok(()));
        file[launcher.len()] ^= 1;
        let trailer = required_trailer(&file);
        assert_eq!(trailer.verify(&file[launcher.len()..payload_end]), Err(BundleError::Digest));

        for (payload_offset, payload_len) in [(0, 1), (1, 0), (u64::MAX, 1), (usize_to_u64(payload_end), 1)] {
            let invalid = Trailer { payload_offset, payload_len, ..trailer };
            file[payload_end..].copy_from_slice(&invalid.encode());
            assert!(matches!(locate_bytes(&file, true), Err(LocateError::Format(BundleError::Bounds))));
        }
        file[payload_end] ^= 1;
        assert!(matches!(locate_bytes(&file, true), Err(LocateError::Format(BundleError::MissingTrailer))));
        assert!(matches!(locate_bytes(&file[..file.len() - 1], true), Err(LocateError::Format(BundleError::MissingTrailer))));
    }

    #[test]
    fn macho_bundle_resigns_all_pages_and_discovers_the_pre_signature_trailer() -> Result<(), core::num::TryFromIntError> {
        assert_eq!(signature_end(0xffff_fff0, 0x20), 0x1_0000_0010);
        let alloc = blaze_own::testing::heap().alloc();
        let text_cmd = usize::try_from(commands::HEADER)?;
        let segment_len = usize::try_from(commands::SEGMENT)?;
        let link_cmd = text_cmd + segment_len;
        let sig_cmd = link_cmd + segment_len;
        let linkoff = usize::try_from(macho::PAGE)?;
        let old_limit = linkoff + 16;
        let old_signature_len = usize::try_from(sign::len("launcher", usize_to_u64(old_limit)))?;
        let bytes = with alloc = alloc { Vec::from_elem(0u8, old_limit + old_signature_len) };
        let mut launcher = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
        bytes::set32(&mut launcher, 0, macho::MH_MAGIC_64);
        bytes::set32(&mut launcher, 4, macho::CPU_TYPE_ARM64);
        bytes::set32(&mut launcher, 16, 3);
        bytes::set32(&mut launcher, 20, u32::try_from(2 * commands::SEGMENT + 16)?);
        for (command, name, offset, size) in [
            (text_cmd, b"__TEXT".as_slice(), 0, linkoff),
            (link_cmd, b"__LINKEDIT".as_slice(), linkoff, old_signature_len + 16),
        ] {
            bytes::set32(&mut launcher, command, macho::LC_SEGMENT_64);
            bytes::set32(&mut launcher, command + 4, u32::try_from(commands::SEGMENT)?);
            launcher[command + 8..command + 8 + name.len()].copy_from_slice(name);
            bytes::set64(&mut launcher, command + 24, usize_to_u64(offset));
            let vm_size = must_ok(crate::error::up(usize_to_u64(size), macho::PAGE), "align segment");
            bytes::set64(&mut launcher, command + 32, vm_size);
            bytes::set64(&mut launcher, command + 40, usize_to_u64(offset));
            bytes::set64(&mut launcher, command + 48, usize_to_u64(size));
        }
        bytes::set32(&mut launcher, sig_cmd, macho::LC_CODE_SIGNATURE);
        bytes::set32(&mut launcher, sig_cmd + 4, 16);
        bytes::set32(&mut launcher, sig_cmd + 8, u32::try_from(old_limit)?);
        bytes::set32(&mut launcher, sig_cmd + 12, u32::try_from(old_signature_len)?);
        launcher[linkoff - BUNDLE_LAUNCHER_MARKER.len()..linkoff].copy_from_slice(&BUNDLE_LAUNCHER_MARKER);
        let signed = sign::write_signature_into(
            launcher.as_mut_slice(), old_limit, "launcher", macho::PAGE, true, &crate::SequentialExportRunner,
        );
        must_ok(signed, "sign launcher");
        assert_eq!(must_ok(locate_bytes(&launcher, false), "inspect launcher"), None);

        let payload = with alloc = alloc { Vec::from_elem(0x51u8, linkoff + 1) };
        let payload = LinearGuard::new(payload, move |v| v.drop_with(alloc));
        bytes::set64(&mut launcher, link_cmd + 24, 0);
        assert!(matches!(locate_bytes(&launcher, true), Err(LocateError::Format(BundleError::MachoCommands))));
        bytes::set64(&mut launcher, link_cmd + 24, macho::PAGE);
        let bytes = with alloc = alloc { must_ok(assemble(&launcher, &payload), "replace signature") };
        let mut file = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
        let code_limit = usize::try_from(bytes::get32(&file, sig_cmd + 8))?;
        let sig_len = usize::try_from(bytes::get32(&file, sig_cmd + 12))?;
        assert_eq!(code_limit, (old_limit + payload.len() + TRAILER_LEN + sign::ALIGNMENT - 1) & !(sign::ALIGNMENT - 1));
        assert_eq!(code_limit + sig_len, file.len());
        assert_eq!(bytes::get64(&file, link_cmd + 40), macho::PAGE);
        let linksize = usize_to_u64(file.len() - linkoff);
        assert_eq!(bytes::get64(&file, link_cmd + 48), linksize);
        assert_eq!(bytes::get64(&file, link_cmd + 32), must_ok(crate::error::up(linksize, macho::PAGE), "align linkedit"));

        let trailer_at = code_limit - TRAILER_LEN;
        let trailer = required_trailer(&file);
        assert_eq!(trailer.payload_offset, usize_to_u64(old_limit));
        let range = must_ok(trailer.payload_range(usize_to_u64(trailer_at)), "validate payload range");
        assert_eq!(range.end, usize_to_u64(old_limit + payload.len()));
        let end = usize::try_from(range.end)?;
        assert_eq!(trailer.verify(&file[usize::try_from(range.start)?..end]), Ok(()));
        assert!(file[end..trailer_at].iter().all(|byte| *byte == 0));

        let signature = &file[code_limit..];
        assert_eq!(bytes::get_be32(signature, 0), sign::SUPER_BLOB);
        let directory = &signature[sign::BLOB_HEADER..];
        assert_eq!(bytes::get_be32(directory, 0), sign::CODE_DIRECTORY);
        assert_ne!(bytes::get_be32(directory, 12) & 2, 0); // CS_ADHOC
        let hashes_at = usize::try_from(bytes::get_be32(directory, 16))?;
        assert_eq!(usize::try_from(bytes::get_be32(directory, 28))?, file[..code_limit].chunks(sign::PAGE).len());
        assert_eq!(usize::try_from(bytes::get_be32(directory, 32))?, code_limit);
        for (index, page) in file[..code_limit].chunks(sign::PAGE).enumerate() {
            let at = hashes_at + index * sign::HASH;
            assert_eq!(&directory[at..at + sign::HASH], &sign::page_digest(page));
        }

        with alloc = alloc { file.push(0); }
        assert!(matches!(locate_bytes(&file, true), Err(LocateError::Format(BundleError::MachoSignature))));
        assert_eq!(file.pop(), Some(0));
        bytes::set64(&mut file, trailer_at + 8, 1);
        assert!(matches!(locate_bytes(&file, true), Err(LocateError::Format(BundleError::Bounds))));
        bytes::set64(&mut file, trailer_at + 8, usize_to_u64(old_limit));
        bytes::set64(&mut file, trailer_at + 16, u64::MAX);
        assert!(matches!(locate_bytes(&file, true), Err(LocateError::Format(BundleError::Bounds))));
        Ok(())
    }
}
