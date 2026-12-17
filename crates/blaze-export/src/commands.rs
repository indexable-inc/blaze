//! Mach-O load commands as a typed list (`<mach-o/loader.h>`), the one home for both writers:
//! the executable (macho.rs `write_native`) and the native dylib (native_dylib.rs `write`)
//! build their [`Commands`] first, then [`Commands::write`] writes the header and every command.
//!
//! Nothing is counted or sized by hand. `ncmds` is the list's length; `sizeofcmds` is the sum of
//! each command's [`Command::size`] (a segment's [`segment_size`]), the same functions the
//! writer's bytes follow, so a command's bytes are its `cmdsize` by construction and every
//! `cmdsize` is a multiple of 8 (names NUL-padded to 8). The room the layout kept for the header
//! (where the first section starts) is checked against the list in every build: past it is
//! [`CommandsError::Room`], never a debug assertion. [`CommandsError::Integer`] and
//! [`CommandsError::Field`] name the field that cannot hold a value.

use blaze_own::{Alloc, cap::Vec};

use crate::bytes;
use crate::macho;
use crate::par::usize_to_u64;

/// `mach_header_64`.
pub(crate) const HEADER: u64 = 32;
/// `segment_command_64`, without its sections.
pub(crate) const SEGMENT: u64 = 72;
/// `section_64`.
pub(crate) const SECTION: u64 = 80;
/// `dylib_command::name.offset`: the name follows the 24-byte command.
pub(crate) const DYLIB_NAME_AT: u64 = 24;
/// `dylinker_command::name.offset`: the name follows the 12-byte command.
pub(crate) const DYLINKER_NAME_AT: u64 = 12;
/// `dysymtab_command`'s fields after `cmd` and `cmdsize`.
pub(crate) const DYSYMTAB_FIELDS: usize = 18;

/// The longest fixed-size command needed to bound the signed link-edit tables.
pub(crate) fn table_prefix() -> u64 {
    8 + 4 * usize_to_u64(DYSYMTAB_FIELDS)
}

/// Cover all nonempty tables referenced by a command, excluding the signature
/// itself. Bundle discovery reads just a prefix, possibly spanning later commands.
pub(crate) fn table_span(prefix: &[u8]) -> Option<core::ops::Range<u64>> {
    let kind = bytes::rd_u32(prefix, 0)?;
    let size = bytes::rd_u32(prefix, 4)?;
    let mut span = u64::MAX..0;
    let mut include = |at: usize, stride: u64| -> Option<()> {
        let start = u64::from(bytes::rd_u32(prefix, at)?);
        let count = u64::from(bytes::rd_u32(prefix, at + 4)?);
        if count != 0 {
            span.start = span.start.min(start);
            // Both fields are u32 and the largest row is 56 bytes.
            span.end = span.end.max(start + count * stride);
        }
        Some(())
    };
    match kind {
        macho::LC_SYMTAB => {
            if size != 24 { return None; }
            include(8, 16)?;
            include(16, 1)?;
        }
        macho::LC_DYSYMTAB => {
            if u64::from(size) != table_prefix() { return None; }
            for (at, stride) in [(32, 8), (40, 56), (48, 4), (56, 4), (64, 8), (72, 8)] {
                include(at, stride)?;
            }
        }
        // LC_DYLD_INFO and LC_DYLD_INFO_ONLY
        0x22 | 0x8000_0022 => {
            if size != 48 { return None; }
            for at in [8, 16, 24, 32, 40] {
                include(at, 1)?;
            }
        }
        macho::LC_DYLD_CHAINED_FIXUPS | macho::LC_FUNCTION_STARTS | crate::macho_format::LC_DYLD_EXPORTS_TRIE
        | 0x1e | 0x29 | 0x2b | 0x2e => {
            if size != 16 { return None; }
            include(8, 1)?;
        }
        _ => {}
    }
    Some(span)
}
/// `uuid_command`'s bytes.
const UUID_LEN: usize = 16;

fn up8(n: u64) -> u64 {
    crate::error::aligned(n, 8).unwrap_or(u64::MAX)
}

/// A segment's `cmdsize` with `nsects` sections.
pub(crate) const fn segment_size(nsects: u64) -> u64 {
    SEGMENT.saturating_add(SECTION.saturating_mul(nsects))
}

/// `segment_command_64`'s fields but `nsects`, which [`Commands::segment`] counts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Segment<'n> {
    pub name: &'n str,
    pub vmaddr: u64,
    pub vm_size: u64,
    pub file: u64,
    pub file_size: u64,
    /// `maxprot` and `initprot`.
    pub prot: u32,
    pub flags: u32,
}

/// `section_64`: `addr` its address, `offset` its file offset (0 for zero fill).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Section<'n> {
    pub name: &'n str,
    pub seg: &'n str,
    pub addr: u64,
    pub size: u64,
    pub offset: u64,
    pub align: u32,
    pub flags: u32,
    pub reserved1: u32,
}

/// Every load command but a segment: a segment joins the list with its sections
/// ([`Commands::segment`]), so its `nsects` is their count by construction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Command<'n> {
    /// `linkedit_data_command`; `cmd` says which (chained fixups, exports trie, function
    /// starts, code signature).
    LinkeditData { cmd: u32, off: u64, size: u64 },
    /// `symtab_command`.
    Symtab { symoff: u64, nsyms: u64, stroff: u64, strsize: u64 },
    /// `dysymtab_command`: ilocalsym, nlocalsym, iextdefsym, nextdefsym, iundefsym, nundefsym,
    /// tocoff, ntoc, modtaboff, nmodtab, extrefsymoff, nextrefsyms, indirectsymoff,
    /// nindirectsyms, extreloff, nextrel, locreloff, nlocrel.
    Dysymtab { fields: [u64; DYSYMTAB_FIELDS] },
    /// `dylinker_command` (`LC_LOAD_DYLINKER`).
    Dylinker { name: &'n str },
    /// `uuid_command`: zeros until the writer knows the content ([`Written::uuid_at`]).
    Uuid,
    /// `build_version_command` with no tools.
    BuildVersion { platform: u32, minos: u32, sdk: u32 },
    /// `entry_point_command` (`LC_MAIN`).
    Main { entry: u64, stack: u64 },
    /// `dylib_command`; `cmd` is `LC_ID_DYLIB` or `LC_LOAD_DYLIB`.
    Dylib { cmd: u32, name: &'n str, timestamp: u32, current: u32, compat: u32 },
}

impl Command<'_> {
    /// Its `cmdsize`, which is what [`Commands::write`] writes for it: a multiple of 8.
    pub(crate) fn size(&self) -> u64 {
        match *self {
            Command::LinkeditData { .. } => 16,
            Command::Symtab { .. } => 24,
            Command::Dysymtab { .. } => table_prefix(),
            Command::Dylinker { name } => up8(DYLINKER_NAME_AT + usize_to_u64(name.len()) + 1),
            Command::Uuid => 8 + usize_to_u64(UUID_LEN),
            Command::BuildVersion { .. } => 24,
            Command::Main { .. } => 24,
            Command::Dylib { name, .. } => DYLIB_NAME_AT.saturating_add(up8(usize_to_u64(name.len()) + 1)),
        }
    }
}

#[derive(Clone, Copy)]
enum Item<'n> {
    Segment { segment: Segment<'n>, first: usize, count: usize },
    Other(Command<'n>),
}

/// The load commands in file order, and the sections of their segments.
#[blaze::linear]
pub(crate) struct Commands<'n> {
    items: Vec<Item<'n>>,
    sections: Vec<Section<'n>>,
}

/// `mach_header_64`'s fields a writer chooses.
#[derive(Clone, Copy)]
pub(crate) struct Header {
    pub filetype: u32,
    pub flags: u32,
}

/// What the writer fills once it knows the content.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Written {
    /// `LC_UUID`'s 16 bytes, at this offset of `out`.
    pub uuid_at: usize,
}

/// Why a Mach-O load command could not be written or validated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CommandsError {
    /// The header and load commands need `need` bytes; the layout kept `room` (where the first
    /// section starts).
    Room { need: u64, room: u64 },
    /// `value` does not fit field `what`.
    Field { what: &'static str, value: u64 },
    /// `value` cannot be represented by the field or host offset `what`.
    Integer { what: &'static str, value: u64, cause: core::num::TryFromIntError },
}

fn field(what: &'static str, value: u64) -> Result<u32, CommandsError> {
    u32::try_from(value).map_err(|cause| CommandsError::Integer { what, value, cause })
}

/// Both writers emit segments and their sections in address order. Check the
/// same wire ranges when accepting an existing executable for patching.
#[derive(Default)]
pub(crate) struct SegmentEnds {
    file: u64,
    vm: u64,
}

impl SegmentEnds {
    pub(crate) fn accept<'a>(&mut self, command: &'a [u8], header_end: u64) -> Result<&'a [u8], CommandsError> {
        let short = CommandsError::Field { what: "short segment", value: usize_to_u64(command.len()) };
        let rows = command.get(72..).ok_or(short)?;
        let segment_name = command.get(8..24).ok_or(short)?;
        let nsects = u64::from(bytes::rd_u32(command, 64).ok_or(short)?);
        if segment_size(nsects) != usize_to_u64(command.len()) {
            return Err(CommandsError::Field { what: "segment section count", value: nsects });
        }
        let vm = bytes::rd_u64(command, 24).ok_or(short)?;
        let size = bytes::rd_u64(command, 32).ok_or(short)?;
        let file = bytes::rd_u64(command, 40).ok_or(short)?;
        let len = bytes::rd_u64(command, 48).ok_or(short)?;
        if vm < self.vm || vm % macho::PAGE != 0 || size % macho::PAGE != 0
            || len > size || file % macho::PAGE != 0 || (len != 0 && file < self.file)
        {
            return Err(CommandsError::Field { what: "misaligned or overlapping Mach-O segment", value: vm });
        }
        self.vm = vm.checked_add(size).ok_or(CommandsError::Field { what: "segment VM end", value: vm })?;
        if len != 0 {
            self.file = file.checked_add(len).ok_or(CommandsError::Field { what: "segment file end", value: file })?;
        }
        let mut previous = vm;
        for row in rows.chunks_exact(80) {
            let short_row = CommandsError::Field { what: "short section", value: usize_to_u64(row.len()) };
            let addr = bytes::rd_u64(row, 32).ok_or(short_row)?;
            let count = bytes::rd_u64(row, 40).ok_or(short_row)?;
            let offset = u64::from(bytes::rd_u32(row, 48).ok_or(short_row)?);
            let exponent = bytes::rd_u32(row, 52).ok_or(short_row)?;
            let zero = matches!(bytes::rd_u32(row, 64).ok_or(short_row)? & 0xff, 1 | 0x12);
            if row.get(16..32).ok_or(short_row)? != segment_name || addr < previous || addr > self.vm || count > self.vm - addr
                || exponent >= 64 || addr % (1u64 << exponent) != 0
            {
                return Err(CommandsError::Field { what: "misaligned, overlapping or misplaced Mach-O section", value: addr });
            }
            previous = addr + count;
            if (zero && offset != 0) || (!zero && (offset < header_end || offset < file
                || offset - file != addr - vm || previous - vm > len))
            {
                return Err(CommandsError::Field { what: "Mach-O section file range", value: offset });
            }
        }
        Ok(rows)
    }
}

fn name16(out: &mut Vec<u8>, name: &str, what: &'static str) -> Result<(), CommandsError> using alloc: Alloc<'_> {
    if name.len() > 16 || name.as_bytes().contains(&0) {
        return Err(CommandsError::Field { what, value: usize_to_u64(name.len()) });
    }
    let mut field = [0u8; 16];
    for (dst, byte) in field.iter_mut().zip(name.bytes()) {
        *dst = byte;
    }
    out.extend_from_slice(&field);
    Ok(())
}

/// `name` then zeros to `len` bytes (a command's size makes `len` at least one past the name).
fn padded(out: &mut Vec<u8>, name: &str, len: u64) -> Result<(), CommandsError> using alloc: Alloc<'_> {
    let width = usize::try_from(len).map_err(|cause| CommandsError::Integer { what: "command name width", value: len, cause })?;
    // Both command prefixes end on a four-byte boundary. The NUL plus
    // alignment padding take between one and eight bytes.
    let padding = width.checked_sub(name.len()).filter(|n| (1..=8).contains(n))
        .ok_or(CommandsError::Field { what: "command name padding", value: len })?;
    out.extend_from_slice(name.as_bytes());
    for _ in 0..padding {
        bytes::u8(out, 0);
    }
    Ok(())
}

impl<'n> Commands<'n> {
    pub(crate) fn new() -> Self {
        Commands { items: Vec::new(), sections: Vec::new() }
    }

    #[blaze::consumes]
    pub(crate) fn free(self) using alloc: Alloc<'_> {
        let Self { items, sections } = self;
        items.free();
        sections.free();
    }

    /// `segment` with `sections`, its `nsects` their count.
    pub(crate) fn segment(&mut self, segment: Segment<'n>, sections: impl IntoIterator<Item = Section<'n>>) using alloc: Alloc<'_> {
        let first = self.sections.len();
        self.sections.extend_from_iter(sections);
        self.items.push(Item::Segment { segment, first, count: self.sections.len() - first });
    }

    pub(crate) fn push(&mut self, command: Command<'n>) using alloc: Alloc<'_> {
        self.items.push(Item::Other(command));
    }

    /// `ncmds`.
    pub(crate) fn count(&self) -> usize {
        self.items.len()
    }

    /// `sizeofcmds`: every command's `cmdsize`, summed.
    pub(crate) fn size(&self) -> u64 {
        self.items
            .iter()
            .map(|item| match *item {
                Item::Segment { count, .. } => segment_size(usize_to_u64(count)),
                Item::Other(command) => command.size(),
            })
            .fold(0u64, u64::saturating_add)
    }

    /// Appends the header and every command to `out`, which is empty (the header starts the
    /// file). Refuses first, in every build, a list whose header and commands pass `room`; and a
    /// list with no `LC_UUID`, whose bytes the writer fills.
    pub(crate) fn write(&self, out: &mut Vec<u8>, header: Header, room: u64) -> Result<Written, CommandsError> using alloc: Alloc<'_> {
        let size = self.size();
        let need = HEADER.saturating_add(size);
        if need > room {
            return Err(CommandsError::Room { need, room });
        }
        let command_bytes = field("mach_header_64.sizeofcmds", size)?;
        let output_end = usize_to_u64(out.len()).checked_add(need)
            .ok_or(CommandsError::Field { what: "load command end", value: need })?;
        isize::try_from(output_end)
            .map_err(|cause| CommandsError::Integer { what: "load command end", value: output_end, cause })?;
        bytes::u32(out, macho::MH_MAGIC_64);
        bytes::u32(out, macho::CPU_TYPE_ARM64);
        bytes::u32(out, 0); // CPU_SUBTYPE_ARM64_ALL
        bytes::u32(out, header.filetype);
        bytes::u32(out, field("mach_header_64.ncmds", usize_to_u64(self.count()))?);
        bytes::u32(out, command_bytes);
        bytes::u32(out, header.flags);
        bytes::u32(out, 0); // reserved
        let mut uuid_at = None;
        let mut ends = SegmentEnds::default();
        for item in self.items.iter() {
            match *item {
                Item::Segment { segment, first, count } => {
                    let start = out.len();
                    bytes::u32(out, macho::LC_SEGMENT_64);
                    bytes::u32(out, field("segment_command_64.cmdsize", segment_size(usize_to_u64(count)))?);
                    name16(out, segment.name, "segment_command_64.segname")?;
                    bytes::u64(out, segment.vmaddr);
                    bytes::u64(out, segment.vm_size);
                    bytes::u64(out, segment.file);
                    bytes::u64(out, segment.file_size);
                    bytes::u32(out, segment.prot);
                    bytes::u32(out, segment.prot);
                    bytes::u32(out, field("segment_command_64.nsects", usize_to_u64(count))?);
                    bytes::u32(out, segment.flags);
                    let rows = self.sections.as_slice().get(first..).and_then(|tail| tail.get(..count))
                        .ok_or(CommandsError::Field { what: "segment section range", value: usize_to_u64(count) })?;
                    for s in rows {
                        name16(out, s.name, "section_64.sectname")?;
                        name16(out, s.seg, "section_64.segname")?;
                        bytes::u64(out, s.addr);
                        bytes::u64(out, s.size);
                        bytes::u32(out, field("section_64.offset", s.offset)?);
                        bytes::u32(out, s.align);
                        bytes::u32(out, 0); // reloff
                        bytes::u32(out, 0); // nreloc
                        bytes::u32(out, s.flags);
                        bytes::u32(out, s.reserved1);
                        bytes::u32(out, 0); // reserved2
                        bytes::u32(out, 0); // reserved3
                    }
                    let command = out.as_slice().get(start..)
                        .ok_or(CommandsError::Field { what: "segment command offset", value: usize_to_u64(start) })?;
                    ends.accept(command, need)?;
                }
                Item::Other(command) => {
                    let cmdsize = command.size();
                    match command {
                        Command::LinkeditData { cmd, off, size } => {
                            bytes::u32(out, cmd);
                            bytes::u32(out, field("linkedit_data_command.cmdsize", cmdsize)?);
                            bytes::u32(out, field("linkedit_data_command.dataoff", off)?);
                            bytes::u32(out, field("linkedit_data_command.datasize", size)?);
                        }
                        Command::Symtab { symoff, nsyms, stroff, strsize } => {
                            bytes::u32(out, macho::LC_SYMTAB);
                            bytes::u32(out, field("symtab_command.cmdsize", cmdsize)?);
                            bytes::u32(out, field("symtab_command.symoff", symoff)?);
                            bytes::u32(out, field("symtab_command.nsyms", nsyms)?);
                            bytes::u32(out, field("symtab_command.stroff", stroff)?);
                            bytes::u32(out, field("symtab_command.strsize", strsize)?);
                        }
                        Command::Dysymtab { fields } => {
                            bytes::u32(out, macho::LC_DYSYMTAB);
                            bytes::u32(out, field("dysymtab_command.cmdsize", cmdsize)?);
                            for value in fields {
                                bytes::u32(out, field("a dysymtab_command field", value)?);
                            }
                        }
                        Command::Dylinker { name } => {
                            if name.is_empty() {
                                return Err(CommandsError::Field { what: "empty dylinker name", value: 0 });
                            }
                            if name.as_bytes().contains(&0) {
                                return Err(CommandsError::Field { what: "NUL in dylinker name", value: usize_to_u64(name.len()) });
                            }
                            bytes::u32(out, macho::LC_LOAD_DYLINKER);
                            bytes::u32(out, field("dylinker_command.cmdsize", cmdsize)?);
                            bytes::u32(out, field("dylinker_command.name", DYLINKER_NAME_AT)?);
                            padded(out, name, cmdsize - DYLINKER_NAME_AT)?;
                        }
                        Command::Uuid => {
                            bytes::u32(out, macho::LC_UUID);
                            bytes::u32(out, field("uuid_command.cmdsize", cmdsize)?);
                            uuid_at = Some(out.len());
                            out.extend_from_slice(&[0u8; UUID_LEN]);
                        }
                        Command::BuildVersion { platform, minos, sdk } => {
                            bytes::u32(out, macho::LC_BUILD_VERSION);
                            bytes::u32(out, field("build_version_command.cmdsize", cmdsize)?);
                            bytes::u32(out, platform);
                            bytes::u32(out, minos);
                            bytes::u32(out, sdk);
                            bytes::u32(out, 0); // ntools
                        }
                        Command::Main { entry, stack } => {
                            bytes::u32(out, macho::LC_MAIN);
                            bytes::u32(out, field("entry_point_command.cmdsize", cmdsize)?);
                            bytes::u64(out, entry);
                            bytes::u64(out, stack);
                        }
                        Command::Dylib { cmd, name, timestamp, current, compat } => {
                            if name.is_empty() {
                                return Err(CommandsError::Field { what: "empty dylib name", value: 0 });
                            }
                            if name.as_bytes().contains(&0) {
                                return Err(CommandsError::Field { what: "NUL in dylib name", value: usize_to_u64(name.len()) });
                            }
                            bytes::u32(out, cmd);
                            bytes::u32(out, field("dylib_command.cmdsize", cmdsize)?);
                            bytes::u32(out, field("dylib_command.name", DYLIB_NAME_AT)?);
                            bytes::u32(out, timestamp);
                            bytes::u32(out, current);
                            bytes::u32(out, compat);
                            padded(out, name, cmdsize - DYLIB_NAME_AT)?;
                        }
                    }
                }
            }
        }
        let uuid_at = uuid_at.ok_or(CommandsError::Field { what: "LC_UUID (the list has none)", value: 0 })?;
        Ok(Written { uuid_at })
    }
}

/// The list's bytes walk back by their `cmdsize`s to exactly `ncmds` commands ending at
/// `sizeofcmds`, each `cmdsize` the command's own size; the room is refused by the typed error,
/// one byte short of the need, in every build.
#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, cap::Vec};

    use super::{Command, Commands, CommandsError, HEADER, Header, Section, Segment, segment_size, usize_to_u64};
    use crate::bytes;
    use crate::macho;

    #[test]
    fn signed_table_bounds_include_indirect_symbols_and_local_relocations() {
        let mut command = [0; 80];
        bytes::set32(&mut command, 0, macho::LC_DYSYMTAB);
        bytes::set32(&mut command, 4, 80);
        bytes::set32(&mut command, 56, 100);
        bytes::set32(&mut command, 60, 3);
        bytes::set32(&mut command, 72, 112);
        bytes::set32(&mut command, 76, 2);
        assert_eq!(super::table_span(&command), Some(100..128));
        assert_eq!(super::table_span(&command[..72]), None);
    }

    fn list<'n>(install: &'n str) -> Commands<'n> using alloc: Alloc<'_> {
        let mut cmds = Commands::new();
        let text = Segment { name: "__TEXT", vmaddr: 0, vm_size: 0x8000, file: 0, file_size: 0x8000, prot: 5, flags: 0 };
        let section = Section { name: "__text", seg: "__TEXT", addr: 0x4000, size: 4, offset: 0x4000, align: 2, flags: 0, reserved1: 0 };
        cmds.segment(text, [section, Section { name: "__const", addr: 0x4004, offset: 0x4004, ..section }]);
        cmds.push(Command::Dylib { cmd: macho::LC_LOAD_DYLIB, name: install, timestamp: 2, current: 1 << 16, compat: 1 << 16 });
        cmds.push(Command::Uuid);
        cmds.push(Command::Dylinker { name: "/usr/lib/dyld" });
        cmds.push(Command::LinkeditData { cmd: macho::LC_CODE_SIGNATURE, off: 0x8000, size: 0x100 });
        cmds
    }

    #[test]
    fn writer_rejects_empty_and_truncated_install_names() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for name in ["", "lib\0other"] {
                let cmds = list(name);
                let mut out = Vec::new();
                assert!(matches!(cmds.write(&mut out, Header { filetype: 6, flags: 0 }, 0x4000),
                    Err(CommandsError::Field { .. })));
                out.free();
                cmds.free();
            }
        }
    }

    #[test]
    fn writer_rejects_overlapping_sections_and_unrepresentable_alignment() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (addr, align) in [(0x4000, 2), (0x4004, 3), (0x4004, 64)] {
                let mut cmds = list("/usr/lib/libSystem.B.dylib");
                let second = &mut cmds.sections[1];
                second.addr = addr;
                second.offset = addr;
                second.align = align;
                let mut out = Vec::new();
                assert!(matches!(cmds.write(&mut out, Header { filetype: 6, flags: 0 }, 0x4000),
                    Err(CommandsError::Field { .. })));
                out.free();
                cmds.free();
            }
        }
    }

    #[test]
    fn the_commands_walk_back_by_cmdsize_and_a_short_room_is_refused_by_type() -> Result<(), core::num::TryFromIntError> {
        let header = usize::try_from(HEADER)?;
        let segment = usize::try_from(segment_size(2))?;
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let repeated = [b'x'; 300];
            let Ok(install) = core::str::from_utf8(&repeated) else {
                panic!("expected a UTF-8 install name");
            };
            let cmds = list(install);
            let need = HEADER + cmds.size();
            let mut out = Vec::new();
            let Ok(written) = cmds.write(&mut out, Header { filetype: 6, flags: 0 }, need) else {
                panic!("expected commands to fit in {need} bytes");
            };
            assert_eq!(usize_to_u64(out.len()), need, "the bytes are the list's size");
            let (ncmds, sizeofcmds) = (bytes::get32(&out, 16), u64::from(bytes::get32(&out, 20)));
            assert_eq!((ncmds, sizeofcmds), (5, cmds.size()));
            let mut at = header;
            for expected in [segment, 24 + 304, 24, 32, 16] {
                let size = bytes::get32(&out, at + 4);
                assert!(size > 0 && size % 8 == 0, "cmdsize {size} at {at:#x}");
                assert_eq!(usize::try_from(size), Ok(expected));
                at += expected;
            }
            assert_eq!(usize_to_u64(at), HEADER + sizeofcmds, "ncmds commands end at sizeofcmds");
            assert_eq!(written.uuid_at, header + segment + 328 + 8);
            let name_at = header + segment + 24;
            assert_eq!(&out[name_at..name_at + 300], install.as_bytes());
            assert_eq!(out[name_at + 300], 0, "the install name is NUL-terminated");
            // Twin: one byte less room is refused, naming both sizes.
            let mut short = Vec::new();
            assert_eq!(cmds.write(&mut short, Header { filetype: 6, flags: 0 }, need - 1), Err(CommandsError::Room { need, room: need - 1 }));
            // Control: a 17-byte segment name is no segname, refused by its field.
            let mut long = Commands::new();
            long.segment(Segment { name: "__SEVENTEEN_BYTES", vmaddr: 0, vm_size: 0, file: 0, file_size: 0, prot: 0, flags: 0 }, []);
            long.push(Command::Uuid);
            let mut bad = Vec::new();
            assert_eq!(long.write(&mut bad, Header { filetype: 6, flags: 0 }, 0x4000), Err(CommandsError::Field { what: "segment_command_64.segname", value: 17 }));
            bad.free();
            long.free();
            short.free();
            out.free();
            cmds.free();
        }
        Ok(())
    }

    /// The executable's room is its writer's list at its largest (macho.rs `command_room`):
    /// with no native image, five segments at their most sections (1160 bytes: `__TEXT` holds
    /// `__text`, `__eh_frame`, `__gcc_except_tab`, `__unwind_info`, and `__blaze_ver`;
    /// `__DATA_CONST` keeps room for `__got`, `__mod_init_func`, and `__const`) and the ten
    /// commands after them (312), the code at 0x5e0; a native image adds its two segments at their
    /// most sections and one `dylib_command` per library, by that library's name.
    #[test]
    fn the_executables_room_is_its_commands_at_their_largest() {
        let none = macho::command_room(None);
        assert_eq!(none, HEADER + 1160 + 312);
        assert_eq!(macho::plan().text_at, 0x5e0);
        let repeated = [b'/'; 300];
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let Ok(name) = core::str::from_utf8(&repeated) else {
                panic!("expected a UTF-8 install name");
            };
            let install = blaze_own::cap::String::from_str(name);
            let with = macho::command_room(Some(core::slice::from_ref(&install)));
            let extra = if cfg!(feature = "native") { segment_size(2) + segment_size(8) } else { 0 };
            assert_eq!(with - none, extra + 24 + 304);
            install.free();
        }
    }
}
