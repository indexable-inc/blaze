//! The names of placed code, as a backtrace of the program finds them (Linux).
//!
//! The program's own standard library prints a backtrace by asking `dl_iterate_phdr` for the
//! images of the process, once, and reading each image's file for the symbol an address is
//! in (its `backtrace` crate: `.symtab`, then DWARF). Code the launcher placed is in no
//! image, so every frame of the program was `<unknown>`. Here the launcher is one more image:
//!
//! - The launcher keeps a table of what it placed ([`add`]: an offset in its code mapping, a
//!   length, a name; a push under a lock, since a start places hundreds).
//! - [`iterate`] is the `dl_iterate_phdr` the program is bound to (`records::own`): the
//!   system's, then one more entry, whose one segment spans the mapping through the last body
//!   and whose name is a file of this process, `/proc/self/fd/N`: a memfd written then and
//!   there, an ELF file of nothing but a symbol table, one function symbol a placed body.
//!
//! What this does not give, each said in launcher.md: a file and a line a frame (that is
//! DWARF's line table, not made); a frame of a body placed after the process printed its
//! first backtrace (the standard library asks for the images once and keeps the symbols it
//! parsed); macOS (its standard library asks dyld's image list and reads Mach-O).
//!
//! A body is never taken out: the area hands no offset out twice, so a freed body's range
//! names nothing else. A file is made again only when the table grew since the last was,
//! and the last is left open (a reader may have its path and not yet have opened it): a
//! program that asks for its images again and again leaves one descriptor a growth.

#![cfg(target_os = "linux")]

use blaze_sys::Errno;
use blaze_sys::linux::fdctl::{MemfdFlags, memfd_create};
use blaze_sys::posix::proc::{Elf64_Addr, Elf64_Phdr, PF_R, PF_X, PT_LOAD};
use blaze_sys::posix::thread::{dl_iterate_phdr, dl_phdr_info};
use blaze_sys::posix::types::{c_int, c_void, size_t};
use blaze_core::lock::Lock;
use core::ffi::CStr;
use core::fmt::Write as _;

use crate::stub_wait::Line;

const SYMBOL: usize = 24;
const NAMES: &[u8] = b"\0.symtab\0.strtab\0.shstrtab\0\0\0\0\0\0";

#[cfg(target_arch = "aarch64")]
const MACHINE: u16 = 183;
#[cfg(target_arch = "x86_64")]
const MACHINE: u16 = 62;

struct Table {
    /// The code mapping's first byte and the high-water mark of placed bodies.
    base: usize,
    len: usize,
    /// Each placed body: its offset in the mapping, its length, its name.
    bodies: Vec<(u64, u64, Box<str>)>,
    /// The file of the bodies there were when it was made: its descriptor, and how many.
    file: Option<(i32, usize)>,
    /// Why no symbol file can be made, once one could not: said once, then not tried again.
    off: Option<SymbolsError>,
}

/// One table a process: a process has one launcher. Locked for a push or for the making of
/// a file, by the control thread and by a program thread that asks for the images.
static TABLE: Lock<Option<Table>> = Lock::new("launch.symbols", None);

/// One more placed body. `mapping` is the reach limit, which may exceed the actual reservation.
pub fn add(base: usize, mapping: usize, offset: u64, len: u64, name: &str) {
    let Some(end) = offset.checked_add(len) else { return };
    let Ok(end) = usize::try_from(end) else { return };
    if len == 0 || end > mapping || base.checked_add(end).is_none() {
        return;
    }
    // The lock has no poisoning: a thread that panicked under it left the table whole, as a
    // push is one call.
    let mut table = TABLE.lock();
    // alloc: the launcher's table of names, for the life of the process
    let table = table.get_or_insert_with(|| Table { base, len: 0, bodies: Vec::new(), file: None, off: None });
    if table.base != base {
        return;
    }
    table.len = table.len.max(end);
    table.bodies.push((offset, len, name.into()));
}

/// One section header.
fn section(name: u32, kind: u32, offset: u64, size: u64, link: u32, info: u32, entry: u64) -> [u8; 64] {
    let mut out = [0u8; 64];
    out[0..4].copy_from_slice(&name.to_le_bytes());
    out[4..8].copy_from_slice(&kind.to_le_bytes());
    out[24..32].copy_from_slice(&offset.to_le_bytes());
    out[32..40].copy_from_slice(&size.to_le_bytes());
    out[40..44].copy_from_slice(&link.to_le_bytes());
    out[44..48].copy_from_slice(&info.to_le_bytes());
    out[48..56].copy_from_slice(&1u64.to_le_bytes());
    out[56..64].copy_from_slice(&entry.to_le_bytes());
    out
}

/// The ELF file of `bodies`: a header, four section headers (null, `.symtab`, `.strtab`,
/// `.shstrtab`), then the three sections' bytes. Returns an empty vector if the
/// ELF name offsets or the host file length cannot represent this table.
pub fn file(bodies: &[(u64, u64, Box<str>)]) -> Vec<u8> {
    let symbols = 64 + 4 * 64 + NAMES.len();
    let Some(names) = bodies.len().checked_add(1)
        .and_then(|count| count.checked_mul(SYMBOL))
        .and_then(|bytes| symbols.checked_add(bytes))
        .filter(|&start| start < isize::MAX as usize)
    else { return Vec::new() };
    let mut strings = vec![0u8]; // alloc: the file's bytes, once a file
    let mut table = vec![0u8; SYMBOL]; // alloc: as above; the first symbol is null
    for (offset, len, name) in bodies {
        let mut symbol = [0u8; SYMBOL];
        let Ok(name_at) = u32::try_from(strings.len()) else { return Vec::new() };
        let Some(next) = strings.len().checked_add(name.len()).and_then(|n| n.checked_add(1))
        else { return Vec::new() };
        if next > isize::MAX as usize - names {
            return Vec::new();
        }
        symbol[0..4].copy_from_slice(&name_at.to_le_bytes());
        symbol[4] = 0x12; // a global function
        symbol[6..8].copy_from_slice(&0xfff1u16.to_le_bytes()); // defined: SHN_ABS
        symbol[8..16].copy_from_slice(&offset.to_le_bytes());
        symbol[16..24].copy_from_slice(&len.to_le_bytes());
        table.extend_from_slice(&symbol);
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    let mut out = vec![0u8; 64]; // alloc: as above
    out[..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    out[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    out[18..20].copy_from_slice(&MACHINE.to_le_bytes());
    out[20..24].copy_from_slice(&1u32.to_le_bytes());
    out[40..48].copy_from_slice(&64u64.to_le_bytes()); // the section headers
    out[52..54].copy_from_slice(&64u16.to_le_bytes());
    out[54..56].copy_from_slice(&56u16.to_le_bytes());
    out[58..60].copy_from_slice(&64u16.to_le_bytes());
    out[60..62].copy_from_slice(&4u16.to_le_bytes());
    out[62..64].copy_from_slice(&3u16.to_le_bytes());
    out.extend_from_slice(&[0; 64]);
    out.extend_from_slice(&section(1, 2, symbols as u64, table.len() as u64, 2, 1, SYMBOL as u64));
    out.extend_from_slice(&section(9, 3, names as u64, strings.len() as u64, 0, 0, 0));
    out.extend_from_slice(&section(17, 3, (64 + 4 * 64) as u64, 27, 0, 0, 0));
    out.extend_from_slice(NAMES);
    out.extend_from_slice(&table);
    out.extend_from_slice(&strings);
    out
}

/// Why the symbol file of placed code could not be made: the program's frames are then
/// `<unknown>`, and the launcher says so once (`symbols: off`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SymbolsError {
    /// The symbol file could not be represented or created.
    Create { errno: Errno },
    /// `write` to the memfd refused after `done` of `of` bytes.
    Write { done: usize, of: usize, errno: Errno },
    /// `write` to the memfd took nothing after `done` of `of` bytes.
    Stalled { done: usize, of: usize },
}

impl core::fmt::Display for SymbolsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let at = "(blaze-launch-rt symbols.rs)";
        match *self {
            SymbolsError::Create { errno } => write!(f, "cannot create symbol file: {errno} {at}"),
            SymbolsError::Write { done, of, errno } => {
                write!(f, "writing the symbol file refused after {done} of {of} bytes: {errno} {at}")
            }
            SymbolsError::Stalled { done, of } => {
                write!(f, "writing the symbol file took no bytes after {done} of {of} {at}")
            }
        }
    }
}

impl core::error::Error for SymbolsError {}

/// A memfd that holds `bytes`: its descriptor, left open for the life of the process.
fn kept(bytes: &[u8]) -> Result<i32, SymbolsError> {
    // Even a table with no bodies has an ELF header. Never publish an overflow sentinel.
    if bytes.is_empty() {
        return Err(SymbolsError::Create { errno: Errno::Overflow });
    }
    let file = memfd_create(blaze_sys::Path::new(c"blaze-launch-symbols"), MemfdFlags::CLOSE_ON_EXEC)
        .map_err(|errno| SymbolsError::Create { errno })?;
    let mut done = 0;
    while done < bytes.len() {
        let wrote = blaze_sys::linux::write(file.fd(), &bytes[done..])
            .map_err(|errno| SymbolsError::Write { done, of: bytes.len(), errno })?;
        if wrote == 0 {
            return Err(SymbolsError::Stalled { done, of: bytes.len() });
        }
        done += wrote;
    }
    Ok(file.into_raw())
}

/// `dl_iterate_phdr` as the program is bound to it: every image the system reports, then the
/// launcher's code mapping as one more, unless `callback` ended the walk before it. Where
/// the symbol file cannot be made (no descriptor is left), the walk ends as the system's did:
/// the program's frames are then `<unknown>`, as they are of any image whose file is gone.
///
/// # Safety
///
/// Keep the callback's context valid for the whole walk.
/// The callback must not unwind or retain the borrowed image information,
/// including its name and program headers, beyond each invocation.
pub unsafe extern "C" fn iterate(
    callback: Option<unsafe extern "C" fn(*mut dl_phdr_info, size_t, *mut c_void) -> c_int>,
    data: *mut c_void,
) -> c_int {
    let Some(callback) = callback else { return 0 };
    // SAFETY: the caller supplies the callback and context for this synchronous
    // traversal. The loader borrows both only until dl_iterate_phdr returns.
    let ended = unsafe { dl_iterate_phdr(Some(callback), data) };
    if ended != 0 {
        return ended;
    }
    let (base, len, fd) = {
        let mut guard = TABLE.lock();
        let Some(table) = guard.as_mut() else { return 0 };
        // Decided once: after the first refusal the process has no symbol file of placed code,
        // says so once, and is not asked again (no retry per backtrace).
        if table.off.is_some() {
            return 0;
        }
        let fd = match table.file {
            Some((fd, of)) if of == table.bodies.len() => fd,
            Some(_) | None => match kept(&file(&table.bodies)) {
                Ok(fd) => {
                    table.file = Some((fd, table.bodies.len()));
                    fd
                }
                Err(why) => {
                    table.off = Some(why);
                    // A full stderr pipe must not block code placement in add().
                    drop(guard);
                    // The process goes on whether or not this line could be written; the
                    // line's `write_str` never fails.
                    let mut line = Line::new();
                    drop(writeln!(line, "blaze: symbols: off ({why}): frames in placed code print as <unknown>"));
                    line.say();
                    return 0;
                }
            },
        };
        (table.base, table.len, fd)
    };
    // The image's name, on the stack for the length of the callback (which copies it).
    let mut path = [0u8; FD_PATH];
    let name = fd_path(fd, &mut path);
    // The memfd contains symbols only. No code bytes are backed by that file.
    let segment = Elf64_Phdr {
        p_type: PT_LOAD,
        p_flags: PF_R | PF_X,
        p_memsz: len as u64,
        ..Elf64_Phdr::default()
    };
    let mut info = dl_phdr_info::ZERO;
    info.dlpi_addr = base as Elf64_Addr;
    info.dlpi_name = name.as_ptr();
    info.dlpi_phdr = core::ptr::from_ref(&segment);
    info.dlpi_phnum = 1;
    // SAFETY: the caller's contract; `info` and what it points to live across the call.
    unsafe { callback(&mut info, core::mem::size_of::<dl_phdr_info>(), data) }
}

/// Room for `/proc/self/fd/` (14 bytes), a descriptor's at most 10 digits and the NUL.
const FD_PATH: usize = 32;

/// `/proc/self/fd/<fd>` as a C string in `room`: no allocation.
fn fd_path(fd: i32, room: &mut [u8; FD_PATH]) -> &CStr {
    const HEAD: &[u8] = b"/proc/self/fd/";
    room[..HEAD.len()].copy_from_slice(HEAD);
    let mut digits = [0u8; 10];
    let mut at = digits.len();
    let mut left = fd.unsigned_abs();
    loop {
        at -= 1;
        digits[at] = b'0' + (left % 10) as u8;
        left /= 10;
        if left == 0 {
            break;
        }
    }
    let end = HEAD.len() + digits.len() - at;
    room[HEAD.len()..end].copy_from_slice(&digits[at..]);
    room[end] = 0;
    // The bytes up to `end` hold no NUL (a path head and digits) and `room[end]` is one.
    match CStr::from_bytes_until_nul(&room[..=end]) {
        Ok(name) => name,
        Err(_) => unreachable!("fd_path writes one NUL, at its end"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_descriptor_path_is_its_decimal_number() {
        let mut room = [0u8; FD_PATH];
        assert_eq!(fd_path(7, &mut room).to_bytes(), b"/proc/self/fd/7");
        assert_eq!(fd_path(i32::MAX, &mut room).to_bytes(), b"/proc/self/fd/2147483647");
    }

    fn word(bytes: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
    }

    /// The file is an ELF file whose `.symtab` holds each body with its name: read back as a
    /// reader of ELF does, from the section headers.
    #[test]
    fn the_symbol_file_names_each_body_at_its_offset() {
        let bodies = [(0x40u64, 0x20u64, Box::<str>::from("app::first")), (0x80, 0x10, "app::second".into())];
        let bytes = file(&bodies);
        assert_eq!(&bytes[..4], b"\x7fELF");
        let sections = word(&bytes, 40) as usize;
        let header = |index: usize| &bytes[sections + index * 64..sections + (index + 1) * 64];
        let (symtab, strtab) = (header(1), header(2));
        assert_eq!(u32::from_le_bytes(symtab[4..8].try_into().unwrap()), 2);
        assert_eq!(u32::from_le_bytes(symtab[40..44].try_into().unwrap()), 2, "its strings are section 2");
        let (at, size) = (word(symtab, 24) as usize, word(symtab, 32) as usize);
        let strings = &bytes[word(strtab, 24) as usize..][..word(strtab, 32) as usize];
        assert_eq!(size, 3 * SYMBOL);
        assert_eq!(at + size, word(strtab, 24) as usize);
        assert_eq!(bytes.len(), at + size + strings.len());
        let mut read = Vec::new();
        for symbol in bytes[at..at + size].chunks(SYMBOL).skip(1) {
            let name = u32::from_le_bytes(symbol[0..4].try_into().unwrap()) as usize;
            let end = name + strings[name..].iter().position(|it| *it == 0).unwrap();
            read.push((word(symbol, 8), word(symbol, 16), core::str::from_utf8(&strings[name..end]).unwrap()));
        }
        assert_eq!(read, [(0x40, 0x20, "app::first"), (0x80, 0x10, "app::second")]);
    }
}
