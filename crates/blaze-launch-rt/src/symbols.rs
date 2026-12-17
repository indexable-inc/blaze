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
use blaze_sys::posix::proc::{Elf64_Phdr, PF_R, PF_X, PT_LOAD};
use blaze_sys::posix::thread::{dl_iterate_phdr, dl_phdr_info};
use blaze_sys::posix::types::{c_int, c_void, size_t};
use blaze_core::lock::Lock;
use blaze_own::{Alloc, AllocFailure, cap};
use core::ffi::CStr;
use core::fmt::Write as _;

use crate::stub_wait::Line;
use crate::table::SharedBuffer;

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
    bodies: SharedBuffer<(u64, u64, Box<str>)>,
    /// The file of the bodies there were when it was made: its descriptor, and how many.
    file: Option<(i32, usize)>,
    /// Why no symbol file can be made, once one could not: said once, then not tried again.
    off: Option<SymbolsError>,
}

/// One table a process: a process has one launcher. Locked for a push or for the making of
/// a file, by the control thread and by a program thread that asks for the images.
static TABLE: Lock<Option<Table>> = Lock::new("launch.symbols", None);

/// One more placed body. `mapping` is the reach limit, which may exceed the actual reservation.
pub fn add(base: usize, mapping: usize, offset: u64, len: u64, name: &str) -> Result<(), SymbolsError> {
    let range = SymbolsError::Range { base, mapping, offset, len };
    let end = usize::try_from(offset.checked_add(len).ok_or(range)?).map_err(|_| range)?;
    if len == 0 || end > mapping || base.checked_add(end).is_none() {
        return Err(range);
    }
    // This process-wide table outlives individual launches. The callback may run on
    // another thread, so borrow a local handle to the process heap at each access.
    let mut table = TABLE.lock();
    let table = table.get_or_insert_with(|| Table {
        base, len: 0, file: None, off: None,
        bodies: SharedBuffer::new(crate::PROCESS_ALLOC.shared()),
    });
    if table.base != base {
        // A backtrace sees only the first launcher's image.
        return Ok(());
    }
    with alloc = table.bodies.alloc() {
        table.bodies.get_mut().try_push((offset, len, name.into())).map_err(|err| SymbolsError::Allocation(err.why))?;
    }
    table.len = table.len.max(end);
    Ok(())
}

/// One section header.
fn section(out: &mut cap::Vec<u8>, name: u32, kind: u32, offset: u64, size: u64, link: u32, info: u32, entry: u64) using alloc: Alloc<'_> {
    out.extend_from_slice(&name.to_le_bytes());
    out.extend_from_slice(&kind.to_le_bytes());
    out.extend_from_slice(&[0; 16]); // flags and virtual address
    out.extend_from_slice(&offset.to_le_bytes());
    out.extend_from_slice(&size.to_le_bytes());
    out.extend_from_slice(&link.to_le_bytes());
    out.extend_from_slice(&info.to_le_bytes());
    out.extend_from_slice(&1u64.to_le_bytes());
    out.extend_from_slice(&entry.to_le_bytes());
}

/// The ELF file of `bodies`: a header, four section headers (null, `.symtab`, `.strtab`,
/// `.shstrtab`), then the three sections' bytes. Validate the full layout before
/// allocating so the symbol and name sections can go directly into the final file.
pub fn file(bodies: &[(u64, u64, Box<str>)]) -> Result<cap::Vec<u8>, SymbolsError> using alloc: Alloc<'_> {
    let symbols = 64 + 4 * 64 + NAMES.len();
    let overflow = SymbolsError::Create { errno: Errno::Overflow };
    let names = bodies.len().checked_add(1)
        .and_then(|count| count.checked_mul(SYMBOL))
        .and_then(|bytes| symbols.checked_add(bytes))
        .ok_or(overflow)?;
    let mut strings = 1usize;
    for (_, _, name) in bodies {
        strings = strings.checked_add(name.len()).and_then(|n| n.checked_add(1)).ok_or(overflow)?;
    }
    let total = names.checked_add(strings).ok_or(overflow)?;
    let mut owner = crate::guarded::guard(cap::Vec::try_with_capacity(total).map_err(SymbolsError::Allocation)?, alloc);
    let out = &mut owner.get_mut().0;
    out.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    out.extend_from_slice(&[0; 8]);
    out.extend_from_slice(&3u16.to_le_bytes()); // ET_DYN
    out.extend_from_slice(&MACHINE.to_le_bytes());
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&[0; 16]); // entry and program headers
    out.extend_from_slice(&64u64.to_le_bytes()); // the section headers
    out.extend_from_slice(&[0; 4]); // flags
    for field in [64u16, 56, 0, 64, 4, 3] {
        out.extend_from_slice(&field.to_le_bytes());
    }
    out.extend_from_slice(&[0; 64]);
    section(out, 1, 2, crate::wide(symbols), crate::wide(names - symbols), 2, 1, crate::wide(SYMBOL));
    section(out, 9, 3, crate::wide(names), crate::wide(strings), 0, 0, 0);
    section(out, 17, 3, 64 + 4 * 64, 27, 0, 0, 0);
    out.extend_from_slice(NAMES);
    out.extend_from_slice(&[0; SYMBOL]); // null symbol
    let mut name_at = 1usize;
    for (offset, len, name) in bodies {
        out.extend_from_slice(&u32::try_from(name_at).map_err(|_| overflow)?.to_le_bytes());
        out.extend_from_slice(&[0x12, 0]); // global function, default visibility
        out.extend_from_slice(&0xfff1u16.to_le_bytes()); // SHN_ABS
        out.extend_from_slice(&offset.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        name_at += name.len() + 1; // bounded by strings above
    }
    out.push(0);
    for (_, _, name) in bodies {
        out.extend_from_slice(name.as_bytes());
        out.push(0);
    }
    Ok(owner.dismiss().0)
}

/// Why the symbol file of placed code could not be made: the program's frames are then
/// `<unknown>`, and the launcher says so once (`symbols: off`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SymbolsError {
    Range { base: usize, mapping: usize, offset: u64, len: u64 },
    Allocation(AllocFailure),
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
            SymbolsError::Range { base, mapping, offset, len } => {
                write!(f, "invalid symbol range {offset}+{len} in mapping {base:#x}+{mapping} {at}")
            }
            SymbolsError::Allocation(why) => write!(f, "symbol allocation failed: {why} {at}"),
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

/// A memfd that holds the symbol file, left open for the life of the process.
fn kept(bodies: &SharedBuffer<(u64, u64, Box<str>)>) -> Result<i32, SymbolsError> {
    let alloc = bodies.alloc();
    let image = with alloc = alloc { crate::guarded::guard(file(bodies.as_slice())?, alloc) };
    let bytes = image.as_slice();
    let file = memfd_create(blaze_sys::Path::new(c"blaze-launch-symbols"), MemfdFlags::CLOSE_ON_EXEC)
        .map_err(|errno| SymbolsError::Create { errno })?;
    let mut rest = bytes;
    while !rest.is_empty() {
        let done = bytes.len() - rest.len();
        let wrote = blaze_sys::linux::write(file.fd(), rest)
            .map_err(|errno| SymbolsError::Write { done, of: bytes.len(), errno })?;
        if wrote == 0 {
            return Err(SymbolsError::Stalled { done, of: bytes.len() });
        }
        rest = rest.get(wrote..).ok_or(SymbolsError::Write { done, of: bytes.len(), errno: Errno::Overflow })?;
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
            Some((fd, of)) if of == table.bodies.as_slice().len() => fd,
            Some(_) | None => match kept(&table.bodies) {
                Ok(fd) => {
                    table.file = Some((fd, table.bodies.as_slice().len()));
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
    let Ok(name) = fd_path(fd, &mut path) else {
        Line::new().text("blaze: could not encode symbol descriptor path\n").say();
        return 0;
    };
    // The memfd contains symbols only. No code bytes are backed by that file.
    let segment = Elf64_Phdr {
        p_type: PT_LOAD,
        p_flags: PF_R | PF_X,
        p_memsz: crate::wide(len),
        ..Elf64_Phdr::default()
    };
    let mut info = dl_phdr_info::ZERO;
    info.dlpi_addr = crate::wide(base);
    info.dlpi_name = name.as_ptr();
    info.dlpi_phdr = core::ptr::from_ref(&segment);
    info.dlpi_phnum = 1;
    // SAFETY: the caller's contract; `info` and what it points to live across the call.
    unsafe { callback(&mut info, core::mem::size_of::<dl_phdr_info>(), data) }
}

/// Same scratch buffer as the native loader, with room for the terminal NUL.
const FD_PATH: usize = 48;

fn fd_path(fd: i32, room: &mut [u8; FD_PATH]) -> Result<&CStr, Errno> {
    let end = crate::native_lib::format_proc_fd_path(fd, room).ok_or(Errno::Overflow)?.len();
    *room.get_mut(end).ok_or(Errno::Overflow)? = 0;
    CStr::from_bytes_with_nul(room.get(..=end).ok_or(Errno::Overflow)?).map_err(|_| Errno::Inval)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_descriptor_path_is_its_decimal_number() {
        let mut room = [0u8; FD_PATH];
        assert_eq!(fd_path(7, &mut room).expect("descriptor path").to_bytes(), b"/proc/self/fd/7");
        assert_eq!(fd_path(i32::MAX, &mut room).expect("descriptor path").to_bytes(), b"/proc/self/fd/2147483647");
    }

    fn word(bytes: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
    }

    /// The file is an ELF file whose `.symtab` holds each body with its name: read back as a
    /// reader of ELF does, from the section headers.
    #[test]
    fn the_symbol_file_names_each_body_at_its_offset() {
        let bodies = [(0x40u64, 0x20u64, Box::<str>::from("app::first")), (0x80, 0x10, "app::second".into())];
        let alloc = blaze_own::testing::heap().alloc();
        let image = with alloc = alloc { crate::guarded::guard(file(&bodies).expect("symbol file"), alloc) };
        let bytes = image.as_slice();
        assert_eq!(&bytes[..4], b"\x7fELF");
        let sections = usize::from_ne_bytes(word(bytes, 40).to_ne_bytes());
        let header = |index: usize| &bytes[sections + index * 64..sections + (index + 1) * 64];
        let (symtab, strtab) = (header(1), header(2));
        assert_eq!(u32::from_le_bytes(symtab[4..8].try_into().unwrap()), 2);
        assert_eq!(u32::from_le_bytes(symtab[40..44].try_into().unwrap()), 2, "its strings are section 2");
        let field = |row: &[u8], at| usize::from_ne_bytes(word(row, at).to_ne_bytes());
        let (at, size) = (field(symtab, 24), field(symtab, 32));
        let strings = &bytes[field(strtab, 24)..][..field(strtab, 32)];
        assert_eq!(size, 3 * SYMBOL);
        assert_eq!(at + size, field(strtab, 24));
        assert_eq!(bytes.len(), at + size + strings.len());
        for (symbol, (offset, len, text)) in bytes[at..at + size].chunks(SYMBOL).skip(1).zip(&bodies) {
            let name = blaze_own::blaze_int::idx(u32::from_le_bytes(symbol[0..4].try_into().unwrap()));
            let end = name + strings[name..].iter().position(|it| *it == 0).unwrap();
            assert_eq!((word(symbol, 8), word(symbol, 16), &strings[name..end]), (*offset, *len, text.as_bytes()));
        }
    }
}
