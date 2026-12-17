//! [`Loaded`]: the records of a running program, and where what they name lives.
//!
//! The daemon sends each record's bytes ([`Records::record`]) before the message that names
//! it; a record is checked against its id (the BLAKE3 hash of its bytes) when it arrives and
//! kept until the next edit or definition of statics was carried out. Placing a function's
//! record (`blaze_launch::place`) needs an address for every place it names; this is where
//! each comes from, and where it lives for the life of the process:
//!
//! | a record names | it is | where |
//! |---|---|---|
//! | a function | its slot's word (a call) or entry thunk (its address) | the launcher's one mapping, before the code area (`drive`) |
//! | its own data: a string, a constant, a vtable | placed once a process by the datum's id and **never freed**: the program may keep its address past the body that named it | the data mapping ([`sys::Data`]) |
//! | a static | its memory, given when the daemon defines it ([`Records::statics`]), with its initial value; one address for the life of the process | the data mapping |
//! | a thread-local static | a [`tls::Var`]; each thread's copy is made on first touch (`tls`) | the launcher's heap |
//! | an outside symbol | `dlsym` of its name in the process, asked once a name; a symbol that is not there is a refusal naming it (a weak one is 0) | the system's libraries |
//!
//! Nothing here is linked, so nothing is ever moved: an address handed to code is good until
//! the process ends. What is given back is a freed body's unwind entry
//! ([`Records::forget`]); its bytes in the data mapping are not reused (some 100 bytes a
//! body version).
//!
//! Code reaches data only through absolute addresses in its record's pool (tier 0 code
//! takes every data address from its GOT), so the data mapping may lie anywhere.

use std::collections::BTreeMap;
use std::ffi::CString;

use blaze_launch::image::{Bases, Image, StaticAt};
use blaze_launch::place::{self, Bound};
use blaze_launch::record::{Place as Named, Record, What};
use blaze_launch::wire::{self, Arch, RecordId};
use blaze_launch::{KEPT, Slot};
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, cap};

use crate::drive::{Place, Records};
use crate::guarded::{Guarded, guard};
use crate::sys::Data;
use crate::{tls, unwind, wide};

#[cfg(target_arch = "aarch64")]
const TLS_THUNK: unsafe extern "C" fn() = tls::thunk;

/// The address space reserved for a program's data: 4 GiB, committed as it is written.
pub const DATA: usize = 1 << 32;

#[cfg(target_arch = "aarch64")]
const ARCH: Arch = Arch::Aarch64;
#[cfg(target_arch = "x86_64")]
const ARCH: Arch = Arch::X86_64;

/// A static of the program, by its number.
#[derive(Clone, Copy)]
enum Static {
    /// Its address in the data mapping.
    At(u64),
    /// A thread-local: its [`tls::Var`], which lives as long as the process.
    Tls(*const tls::Var),
}

/// What is known of a body a thread can be in: what a backtrace and the unwinder ask.
struct Body {
    len: u64,
    name: Box<str>,
    /// Its unwind entry's address in the data mapping and its FDE's offset in it, once
    /// registered.
    frame: Option<(usize, usize)>,
    registered: bool,
}

/// The records of a running program. See the module's documentation.
pub struct Loaded {
    // A `BTreeMap` by content id, here and below: the launcher takes no hasher crate (it is
    // to be a small binary on bstd), and no order of these maps reaches any output.
    /// The records given and not yet used, by id.
    held: BTreeMap<[u8; 32], Box<[u8]>>,
    data: Data,
    /// Where each datum placed so far is, by its id.
    placed: BTreeMap<[u8; 32], u64>,
    /// Wire numbers may be sparse. Allocate only for definitions received.
    statics: BTreeMap<u32, Static>,
    /// The outside symbols asked for so far: the address, or `None` for one that is not in
    /// the process.
    externs: BTreeMap<Box<str>, Option<u64>>,
    /// How many thread-local statics are defined: the next one's place in a thread's table.
    thread_locals: usize,
    /// By the address a body begins at.
    bodies: BTreeMap<u64, Body>,
    /// One datum's or static's bytes on their way into the data mapping.
    scratch: crate::table::SharedBuffer<u8>,
}

// SAFETY: the raw pointers in `statics` are to `tls::Var`s this value leaked: plain data
// that lives as long as the process and is never written again, so they may be read from
// whichever thread owns the `Loaded`.
unsafe impl Send for Loaded {}

/// The hex of an id's first bytes, as a refusal names a record.
fn short(id: &[u8; 32]) -> String {
    let [a, b, c, d, e, f, ..] = *id;
    blaze_hex::Hex(&[a, b, c, d, e, f]).to_string()
}

impl Loaded {
    /// Reserves the program's data mapping ([`DATA`] bytes). No record is held and no static defined.
    pub fn new() -> Result<Loaded, String> {
        Loaded::new_with_data_bytes(DATA)
    }

    /// Reserves a data mapping of `data_bytes` bytes (rounded up by the caller to page granularity).
    pub(crate) fn new_with_data_bytes(data_bytes: usize) -> Result<Loaded, String> {
        let data = Data::map(data_bytes).map_err(|why| why.to_string())?;
        Ok(Loaded {
            held: BTreeMap::new(),
            data,
            placed: BTreeMap::new(),
            statics: BTreeMap::new(),
            externs: BTreeMap::new(),
            thread_locals: 0,
            bodies: BTreeMap::new(),
            scratch: crate::table::SharedBuffer::new(crate::PROCESS_ALLOC.shared()),
        })
    }

    /// Pre-binds an external symbol address so subsequent `CodeRecord` relocations resolve `name`
    /// to `address` without falling back to `dlsym`.
    pub(crate) fn insert_extern(&mut self, name: &str, address: Option<u64>) {
        self.externs.insert(name.into(), address);
    }

    /// Deregisters all remaining unwind frames and unmaps the underlying `sys::Data` reservation.
    ///
    /// # Safety
    /// Caller guarantees no thread is currently executing inside, unwinding through, or holding
    /// live pointers into any code or data managed by this `Loaded` instance.
    // SAFETY: consuming self permits one cleanup pass. Caller quiescence keeps
    // the unwind registry and data unused during that pass.
    pub(crate) unsafe fn release(mut self) {
        for (_, body) in core::mem::take(&mut self.bodies) {
            if let (Some((entry, fde)), true) = (body.frame, body.registered) {
                // SAFETY: each registered entry was registered once in `placed` and is
                // deregistered once here while zero threads can unwind through it.
                unsafe { unwind::deregister(entry, fde) };
            }
        }
        // SAFETY: caller guarantees zero live references into `self.data`.
        unsafe { self.data.release() };
    }

    /// The body a program counter or return address `at` is in, when one a thread can be in
    /// holds it: where it begins, and its name.
    pub fn named(&self, at: u64) -> Option<(u64, &str)> {
        let (start, body) = self.bodies.range(..=at).next_back()?;
        (at - start <= body.len).then(|| (*start, &*body.name))
    }

    /// The address of the outside symbol `name`, asked of the process once.
    fn outside(externs: &mut BTreeMap<Box<str>, Option<u64>>, name: &str) -> Option<u64> {
        if let Some(known) = externs.get(name) {
            return *known;
        }
        let found = own(name).or_else(|| {
            let cname = CString::new(name).ok()?;
            // On pure-JIT Linux GNU runs (no guest native `.so`), bind glibc `libc_nonshared.a`
            // wrappers against `GUEST_DSO_HANDLE` BEFORE `dlsym(RTLD_DEFAULT, ...)`.
            #[cfg(all(target_os = "linux", target_env = "gnu"))]
            if let Some(jit) = crate::native_lib::jit_glibc_nonshared(name) {
                return Some(jit);
            }
            // SAFETY: `RTLD_DEFAULT` searches the loaded images in load order and `cname` is a live C string.
            let at = unsafe { blaze_sys::posix::thread::dlsym(blaze_sys::posix::thread::RTLD_DEFAULT, cname.as_ptr()) };
            crate::native_lib::dlsym_addr(at)
        });
        externs.insert(name.into(), found);
        found
    }

    /// What each place of `record` is in this process, the numbers of its function and
    /// static places taken from `refs` in order.
    fn bounds<'a>(
        record: &Record<'_>,
        refs: wire::List<'_, u32>,
        place: Place,
        statics: &BTreeMap<u32, Static>,
        externs: &mut BTreeMap<Box<str>, Option<u64>>,
    ) -> Result<Guarded<'a, cap::Vec<Bound>>, String> using alloc: Alloc<'a> {
        if refs.len() != record.numbered() {
            // alloc: an error
            return Err(format!(
                "`{}` names {} functions and statics and its bind gives {} numbers",
                record.name,
                record.numbered(),
                refs.len()
            ));
        }
        let mut refs = refs.iter();
        // alloc: one function's places, for the length of its placement
        let mut bounds = guard(cap::Vec::try_with_capacity(record.places.len())
            .map_err(|why| format!("places of `{}`: {why}", record.name))?, alloc);
        for named in record.places.iter() {
            // The count was checked above: each numbered place has its number.
            let mut number = || refs.next().ok_or_else(|| format!("`{}`: missing numbered reference", record.name));
            bounds.get_mut().0.push(match named {
                Named::Function => {
                    let slot = Slot(number()?);
                    match (place.word(slot), place.thunk(slot)) {
                        (Some(word), Some(thunk)) => Bound::Function { word, thunk },
                        (None, _) | (Some(_), None) => {
                            // alloc: an error
                            return Err(format!(
                                "`{}` names slot {}, and {} are declared",
                                record.name, slot.0, place.slots
                            ));
                        }
                    }
                }
                Named::Static => {
                    let number = number()?;
                    match statics.get(&number).copied() {
                        Some(Static::At(address)) => Bound::At(address),
                        #[cfg(target_arch = "aarch64")]
                        Some(Static::Tls(var)) => {
                            // SAFETY: TLS_THUNK is a thin C function pointer.
                            Bound::Tls { thunk: unsafe { crate::fn_address(TLS_THUNK) }, arg: wide(var.expose_provenance()) }
                        }
                        #[cfg(not(target_arch = "aarch64"))]
                        Some(Static::Tls(_)) => {
                            // alloc: an error
                            return Err(format!(
                                "`{}` names thread-local static {number}, and the launcher \
                                 has no thread-locals on this instruction set yet",
                                record.name
                            ));
                        }
                        None => {
                            // alloc: an error
                            return Err(format!(
                                "`{}` names static {number}, which the daemon has not defined",
                                record.name
                            ));
                        }
                    }
                }
                Named::Extern(name) => match Loaded::outside(externs, name) {
                    Some(address) => Bound::At(address),
                    None => {
                        // alloc: an error
                        return Err(format!(
                            "`{}` names the outside symbol `{name}`, which no library of \
                             this process defines",
                            record.name
                        ));
                    }
                },
                Named::Weak(name) => Bound::At(Loaded::outside(externs, name).unwrap_or(0)),
            });
        }
        Ok(bounds)
    }

    /// Places the data of `record` that are not placed yet, and gives every datum's address.
    fn data_of<'a>(
        record: &Record<'_>,
        bounds: &[Bound],
        data: &mut Data,
        placed: &mut BTreeMap<[u8; 32], u64>,
        scratch: &mut crate::table::SharedBuffer<u8>,
    ) -> Result<Guarded<'a, cap::Vec<u64>>, String> using alloc: Alloc<'a> {
        // alloc: one record's data addresses, for the length of its placement
        let mut addresses = guard(cap::Vec::try_with_capacity(record.data.len())
            .map_err(|why| format!("data addresses of `{}`: {why}", record.name))?, alloc);
        let scratch_alloc = scratch.alloc();
        for datum in record.data.iter() {
            if let Some(address) = placed.get(&datum.id) {
                addresses.get_mut().0.push(*address);
                continue;
            }
            place::place_datum(&datum, bounds, addresses.as_slice(), &mut (scratch.get_mut(), scratch_alloc))
                .map_err(|why| format!("a datum of `{}`: {why}", record.name))?;
            let address = data
                .reserve(scratch.as_slice().len(), idx(datum.align))
                .and_then(|address| data.fill(address, scratch.as_slice()).map(|()| address))
                .map_err(|why| format!("a datum of `{}`: {why}", record.name))?;
            placed.insert(datum.id, wide(address));
            addresses.get_mut().0.push(wide(address));
        }
        Ok(addresses)
    }

    /// The record `id`, held: decoded, and for this machine.
    fn held<'a>(held: &'a BTreeMap<[u8; 32], Box<[u8]>>, id: &RecordId) -> Result<Record<'a>, String> {
        let Some(bytes) = held.get(&id.0) else {
            // alloc: an error
            return Err(format!("record {} was not given before the message that names it", short(&id.0)));
        };
        let record = Record::decode(bytes).map_err(|why| format!("record {}: {why}", short(&id.0)))?;
        if record.arch != ARCH {
            // alloc: an error
            return Err(format!("`{}` is code for {:?}, and this machine is {ARCH:?}", record.name, record.arch));
        }
        Ok(record)
    }
}

/// The symbols a record may name that the launcher itself defines: the one table
/// ([`crate::signals::own`]) on the launcher's path.
fn own(name: &str) -> Option<u64> {
    crate::signals::own(name, crate::signals::Path::Launcher)
}

/// Walk one DWARF call-frame program without borrowing operands from the next
/// record. Expression blocks are opaque here, but must fit in their entirety.
fn check_cfi(bytes: &[u8]) -> Result<(), String> {
    let unsigned = |at: &mut usize| blaze_leb128::read_u64(bytes, at)
        .map_err(|why| format!("invalid CFI ULEB128: {why}"));
    let mut at = 0;
    while let Some(&op) = bytes.get(at) {
        at += 1;
        let width = match op {
            // nop, remember/restore state, advance_loc and restore
            0x00 | 0x0a | 0x0b | 0x40..=0x7f | 0xc0..=0xff => 0,
            #[cfg(target_arch = "aarch64")]
            0x2c | 0x2d => 0, // negate_ra_state_with_pc, negate_ra_state
            0x01 => 8, // set_loc uses the entry's absolute pointer encoding
            0x02 => 1,
            0x03 => 2,
            0x04 => 4,
            0x06..=0x08 | 0x0d | 0x0e | 0x2e | 0x80..=0xbf => {
                unsigned(&mut at)?;
                0
            }
            0x05 | 0x09 | 0x0c | 0x14 | 0x2f => {
                unsigned(&mut at)?;
                unsigned(&mut at)?;
                0
            }
            0x11..=0x13 | 0x15 => {
                if op != 0x13 {
                    unsigned(&mut at)?;
                }
                blaze_leb128::read_i64(bytes, &mut at)
                    .map_err(|why| format!("invalid CFI SLEB128: {why}"))?;
                0
            }
            0x0f | 0x10 | 0x16 => {
                if op != 0x0f {
                    unsigned(&mut at)?;
                }
                usize::from_ne_bytes(unsigned(&mut at)?.to_ne_bytes())
            }
            _ => return Err(format!("unknown CFI opcode {op:#x}")),
        };
        if width > bytes.len() - at {
            return Err("truncated CFI operand".to_owned());
        }
        at += width;
    }
    Ok(())
}

/// Image decoding bounds the FDE header only. Before handing a rebased entry to
/// the system unwinder, check the extent and links written by frame::write_entry.
fn image_frame(data: &[u8], entry: usize, fde: usize, start: u64, len: u64) -> Option<&[u8]> {
    let bytes = data.get(entry..)?;
    let word = |bytes: &[u8]| Some(idx(u32::from_le_bytes(*bytes.first_chunk::<4>()?)));
    if entry % 8 != 0 || fde % 8 != 0 || fde < 24 || word(bytes)?.checked_add(4)? != fde
        || word(bytes.get(4..)?)? != 0
    {
        return None;
    }
    // Native unwinders scan the augmentation string and LEB fields without
    // a slice bound. Accept only the two absolute-pointer layouts we emit.
    let cie = bytes.get(8..fde)?;
    let (header, personality) = if let Some(rest) = cie.strip_prefix(b"\x01zPLR\0") {
        (rest, true)
    } else {
        (cie.strip_prefix(b"\x01zR\0")?, false)
    };
    let mut at = 0;
    if blaze_leb128::read_u32(header, &mut at).is_err() || blaze_leb128::read_i32(header, &mut at).is_err() {
        return None;
    }
    let aug = header.get(at + 1..)?; // one return register byte
    let initial = if personality {
        if !aug.starts_with(&[11, 0]) || aug.get(10..12)? != [0, 0] {
            return None;
        }
        aug.get(12..)?
    } else {
        aug.strip_prefix(&[1, 0])?
    };
    if check_cfi(initial).is_err() {
        return None;
    }
    let record = bytes.get(fde..)?;
    let end = word(record)?.checked_add(4)?;
    if end < 32 || end % 8 != 0 || word(record.get(end..)?)? != 0
        || word(record.get(4..)?)? != fde.checked_add(4)?
        || record.get(8..16)? != start.to_le_bytes()
    {
        return None;
    }
    let span = u64::from_le_bytes(*record.get(16..)?.first_chunk::<8>()?);
    if span == 0 || span > len || start.checked_add(span).is_none() {
        return None;
    }
    let aug_len = if personality { 8 } else { 0 };
    if *record.get(24)? != aug_len || check_cfi(record.get(25 + usize::from(aug_len)..end)?).is_err() {
        return None;
    }
    bytes.get(..fde.checked_add(end)?.checked_add(4)?)
}

impl Records for Loaded {
    fn record(&mut self, id: RecordId, bytes: &[u8]) -> Result<(), String> {
        let hash = blaze_blake3::hash(bytes);
        if hash != id.0 {
            // alloc: an error
            return Err(format!(
                "the bytes given as record {} hash to {}",
                short(&id.0),
                short(&hash)
            ));
        }
        // alloc: the record's bytes, kept until the message that names it was carried out
        self.held.insert(id.0, Box::from(bytes));
        Ok(())
    }

    fn statics(&mut self, defs: &[wire::StaticDef<'_>], place: Place) -> Result<(), String> {
        let Loaded { held, data, placed, statics, externs, thread_locals, scratch, .. } = self;
        // Every static's memory first, so that their values may name one another.
        for def in defs {
            let record = Loaded::held(held, &def.record)?;
            let What::Static { thread_local, .. } = record.what else {
                // alloc: an error
                return Err(format!("static {} is defined by `{}`, a function's record", def.number, record.name));
            };
            if statics.contains_key(&def.number) {
                // alloc: an error
                return Err(format!("static {} (`{}`) is defined twice", def.number, record.name));
            }
            let (Ok(size), align) = (usize::try_from(record.size), idx(record.align)) else {
                // alloc: an error
                return Err(format!("`{}` is {} bytes, past the address space", record.name, record.size));
            };
            statics.insert(def.number, match thread_local {
                false => {
                    let address = data
                        .reserve(size, align)
                        .map_err(|why| format!("the static `{}`: {why}", record.name))?;
                    Static::At(wide(address))
                }
                true => {
                    if core::alloc::Layout::from_size_align(size.max(1), align).is_err() {
                        return Err(format!("invalid thread-local layout for `{}`", record.name));
                    }
                    tls::key().map_err(|errno| {
                        format!("pthread_key_create for the program's thread-locals failed with errno {errno}")
                    })?;
                    // The initial bytes are filled in below, once every static has its
                    // address; the copy they are in lives as long as the process.
                    // alloc: one `Var` a thread-local static, leaked: threads read it for
                    // as long as the process runs.
                    // Keep writable provenance through the second pass. Coercing a
                    // leaked &mut directly to *const can introduce a shared reborrow.
                    let var = Box::into_raw(Box::new(tls::Var {
                        index: *thread_locals,
                        size,
                        align,
                        init: core::ptr::NonNull::<u8>::dangling().as_ptr(),
                        init_len: 0,
                    }));
                    *thread_locals += 1;
                    Static::Tls(var)
                }
            });
        }
        for def in defs {
            let record = Loaded::held(held, &def.record)?;
            let alloc = scratch.alloc();
            let bounds = with alloc = alloc { Loaded::bounds(&record, def.refs, place, statics, externs)? };
            let bounds = bounds.as_slice();
            let addresses = with alloc = alloc { Loaded::data_of(&record, bounds, data, placed, scratch)? };
            // The decoder bounds fixups by the supplied bytes. An all-zero
            // static has none and its mapping or TLS copy is already zeroed.
            if !record.bytes.is_empty() {
                place::place_static(&record, bounds, addresses.as_slice(), &mut (scratch.get_mut(), alloc))
                    .map_err(|why| format!("the static `{}`: {why}", record.name))?;
            }
            match statics.get(&def.number).copied()
                .ok_or_else(|| format!("missing allocation for static {}", def.number))?
            {
                // Zeroes are what the mapping holds already.
                Static::At(address) if !record.bytes.is_empty() => data
                    .fill(usize::from_ne_bytes(address.to_ne_bytes()), scratch.as_slice())
                    .map_err(|why| format!("the static `{}`: {why}", record.name))?,
                Static::At(_) => {}
                Static::Tls(var) if !record.bytes.is_empty() => {
                    // alloc: a thread-local's initial bytes, leaked beside its `Var`
                    let init: &'static [u8] = Box::leak(Box::from(scratch.as_slice())); // clone: the bytes kept for the life of the process
                    // SAFETY: `var` is the `Var` leaked above for this static and not yet
                    // handed to any code (its record's binds come after this message), so
                    // this thread alone has it; it is written here once.
                    unsafe {
                        (*var.cast_mut()).init = init.as_ptr();
                        (*var.cast_mut()).init_len = init.len();
                    }
                }
                Static::Tls(_) => {}
            }
        }
        Ok(())
    }

    fn code(
        &mut self,
        bind: &wire::Bind<'_>,
        at: Place,
        into: &mut Vec<u8>,
    ) -> Result<(), String> {
        let Loaded { held, data, placed, statics, externs, bodies, scratch, .. } = self;
        let record = Loaded::held(held, &bind.record)?;
        // Pool padding can turn a partial instruction into a full-sized reservation.
        // Validate the unpadded entry and the actual placement chosen from the wire bind.
        let instruction = match record.arch {
            Arch::Aarch64 => 4,
            Arch::X86_64 => 1,
        };
        if record.size < instruction {
            return Err(format!("`{}` has {} bytes, too short for an entry instruction", record.name, record.size));
        }
        let align = u64::from(record.align).max(instruction);
        if at.at % align != 0 {
            return Err(format!("`{}` entry at {:#x} requires alignment {align}", record.name, at.at));
        }
        let padded = record.size.checked_next_multiple_of(8)
            .ok_or_else(|| format!("`{}`: code alignment overflows", record.name))?;
        let pool = place::pool(&record, KEPT).map_err(|why| format!("`{}`: {why}", record.name))?;
        if pool.len > padded && at.at % 8 != 0 {
            return Err(format!("`{}`: unaligned word pool at code base {:#x}", record.name, at.at));
        }
        if at.at.checked_add(pool.len).is_none() || bodies.contains_key(&at.at) {
            return Err(format!("`{}`: overflowing or duplicate body at {:#x}", record.name, at.at));
        }
        if pool.len != bind.len {
            // alloc: an error
            return Err(format!(
                "`{}` is {} bytes placed, and its bind says {}",
                record.name, pool.len, bind.len
            ));
        }
        let alloc = scratch.alloc();
        let bounds = with alloc = alloc { Loaded::bounds(&record, bind.refs, at, statics, externs)? };
        let bounds = bounds.as_slice();
        let addresses = with alloc = alloc { Loaded::data_of(&record, bounds, data, placed, scratch)? };
        let addresses = addresses.as_slice();
        place::place(&record, &pool, at.at, bounds, addresses, into)
            .map_err(|why| format!("`{}`: {why}", record.name))?;
        let frame = match &record.unwind {
            None => None,
            Some(entry) => {
                // Check the original streams before frame padding can complete
                // an otherwise truncated last operand.
                check_cfi(entry.cie).map_err(|why| format!("`{}`: CIE: {why}", record.name))?;
                check_cfi(entry.fde).map_err(|why| format!("`{}`: FDE: {why}", record.name))?;
                let address = |bound: &Bound| match bound {
                    Bound::Function { thunk, .. } => Some(*thunk),
                    Bound::At(_) | Bound::Tls { .. } => None,
                };
                let personality = match entry.personality {
                    Some(it) => Some(bounds.get(idx(it)).and_then(address)
                        .ok_or_else(|| format!("`{}`: invalid personality function {it}", record.name))?),
                    None => None,
                };
                let lsda = match entry.lsda {
                    Some(it) => Some(*addresses.get(idx(it))
                        .ok_or_else(|| format!("`{}`: missing LSDA datum {it}", record.name))?),
                    None => None,
                };
                let fde = unwind::entry(entry, at.at, record.size, personality, lsda, &mut (scratch.get_mut(), alloc))
                    .map_err(|why| format!("`{}`: its unwind entry: {why}", record.name))?;
                let address = data
                    .reserve(scratch.as_slice().len(), 8)
                    .and_then(|address| data.fill(address, scratch.as_slice()).map(|()| address))
                    .map_err(|why| format!("`{}`: its unwind entry: {why}", record.name))?;
                Some((address, fde))
            }
        };
        // Named before it is placed: a backtrace can only ask once a thread is in it.
        // Not on macOS: its standard library asks dyld's image list (`symbols`).
        #[cfg(target_os = "linux")]
        crate::symbols::add(
            usize::from_ne_bytes(at.words.to_ne_bytes()), crate::bzex::REACH_BYTES,
            at.at.checked_sub(at.words).ok_or("code precedes the slot table")?, bind.len, record.name,
        ).map_err(|why| why.to_string())?;
        let body = Body { len: bind.len, name: record.name.into(), frame, registered: false };
        bodies.insert(at.at, body);
        Ok(())
    }

    fn placed(&mut self, at: u64, len: u64) -> Result<(), String> {
        let Some(body) = self.bodies.get_mut(&at) else {
            // alloc: an error
            return Err(format!("the code at {at:#x} was placed and no record was asked for it"));
        };
        if body.len != len {
            return Err(format!("body at {at:#x} needs {} bytes, placed {len}", body.len));
        }
        if let (Some((entry, fde)), false) = (body.frame, body.registered) {
            #[cfg(target_os = "macos")]
            if entry.checked_add(fde).is_none() {
                return Err(format!("unwind FDE at {entry:#x} + {fde:#x} overflows for body {at:#x}"));
            }
            // SAFETY: code and image reserve private aligned entries, retained
            // through deregistration. Driver places the matching trusted guest
            // body before publication. The flag prevents duplicate registration.
            unsafe { unwind::register(entry, fde) };
            body.registered = true;
        }
        Ok(())
    }

    fn release(&mut self) {
        self.held.clear();
    }

    fn static_at(&self, number: u32) -> Option<usize> {
        match self.statics.get(&number).copied() {
            Some(Static::At(address)) => Some(usize::from_ne_bytes(address.to_ne_bytes())),
            Some(Static::Tls(_)) | None => None,
        }
    }

    fn image(&mut self, image: &mut Image, place: Place, area: u64) -> Result<(), String> {
        let alloc = self.scratch.alloc();
        let Loaded { held, data, placed, statics, externs, thread_locals, bodies, .. } = self;
        if data.used() != 0 || !statics.is_empty() || !bodies.is_empty() || !held.is_empty() {
            return Err("these records hold a program already: an image is a launcher's start".to_owned()); // alloc: an error
        }
        // The data's bytes are the mapping's first: an offset in the image is an offset here.
        let base = data
            .reserve(image.data.len(), 1)
            .map_err(|why| format!("the image's data: {why}"))?;
        if base != data.base() {
            // alloc: an error
            return Err(format!("the image's data was given {base:#x}, which is not the mapping's first byte"));
        }
        // alloc (each list below): once a process, for the length of this call
        let mut outside = with alloc = alloc {
            guard(cap::Vec::try_with_capacity(image.outside.len())
                .map_err(|why| format!("image outside symbols: {why}"))?, alloc)
        };
        for (name, weak) in &image.outside {
            let address = match (Loaded::outside(externs, name), *weak) {
                (Some(address), _) => address,
                (None, true) => 0,
                (None, false) => {
                    // alloc: an error
                    return Err(format!(
                        "the program names the outside symbol `{name}`, which no library of this process defines"
                    ));
                }
            };
            with alloc = alloc { outside.get_mut().0.push(address); }
        }
        #[cfg(not(target_arch = "aarch64"))]
        if !image.tls.is_empty() {
            return Err("the image has thread-local statics, and the launcher has none on this instruction set yet".to_owned()); // alloc: an error
        }
        let (mut vars, mut args) = with alloc = alloc {
            let vars = guard(cap::Vec::<*const tls::Var>::try_with_capacity(image.tls.len())
                .map_err(|why| format!("image TLS descriptors: {why}"))?, alloc);
            let args = guard(cap::Vec::try_with_capacity(image.tls.len())
                .map_err(|why| format!("image TLS arguments: {why}"))?, alloc);
            (vars, args)
        };
        for var in &image.tls {
            tls::key().map_err(|errno| {
                format!("pthread_key_create for the program's thread-locals failed with errno {errno}")
            })?;
            let (Ok(size), Ok(align), Ok(init_len)) =
                (usize::try_from(var.size), usize::try_from(var.align), usize::try_from(var.init_len))
            else {
                return Err("a thread-local of the image is past the address space".to_owned()); // alloc: an error
            };
            if init_len > size || core::alloc::Layout::from_size_align(size.max(1), align).is_err()
                || var.init.checked_add(var.init_len).is_none_or(|end| end > wide(image.data.len()))
            {
                return Err("invalid image thread-local layout or initializer range".to_owned());
            }
            let init = core::ptr::NonNull::<u8>::dangling().as_ptr().cast_const();
            // alloc: one `Var` a thread-local static, leaked: threads read it for as long
            // as the process runs.
            let var = Box::into_raw(Box::new(tls::Var { index: *thread_locals, size, align, init, init_len }));
            *thread_locals += 1;
            with alloc = alloc {
                vars.get_mut().0.push(var.cast_const());
                args.get_mut().0.push(wide(var.expose_provenance()));
            }
        }
        let vars = vars.as_slice();
        #[cfg(target_arch = "aarch64")]
        // SAFETY: TLS_THUNK is a thin C function pointer.
        let tls_thunk = unsafe { crate::fn_address(TLS_THUNK) };
        #[cfg(not(target_arch = "aarch64"))]
        let tls_thunk = 0;
        let bases = Bases { code: place.words, data: wide(base), outside: outside.as_slice(), tls_thunk, tls: args.as_slice() };
        image.rebase(&bases).map_err(|why| why.to_string())?;
        // Copy after relocation, before publication. A public Image may place
        // mutable guest statics over the same bytes as a TLS initializer.
        for (&var, source) in vars.iter().zip(&image.tls) {
            if source.init_len != 0 {
                let begin = usize::from_ne_bytes(source.init.to_ne_bytes());
                let len = usize::from_ne_bytes(source.init_len.to_ne_bytes());
                let bytes = image.data.get(begin..).and_then(|rest| rest.get(..len))
                    .ok_or("image TLS initializer outside relocated data")?;
                let init: &'static [u8] = Box::leak(Box::from(bytes));
                // SAFETY: each pointer comes from a distinct Box::into_raw above.
                // Only its address has been embedded, and no guest can use it yet.
                unsafe { (*var.cast_mut()).init = init.as_ptr() };
            }
        }
        data.fill(base, &image.data).map_err(|why| format!("the image's data: {why}"))?;
        for (number, of) in image.statics.iter().enumerate() {
            if let Some(of) = of {
                let number = u32::try_from(number)
                    .map_err(|why| format!("image static number {number} exceeds 32 bits: {why}"))?;
                statics.insert(number, match of {
                    StaticAt::Data(at) if *at < wide(image.data.len()) => Static::At(wide(base) + at),
                    StaticAt::Data(at) => return Err(format!("image static {number} outside data at {at:#x}")),
                    StaticAt::Tls(var) => Static::Tls(*vars.get(idx(*var))
                        .ok_or_else(|| format!("image static {number} names missing TLS descriptor {var}"))?),
                });
            }
        }
        for (id, at) in &image.datums {
            if *at >= wide(image.data.len()) {
                return Err(format!("image datum {} outside data at {at:#x}", short(id)));
            }
            placed.insert(*id, wide(base) + at);
        }
        for body in &image.bodies {
            let at = area.checked_add(body.at)
                .ok_or_else(|| format!("`{}`: image body address overflows", body.name))?;
            if body.len == 0 || body.at.checked_add(body.len).is_none_or(|end| end > wide(image.area.len()))
                || at.checked_add(body.len).is_none() || bodies.contains_key(&at)
            {
                return Err(format!("`{}`: invalid or duplicate image body at {at:#x}", body.name));
            }
            let frame = match body.frame {
                Some((entry, fde)) => {
                    let fde = idx(fde);
                    let frame = image_frame(&image.data, usize::from_ne_bytes(entry.to_ne_bytes()), fde, at, body.len)
                        .ok_or_else(|| format!("`{}`: invalid unwind entry at {entry:#x} in the image", body.name))?;
                    // All addresses in this format are absolute. Keep a private
                    // copy so an overlapping writable static cannot mutate CFI.
                    let address = data.reserve(frame.len(), 8)
                        .and_then(|address| data.fill(address, frame).map(|()| address))
                        .map_err(|why| format!("`{}`: copying image unwind entry: {why}", body.name))?;
                    Some((address, fde))
                }
                None => None,
            };
            // Not on macOS: its standard library asks dyld's image list (`symbols`).
            #[cfg(target_os = "linux")]
            crate::symbols::add(
                usize::from_ne_bytes(place.words.to_ne_bytes()), crate::bzex::REACH_BYTES,
                at.checked_sub(place.words).ok_or("image body precedes the slot table")?, body.len, &body.name,
            ).map_err(|why| why.to_string())?;
            // clone: the body's name, kept for the life of the body
            bodies.insert(at, Body { len: body.len, name: body.name.clone().into(), frame, registered: false });
        }
        Ok(())
    }

    fn forget(&mut self, at: u64) {
        if let Some(Body { frame: Some((entry, fde)), registered: true, .. }) = self.bodies.remove(&at) {
            // SAFETY: registered once, in `placed`, and removed from the table here, so
            // deregistered once; the core frees a range only when no thread is or will be
            // in it (`Launch::collect`), or when no word ever named it (an aborted edit).
            unsafe { unwind::deregister(entry, fde) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bind_cannot_weaken_record_alignment_or_pad_an_incomplete_entry() {
        let mut loaded = Loaded::new_with_data_bytes(crate::sys::page().expect("page")).expect("mapping");
        let short = if ARCH == Arch::Aarch64 { 3 } else { 0 };
        for (bytes, at, reason) in [
            (&[0u8; 4][..], 0x1008, "requires alignment"),
            (&[0u8; 4][..short], 0x1000, "too short"),
        ] {
            let alloc = blaze_own::testing::heap().alloc();
            let mut encoded = guard(cap::Vec::new(), alloc);
            Record {
                arch: ARCH,
                what: What::Code,
                align: 16,
                size: wide(bytes.len()),
                bytes,
                fixups: wire::List::of(&[]),
                places: wire::List::of(&[]),
                data: wire::List::of(&[]),
                unwind: None,
                name: "bad entry",
            }.encode(&mut (&mut encoded.get_mut().0, alloc));
            let record = RecordId(blaze_blake3::hash(encoded.as_slice()));
            loaded.record(record, encoded.as_slice()).expect("record");
            let bind = wire::Bind {
                slot: Slot(0),
                record,
                code: blaze_launch::CodeId(record.0),
                tier: blaze_launch::Tier::Zero,
                len: 8,
                align: 8,
                refs: wire::List::of(&[]),
            };
            let place = Place { at, words: 0, thunks: 0, slots: 1 };
            let err = loaded.code(&bind, place, &mut Vec::new()).expect_err("invalid entry");
            assert!(err.contains(reason), "{err}");
            assert!(loaded.bodies.is_empty());
        }
        // SAFETY: no code or pointers escaped the test.
        unsafe { loaded.release() };
    }

    #[test]
    fn sparse_static_numbers_cost_one_entry_per_definition() {
        let mut loaded = Loaded::new_with_data_bytes(crate::sys::page().expect("page")).expect("mapping");
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = guard(cap::Vec::new(), alloc);
        Record {
            arch: ARCH,
            what: What::Static { mutable: false, thread_local: false },
            align: 1,
            size: 1,
            bytes: &[42],
            fixups: wire::List::of(&[]),
            places: wire::List::of(&[]),
            data: wire::List::of(&[]),
            unwind: None,
            name: "sparse",
        }.encode(&mut (&mut bytes.get_mut().0, alloc));
        let bytes = bytes.as_slice();
        let record = RecordId(blaze_blake3::hash(bytes));
        loaded.record(record, bytes).expect("record");
        let def = wire::StaticDef { number: u32::MAX, record, refs: wire::List::of(&[]) };
        let place = Place { at: 0, words: 0, thunks: 0, slots: 0 };
        loaded.statics(core::slice::from_ref(&def), place).expect("definition");
        assert_eq!(loaded.statics.len(), 1);
        assert_eq!(loaded.static_at(0), None);
        assert_eq!(loaded.static_at(u32::MAX), Some(loaded.data.base()));
        assert!(loaded.statics(core::slice::from_ref(&def), place).is_err());
        let mut zero = Record::decode(bytes).expect("record");
        zero.bytes = &[];
        zero.size = 1024;
        let mut zero_bytes = guard(cap::Vec::new(), alloc);
        zero.encode(&mut (&mut zero_bytes.get_mut().0, alloc));
        let id = RecordId(blaze_blake3::hash(zero_bytes.as_slice()));
        loaded.record(id, zero_bytes.as_slice()).expect("zero record");
        loaded.statics(&[wire::StaticDef { number: 1, record: id, ..def }], place).expect("zero static");
        assert_eq!(loaded.scratch.as_slice(), &[42]);
        // SAFETY: no code or pointers escaped the test.
        unsafe { loaded.release() };
    }

    #[test]
    fn cfi_operands_must_fit_their_own_program() {
        let instructions: &[&[u8]] = &[
            &[1, 1, 2, 3, 4, 5, 6, 7, 8], &[2, 1], &[3, 1, 2], &[4, 1, 2, 3, 4],
            &[0x80, 0x80, 1], &[0x0c, 7, 0x80, 1], &[0x11, 6, 0x80, 0x7f],
            &[0x13, 0x7f], &[0x0f, 1, 0x50], &[0x10, 6, 2, 0x76, 0], &[0x16, 6, 1, 0x50],
        ];
        for &instruction in instructions {
            assert_eq!(check_cfi(instruction), Ok(()));
            for cut in 1..instruction.len() {
                assert!(check_cfi(&instruction[..cut]).is_err());
            }
        }
        assert!(check_cfi(&[0x10, 6, 0x80]).is_err());
        assert!(check_cfi(&[0x0c, 7, 8, 0x41, 0x86, 2, 0x2e, 0, 0xc6, 0]).is_ok());
    }

    #[test]
    fn image_frames_require_complete_linked_entries_and_a_terminator() {
        let rows = blaze_launch::record::Unwind {
            code_align: 1, data_align: -8, return_address: 16,
            cie: &[], fde: &[], personality: None, lsda: None,
        };
        let alloc = blaze_own::testing::heap().alloc();
        let mut storage = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let fde = unwind::entry(&rows, 64, 4, None, None, &mut (&mut storage.get_mut().0, alloc)).expect("entry");
        let data = storage.as_mut_slice();
        assert_eq!(image_frame(data, 0, fde, 64, 8), Some(&*data));
        // Neither the FDE header nor the zero terminator can supply an operand.
        for last in [fde - 1, data.len() - 5] {
            for opcode in [1, 2, 3, 4, 0x0c, 0x0f, 0x10, 0x13, 0x80] {
                data[last] = opcode;
                assert_eq!(image_frame(data, 0, fde, 64, 8), None);
            }
            data[last] = 0;
        }
        for index in [11, fde + 24] {
            let saved = data[index];
            data[index] = 0x80;
            assert_eq!(image_frame(data, 0, fde, 64, 8), None);
            data[index] = saved;
        }
        for end in 0..data.len() {
            assert_eq!(image_frame(&data[..end], 0, fde, 64, 8), None);
        }
        assert_eq!(image_frame(data, 0, fde, 72, 8), None);
        assert_eq!(image_frame(data, 0, fde, 64, 3), None);
        data[fde + 16..fde + 24].fill(0);
        assert_eq!(image_frame(data, 0, fde, 64, 8), None);
        data[fde + 16..fde + 24].copy_from_slice(&4u64.to_le_bytes());
        let high = u64::MAX - 3;
        data[fde + 8..fde + 16].copy_from_slice(&high.to_le_bytes());
        assert_eq!(image_frame(data, 0, fde, high, 4), None);
        data[fde + 8..fde + 16].copy_from_slice(&64u64.to_le_bytes());
        data[fde + 4] ^= 1;
        assert_eq!(image_frame(data, 0, fde, 64, 8), None);
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn loaded_outside_resolves_glibc_nonshared_symbols() {
        // SAFETY: these glibc declarations use C callbacks, nullable for the
        // three atfork hooks. The test only takes the function addresses.
        unsafe extern "C" {
            fn pthread_atfork(
                prepare: Option<unsafe extern "C" fn()>,
                parent: Option<unsafe extern "C" fn()>,
                child: Option<unsafe extern "C" fn()>,
            ) -> core::ffi::c_int;
            fn atexit(func: unsafe extern "C" fn()) -> core::ffi::c_int;
        }
        let mut externs = BTreeMap::new();
        let atfork = Loaded::outside(&mut externs, "pthread_atfork").expect("pthread_atfork");
        // SAFETY: explicitly coerce the function item to its thin C pointer.
        let libc_atfork = unsafe { crate::fn_address::<unsafe extern "C" fn(_, _, _) -> _>(pthread_atfork) };
        assert_ne!(atfork, libc_atfork);
        assert_eq!(Loaded::outside(&mut externs, "__pthread_atfork"), Some(atfork));
        let atexit_addr = Loaded::outside(&mut externs, "atexit").expect("atexit");
        // SAFETY: explicitly coerce the function item to its thin C pointer.
        let libc_atexit = unsafe { crate::fn_address::<unsafe extern "C" fn(_) -> _>(atexit) };
        assert_ne!(atexit_addr, libc_atexit);
        assert!(Loaded::outside(&mut externs, "at_quick_exit").is_some());
        assert!(Loaded::outside(&mut externs, "__stack_chk_fail_local").is_some());
        assert_eq!(Loaded::outside(&mut externs, "blaze_no_such_nonshared_symbol"), None);
    }
}
