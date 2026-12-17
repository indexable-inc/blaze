//! A record made code at an address: every fixup written against what its place is in this
//! process ([`Bound`]), with the record's own *pool* after its code.
//!
//! The pool is what a fixup that goes through a word needs and that is not a slot word: a
//! cell that holds the address of a static, an outside symbol or a datum (the GOT entry of
//! code that is never linked), and a thread-local's descriptor. It lies in the body's own
//! range, so it is within reach of the code whatever the process's layout, is written before
//! any word names the body, and is freed with it. Its layout is a function of the record
//! alone ([`pool`]), so the daemon knows a body's placed length before it sends the bind.
//!
//! | pool entry | bytes | holds |
//! |---|---|---|
//! | a cell | 8 | the target's address |
//! | a Mach-O thread-local | 32 | a cell that holds the address of the descriptor after it: the thunk, its argument, a zero |
//! | an ELF thread-local descriptor | 16 | the thunk, its argument |
//!
//! Nothing here touches memory or knows a process: the driver resolves the places
//! (`blaze-launch-rt`), this module computes bytes.

// The output buffers are the caller's ([`crate::sink::Bytes`]); the pool's own table is
// blaze-own's.
use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::Vec as CapVec};

use crate::record::{Datum, Fixup, Kind, Place, Record, Through, To, What};
use crate::sink::Bytes;
use crate::wire::Arch;

/// What a place of a record is in this process.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bound {
    /// A function: the address of its slot word, and of its entry thunk.
    Function { word: u64, thunk: u64 },
    /// A static or an outside symbol: its address (0 for a weak symbol nothing defines).
    At(u64),
    /// A thread-local static: the launcher's thunk, which gives this thread's copy, and the
    /// argument that names the static to it.
    Tls { thunk: u64, arg: u64 },
}

/// Why a record cannot be placed: which fixup (by its offset in the bytes) and what of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlaceError {
    /// The fixup's offset, when one is to blame.
    pub at: Option<u32>,
    pub what: &'static str,
    pub value: u64,
}

impl fmt::Display for PlaceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.at {
            Some(at) => write!(f, "the fixup at offset {at}: {} ({:#x})", self.what, self.value),
            None => write!(f, "{} ({:#x})", self.what, self.value),
        }
    }
}

impl core::error::Error for PlaceError {}

fn refuse(fixup: &Fixup, what: &'static str, value: u64) -> PlaceError {
    PlaceError { at: Some(fixup.at), what, value }
}

/// One entry of a record's pool: what it is for, and its offset from the body's start.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Entry {
    through: Through,
    to: To,
    at: u64,
}

impl Entry {
    fn width(self) -> u64 {
        match self.through {
            Through::Direct => 0,
            Through::Got => 8,
            Through::Tlv => 32,
            Through::TlsDesc => 16,
        }
    }
}

/// The pool of a record, and so the body's placed length. A function of the record alone.
pub struct Pool<A: Allocator> {
    alloc: Erased<A>,
    entries: CapVec<Entry>,
    /// Indexed by fixup ordinal. Direct and slot references need no entry, so a
    /// trailing run of those (including a wholly pool-free record) costs nothing.
    indices: CapVec<usize>,
    /// The body's length, placed: its code, then the pool.
    pub len: u64,
}

impl<A: Allocator> Drop for Pool<A> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() {
            self.entries.clear_and_free();
            self.indices.clear_and_free();
        }
    }
}

const NO_ENTRY: usize = usize::MAX;

/// Linear probing in a temporary, at most half-full table of entry ordinals.
/// Fibonacci hashing takes the high bits so adjacent place numbers spread out.
fn bucket(entries: &[Entry], slots: &[usize], through: Through, to: To) -> usize {
    let target = match to {
        To::Own => 0,
        To::Place(n) => 1 + 2 * u64::from(n),
        To::Data(n) => 2 + 2 * u64::from(n),
    };
    let tag = match through {
        Through::Direct => 0,
        Through::Got => 1,
        Through::Tlv => 2,
        Through::TlsDesc => 3,
    };
    let key = (target << 2) | tag;
    let hash = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let len = slots.len();
    if len < 2 || !len.is_power_of_two() {
        return NO_ENTRY;
    }
    let Ok(mut slot) = usize::try_from(hash >> (64 - len.trailing_zeros())) else {
        return NO_ENTRY;
    };
    for _ in 0..len {
        let Some(&index) = slots.get(slot) else {
            return NO_ENTRY;
        };
        if index == NO_ENTRY {
            return slot;
        }
        let Some(entry) = entries.get(index) else {
            return NO_ENTRY;
        };
        if (entry.through, entry.to) == (through, to) {
            return slot;
        }
        slot = (slot + 1) & (len - 1);
    }
    NO_ENTRY
}

/// Append only on first use. The index never determines layout and dies before placement.
#[inline]
fn intern(
    entries: &mut CapVec<Entry>,
    slots: &mut CapVec<usize>,
    entry: Entry,
    handle: Alloc<'_>,
) -> Result<usize, PlaceError> {
    const TINY: usize = 8;
    let invalid_slot = PlaceError { at: None, what: "invalid pool hash table", value: entry.at };
    let next = entries.len();
    if next <= TINY {
        if let Some(i) = entries.iter().position(|e| (e.through, e.to) == (entry.through, entry.to)) {
            return Ok(i);
        }
        if next < TINY {
            with alloc = handle { entries.try_push(entry) }
                .map_err(|failure| pool_allocation(failure.why))?;
            return Ok(next);
        }
    }
    if next == slots.len() / 2 || slots.is_empty() {
        let capacity = next.checked_mul(4).ok_or(PlaceError {
            at: None,
            what: "pool hash table size overflow",
            value: crate::wide(next),
        })?;
        with alloc = handle {
            slots.try_reserve_exact(capacity - slots.len()).map_err(pool_allocation)?;
            slots.clear();
            slots.resize(capacity, NO_ENTRY);
        }
        for (i, e) in entries.iter().enumerate() {
            let slot = bucket(entries, slots, e.through, e.to);
            *slots.get_mut(slot).ok_or(invalid_slot)? = i;
        }
    }
    let slot = bucket(entries, slots, entry.through, entry.to);
    let index = slots.get_mut(slot).ok_or(invalid_slot)?;
    if *index == NO_ENTRY {
        with alloc = handle { entries.try_push(entry) }
            .map_err(|failure| pool_allocation(failure.why))?;
        *index = next;
    }
    Ok(*index)
}

fn pool_allocation(cause: blaze_own::AllocFailure) -> PlaceError {
    match cause {
        blaze_own::AllocFailure::CapacityOverflow { len, additional, .. } => PlaceError {
            at: None,
            what: "pool table capacity overflow",
            value: crate::wide(len).saturating_add(crate::wide(additional)),
        },
        blaze_own::AllocFailure::Refused { layout, .. } => PlaceError {
            at: None,
            what: "allocator refused pool table bytes",
            value: crate::wide(layout.size()),
        },
    }
}

fn padded_code_len(record: &Record<'_>) -> Result<u64, PlaceError> {
    crate::bundle_archive::padded_len(record.bytes.len()).map(crate::wide).ok_or(PlaceError {
        at: None,
        what: "padded code size overflow",
        value: record.size,
    })
}

/// Lays out the pool of `record`, a function's: one entry for each distinct thing a fixup
/// reaches through a word that is not a function's slot word, in the order of the fixups.
pub fn pool<A: Allocator + Clone>(record: &Record<'_>, alloc: A) -> Result<Pool<A>, PlaceError> {
    if record.what != What::Code {
        return Err(PlaceError { at: None, what: "a static's record placed as code", value: 0 });
    }
    if record.size != crate::wide(record.bytes.len()) {
        return Err(PlaceError { at: None, what: "code size differs from its bytes", value: record.size });
    }
    let len = padded_code_len(record)?;
    let mut pool = Pool {
        alloc: Erased::new(alloc),
        entries: CapVec::new(),
        indices: CapVec::new(),
        len,
    };
    let handle = pool.alloc.handle();
    with alloc = handle {
        // Read each place once. The temporary tables expire before the pool moves.
        let mut functions = LinearGuard::new(
            CapVec::try_with_capacity(record.places.len()).map_err(pool_allocation)?,
            |table| table.drop_with(handle),
        );
        functions.extend_from_iter(record.places.iter().map(|it| it == Place::Function));
        let mut slots = LinearGuard::new(CapVec::new(), |table| table.drop_with(handle));
        for (ordinal, fixup) in record.fixups.iter().enumerate() {
            let through = fixup.kind.through();
            let function = match fixup.to {
                To::Place(place) => *functions.get(crate::index(place)).ok_or_else(|| {
                    refuse(&fixup, "against a place absent from the record", u64::from(place))
                })?,
                To::Data(datum) if crate::index(datum) >= record.data.len() => {
                    return Err(refuse(&fixup, "against a datum absent from the record", u64::from(datum)));
                }
                To::Data(_) | To::Own => false,
            };
            // A function's GOT entry is its slot word.
            if through == Through::Direct || (through == Through::Got && function) {
                continue;
            }
            let entry = Entry { through, to: fixup.to, at: pool.len };
            let next = pool.entries.len();
            let index = intern(&mut pool.entries, &mut slots, entry, handle)?;
            if index == next {
                pool.len = pool.len.checked_add(entry.width()).ok_or_else(|| {
                    refuse(&fixup, "pool extends past the address space", pool.len)
                })?;
            }
            pool.indices.try_reserve(ordinal + 1 - pool.indices.len()).map_err(pool_allocation)?;
            pool.indices.resize(ordinal, NO_ENTRY);
            pool.indices.push(index);
        }
    }
    Ok(pool)
}

/// What a word of a placed body holds that is an address as it is, 8 bytes, and so is
/// another number in another process ([`absolutes`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abs {
    /// An address in the body itself: its code or its pool.
    Own,
    /// The address of what the record names: a function's is its entry thunk.
    Of(To),
    /// The launcher's thunk for thread-locals.
    TlsThunk,
    /// What names the thread-local static `To` is to that thunk.
    TlsArg(To),
}

/// Every word of the body [`place`] makes of `record` that holds an absolute address: its
/// offset in the body, and what the address is of. Everything else [`place`] writes is
/// relative to the field, and all of it stays in the launcher's one mapping (the body, a
/// slot's word, an entry thunk), so a body moved with that mapping differs in these words
/// alone. A fixup relative to anything outside the mapping (a static, a datum or an outside
/// symbol reached with no word between) is refused: such a body cannot be moved.
pub fn absolutes<A: Allocator>(
    record: &Record<'_>,
    pool: &Pool<A>,
    mut each: impl FnMut(u64, Abs),
) -> Result<(), PlaceError> {
    for entry in pool.entries.iter() {
        match entry.through {
            Through::Direct => {}
            Through::Got => each(
                entry.at,
                match entry.to {
                    To::Own => Abs::Own,
                    To::Data(_) | To::Place(_) => Abs::Of(entry.to),
                },
            ),
            // The cell holds the address of the descriptor after it.
            Through::Tlv => {
                each(entry.at, Abs::Own);
                each(entry.at + 8, Abs::TlsThunk);
                each(entry.at + 16, Abs::TlsArg(entry.to));
            }
            Through::TlsDesc => {
                each(entry.at, Abs::TlsThunk);
                each(entry.at + 8, Abs::TlsArg(entry.to));
            }
        }
    }
    for fixup in record.fixups.iter() {
        match fixup.kind.through() {
            Through::Direct if fixup.kind == Kind::Abs64 => each(
                u64::from(fixup.at),
                match fixup.to {
                    To::Own => Abs::Own,
                    To::Data(_) | To::Place(_) => Abs::Of(fixup.to),
                },
            ),
            Through::Direct => {
                let within = match fixup.to {
                    To::Own => true,
                    To::Data(_) => false,
                    To::Place(place) => {
                        record.places.iter().nth(crate::index(place)) == Some(Place::Function)
                    }
                };
                if !within {
                    let what = "is relative to something outside the launcher's code mapping";
                    return Err(refuse(&fixup, what, fixup.kind.tag()));
                }
            }
            // Through a pool entry or a slot's word: in the mapping.
            Through::Got | Through::Tlv | Through::TlsDesc => {}
        }
    }
    Ok(())
}

/// The address a fixup against `to` names when it names the target itself.
fn address(
    fixup: &Fixup,
    to: To,
    at: u64,
    bounds: &[Bound],
    data: &[u64],
) -> Result<u64, PlaceError> {
    match to {
        To::Own => Ok(at),
        To::Data(datum) => data
            .get(crate::index(datum))
            .copied()
            .ok_or_else(|| refuse(fixup, "against a datum that was not placed", u64::from(datum))),
        To::Place(place) => match bounds.get(crate::index(place)) {
            Some(Bound::Function { thunk, .. }) => Ok(*thunk),
            Some(Bound::At(address)) => Ok(*address),
            Some(Bound::Tls { .. }) => Err(refuse(
                fixup,
                "takes the address of a thread-local, which only its descriptor gives",
                u64::from(place),
            )),
            None => Err(refuse(fixup, "against a place the bind gave nothing for", u64::from(place))),
        },
    }
}

/// The thunk and argument of the thread-local a fixup is against.
fn thread_local(fixup: &Fixup, bounds: &[Bound]) -> Result<(u64, u64), PlaceError> {
    match fixup.to {
        To::Place(place) => match bounds.get(crate::index(place)) {
            Some(Bound::Tls { thunk, arg }) => Ok((*thunk, *arg)),
            Some(Bound::At(_) | Bound::Function { .. }) | None => Err(refuse(
                fixup,
                "a thread-local access of a place that is no thread-local static",
                u64::from(place),
            )),
        },
        To::Data(_) | To::Own => {
            Err(refuse(fixup, "a thread-local access of the record's own bytes", 0))
        }
    }
}

/// Clears `out` and fills it with the body of `record` as it must be at address `at`: its
/// code with every fixup written, then its pool (`pool`, [`pool`] of the same record).
/// `bounds` gives what each place is, `data` the address each datum was placed at.
pub fn place<A: Allocator, O: Bytes>(
    record: &Record<'_>,
    pool: &Pool<A>,
    at: u64,
    bounds: &[Bound],
    data: &[u64],
    out: &mut O,
) -> Result<(), PlaceError> {
    if record.what != What::Code || record.size != crate::wide(record.bytes.len()) {
        return Err(PlaceError { at: None, what: "expected a complete code record", value: record.size });
    }
    let code_end = padded_code_len(record)?;
    let pool_start = pool.entries.first().map_or(pool.len, |entry| entry.at);
    let pool_end = pool.entries.last().map_or(code_end, |entry| entry.at + entry.width());
    if pool_start != code_end || pool_end != pool.len {
        return Err(PlaceError { at: None, what: "pool layout differs from the body", value: pool.len });
    }
    if bounds.len() != record.places.len() {
        let what = "the record's places and what the bind gave for them differ in number";
        return Err(PlaceError { at: None, what, value: crate::wide(bounds.len()) });
    }
    if data.len() != record.data.len() {
        let what = "the record's data and the addresses they were placed at differ in number";
        return Err(PlaceError { at: None, what, value: crate::wide(data.len()) });
    }
    let size = match usize::try_from(pool.len) {
        Ok(len) if isize::try_from(len).is_ok() && at.checked_add(pool.len).is_some() => len,
        Ok(_) | Err(_) => {
            return Err(PlaceError { at: None, what: "body past the address space", value: pool.len });
        }
    };
    out.clear();
    out.extend_from_slice(record.bytes);
    out.resize(size, 0);
    let bytes = out.as_mut_slice();
    // Entries occur in first-use order. Only the first fixup for each cell
    // initializes it, and every use reads its ordinal without a key search.
    let mut initialized = 0;
    for (ordinal, fixup) in record.fixups.iter().enumerate() {
        let index = pool.indices.get(ordinal).copied().unwrap_or(NO_ENTRY);
        let through = fixup.kind.through();
        let target = if let Some(entry) = pool.entries.get(index) {
            if (entry.through, entry.to) != (through, fixup.to) {
                return Err(refuse(&fixup, "does not match the pool entry", entry.at));
            }
            if index == initialized {
                let past_end = refuse(&fixup, "pool entry past the end of the body", entry.at);
                let Ok(offset) = usize::try_from(entry.at) else { return Err(past_end) };
                let mut words = bytes.get_mut(offset..).ok_or(past_end)?.chunks_exact_mut(8);
                let mut put = |word: u64| -> Result<(), PlaceError> {
                    words.next().ok_or(past_end)?.copy_from_slice(&word.to_le_bytes());
                    Ok(())
                };
                match through {
                    Through::Direct => return Err(refuse(&fixup, "unexpected pool entry", entry.at)),
                    Through::Got => put(address(&fixup, fixup.to, at, bounds, data)?)?,
                    Through::Tlv | Through::TlsDesc => {
                        let (thunk, arg) = thread_local(&fixup, bounds)?;
                        if through == Through::Tlv {
                            put(at + entry.at + 8)?;
                            // The descriptor's third word is already zero from resize.
                        }
                        put(thunk)?;
                        put(arg)?;
                    }
                }
                initialized += 1;
            }
            at + entry.at
        } else if through == Through::Direct {
            address(&fixup, fixup.to, at, bounds, data)?
        } else if let (Through::Got, To::Place(place)) = (through, fixup.to) {
            let Some(Bound::Function { word, .. }) = bounds.get(crate::index(place)) else {
                let what = "goes through a word and the pool has none for it";
                return Err(refuse(&fixup, what, u64::from(place)));
            };
            *word
        } else {
            return Err(refuse(&fixup, "goes through a word and the pool has none", 0));
        };
        if u64::from(fixup.at) + fixup.kind.width() > crate::wide(record.bytes.len()) {
            return Err(refuse(&fixup, "past the end of the code", record.size));
        }
        let field = bytes.get_mut(crate::index(fixup.at)..)
            .ok_or_else(|| refuse(&fixup, "past the end of the code", record.size))?;
        let value = target.wrapping_add_signed(fixup.addend);
        patch(record.arch, &fixup, field, value, at + u64::from(fixup.at))?;
    }
    if initialized != pool.entries.len() {
        return Err(PlaceError {
            at: None,
            what: "pool contains entries unused by the record",
            value: crate::wide(pool.entries.len() - initialized),
        });
    }
    Ok(())
}

/// Clears `out` and fills it with the bytes of `datum` (or of a static's `record`, through
/// [`place_static`]) as they must be anywhere: each fixup is an absolute address.
pub fn place_datum<O: Bytes>(
    datum: &Datum<'_>,
    bounds: &[Bound],
    data: &[u64],
    out: &mut O,
) -> Result<(), PlaceError> {
    out.clear();
    out.extend_from_slice(datum.bytes);
    absolute(datum.fixups.iter(), bounds, data, out.as_mut_slice())
}

/// Check the initializer before reserving storage for the static.
pub(crate) fn validate_static(record: &Record<'_>) -> Result<(), PlaceError> {
    if record.what == What::Code {
        return Err(PlaceError { at: None, what: "a function's record placed as a static", value: 0 });
    }
    if record.bytes.is_empty() {
        if let Some(fixup) = record.fixups.iter().next() {
            return Err(refuse(&fixup, "a zero-filled static cannot have fixups", record.size));
        }
    } else if crate::wide(record.bytes.len()) != record.size {
        return Err(PlaceError { at: None, what: "static size differs from its bytes", value: record.size });
    }
    Ok(())
}

/// Clears `out` and fills it with the initial value of the static `record` is of: its bytes,
/// or its size in zeroes, with each fixup (an absolute address) written.
pub fn place_static<O: Bytes>(
    record: &Record<'_>,
    bounds: &[Bound],
    data: &[u64],
    out: &mut O,
) -> Result<(), PlaceError> {
    validate_static(record)?;
    if bounds.len() != record.places.len() || data.len() != record.data.len() {
        let what = "the static's places or data and what was given for them differ in number";
        return Err(PlaceError { at: None, what, value: crate::wide(bounds.len()) });
    }
    let size = match usize::try_from(record.size) {
        Ok(len) if isize::try_from(len).is_ok() => len,
        Ok(_) | Err(_) => {
            return Err(PlaceError { at: None, what: "a static past the address space", value: record.size });
        }
    };
    out.clear();
    out.extend_from_slice(record.bytes);
    out.resize(size, 0);
    absolute(record.fixups.iter(), bounds, data, out.as_mut_slice())
}

fn absolute(
    fixups: impl Iterator<Item = Fixup>,
    bounds: &[Bound],
    data: &[u64],
    bytes: &mut [u8],
) -> Result<(), PlaceError> {
    for fixup in fixups {
        if fixup.kind != Kind::Abs64 || fixup.to == To::Own {
            return Err(refuse(&fixup, "in data, and not the absolute address of a place or a datum", 0));
        }
        let value = address(&fixup, fixup.to, 0, bounds, data)?.wrapping_add_signed(fixup.addend);
        let Some(field) = bytes.get_mut(crate::index(fixup.at)..).and_then(|tail| tail.get_mut(..8)) else {
            return Err(refuse(&fixup, "past the end of the bytes", 0));
        };
        field.copy_from_slice(&value.to_le_bytes());
    }
    Ok(())
}

fn read32(field: &[u8]) -> u32 {
    let mut bytes = [0; 4];
    for (byte, &source) in bytes.iter_mut().zip(field) {
        *byte = source;
    }
    u32::from_le_bytes(bytes)
}

/// Writes one fixup's field: `value` is the address it names with the addend added, `p` the
/// field's own address. `field` begins at the field and has its width at least
/// (`Record::decode` checked it).
fn patch(arch: Arch, fixup: &Fixup, field: &mut [u8], value: u64, p: u64) -> Result<(), PlaceError> {
    let relative = i64::from_le_bytes(value.wrapping_sub(p).to_le_bytes());
    let x86 = arch == Arch::X86_64;
    let short = refuse(fixup, "incomplete fixup field", crate::wide(field.len()));
    let Ok(width) = usize::try_from(fixup.kind.width()) else { return Err(short) };
    let field = field.get_mut(..width).ok_or(short)?;
    let word = read32(field);
    match fixup.kind {
        Kind::Abs64 => field.copy_from_slice(&value.to_le_bytes()),
        Kind::PcRel32 | Kind::GotPcRel32 | Kind::TlvRel32 if x86 => match i32::try_from(relative) {
            Ok(relative) => field.copy_from_slice(&relative.to_le_bytes()),
            Err(_) => return Err(refuse(fixup, "its target is past 2 GiB of it", value)),
        },
        Kind::Call26 if !x86 => {
            if relative & 3 != 0 || !(-(1 << 27)..1 << 27).contains(&relative) {
                return Err(refuse(fixup, "a branch whose target is past 128 MiB of it", value));
            }
            let imm = read32(&(relative >> 2).to_le_bytes()) & 0x03ff_ffff;
            field.copy_from_slice(&((word & !0x03ff_ffff) | imm).to_le_bytes());
        }
        Kind::AdrpPage21 | Kind::GotPage21 | Kind::TlvPage21 | Kind::TlsDescPage21 if !x86 => {
            let delta = (value & !0xfff).wrapping_sub(p & !0xfff);
            let pages = i64::from_le_bytes(delta.to_le_bytes()) >> 12;
            if !(-(1 << 20)..1 << 20).contains(&pages) {
                return Err(refuse(fixup, "an `adrp` whose target is past 4 GiB of it", value));
            }
            let pages = read32(&pages.to_le_bytes()) & 0x1f_ffff;
            let cleared = word & !((3 << 29) | (0x7_ffff << 5));
            field.copy_from_slice(&(cleared | ((pages & 3) << 29) | ((pages >> 2) << 5)).to_le_bytes());
        }
        Kind::PageOffset12
        | Kind::GotPageOffset12
        | Kind::TlvPageOffset12
        | Kind::TlsDescLd64Lo12
        | Kind::TlsDescAddLo12
            if !x86 =>
        {
            // The scale: 0 for `add`, the access size's log for `ldr`/`str` (unsigned offset).
            let shift = if word & 0x1f00_0000 == 0x1100_0000 {
                0
            } else if word & 0x3b00_0000 == 0x3900_0000 {
                let (size, vector, opc) = (word >> 30, word & (1 << 26) != 0, (word >> 22) & 3);
                if vector && size == 0 && opc >= 2 { 4 } else { size }
            } else {
                let what = "a low-12-bits field in an instruction that is no `add`, `ldr` or `str`";
                return Err(refuse(fixup, what, u64::from(word)));
            };
            let low = read32(&value.to_le_bytes()) & 0xfff;
            if low & ((1 << shift) - 1) != 0 {
                let what = "a load whose target is not aligned to the size it loads";
                return Err(refuse(fixup, what, value));
            }
            field.copy_from_slice(&((word & !(0xfff << 10)) | ((low >> shift) << 10)).to_le_bytes());
        }
        // The call's marker: nothing is written.
        Kind::TlsDescCall if !x86 => {}
        Kind::PcRel32 | Kind::GotPcRel32 | Kind::TlvRel32 | Kind::Call26
        | Kind::AdrpPage21 | Kind::GotPage21 | Kind::TlvPage21 | Kind::TlsDescPage21
        | Kind::PageOffset12 | Kind::GotPageOffset12 | Kind::TlvPageOffset12
        | Kind::TlsDescLd64Lo12 | Kind::TlsDescAddLo12 | Kind::TlsDescCall => {
            let what = "a kind the record's instruction set does not have";
            return Err(refuse(fixup, what, fixup.kind.tag()));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::List;

    #[test]
    fn promotion_preserves_both_parts_of_the_key() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut entries = LinearGuard::new(CapVec::new(), |table| table.drop_with(alloc));
        let mut slots = LinearGuard::new(CapVec::new(), |table| table.drop_with(alloc));
        let keys = [
            (Through::Got, To::Own),
            (Through::Got, To::Place(0)),
            (Through::Got, To::Data(0)),
            (Through::Tlv, To::Place(1)),
            (Through::TlsDesc, To::Place(1)),
            (Through::Got, To::Data(1)),
            (Through::Got, To::Data(2)),
            (Through::Got, To::Data(3)),
            (Through::Got, To::Data(4)),
        ];
        for n in [8, 9] {
            for (i, &(through, to)) in keys[..n].iter().enumerate() {
                let entry = Entry { through, to, at: crate::wide(entries.len()) };
                assert_eq!(intern(&mut entries, &mut slots, entry, alloc), Ok(i));
                assert_eq!(intern(&mut entries, &mut slots, entry, alloc), Ok(i));
            }
            assert_eq!(slots.is_empty(), n == 8);
            assert_eq!(entries.len(), n);
        }
        for (i, &(through, to)) in keys.iter().enumerate() {
            assert_eq!(slots[bucket(&entries, &slots, through, to)], i);
        }
    }

    #[test]
    fn large_pool_reuses_first_use_indices_across_growth_and_reverse_references() {
        const N: usize = 257;
        let bytes = [0; N * 8];
        let places = [Place::Static; N];
        let target = |i: usize| (i * 73 + 19) % N;
        let fixups: [Fixup; N * 2] = core::array::from_fn(|ordinal| {
            let i = ordinal.min(2 * N - 1 - ordinal);
            Fixup {
                at: u32::try_from(ordinal * 4).expect("small index"),
                kind: Kind::GotPcRel32,
                to: To::Place(u32::try_from(target(i)).expect("small index")),
                addend: -4,
            }
        });
        let record = Record {
            arch: Arch::X86_64,
            what: What::Code,
            align: 8,
            size: crate::wide(bytes.len()),
            bytes: &bytes,
            fixups: List::of(&fixups),
            places: List::of(&places),
            data: List::of(&[]),
            unwind: None,
            name: "large_pool",
        };
        let alloc = blaze_own::testing::heap().alloc();
        let mut layout = pool(&record, alloc).expect("layout");
        assert_eq!(layout.entries.len(), N);
        assert_eq!(layout.len, crate::wide(N * 16));
        let bounds: [Bound; N] = core::array::from_fn(|i| Bound::At(0x1000 + crate::wide(i)));
        let mut out = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
        layout.len += 8;
        assert!(place(&record, &layout, 0x8000, &bounds, &[], &mut (&mut *out, alloc)).is_err());
        assert!(out.is_empty());
        layout.len -= 8;
        place(&record, &layout, 0x8000, &bounds, &[], &mut (&mut *out, alloc)).expect("placement");
        for i in 0..N {
            let cell = bytes.len() + i * 8;
            assert_eq!(layout.entries[i].to, To::Place(u32::try_from(target(i)).expect("small index")));
            assert_eq!(layout.entries[i].at, crate::wide(cell));
            assert_eq!(out[cell..cell + 8], (0x1000 + crate::wide(target(i))).to_le_bytes());
            for ordinal in [i, 2 * N - 1 - i] {
                assert_eq!(layout.indices[ordinal], i);
                let field = 4 * ordinal;
                assert_eq!(field + 4 + crate::index(read32(&out[field..])), cell);
            }
        }
    }
}
