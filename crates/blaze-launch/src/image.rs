//! An image of placed code: what a launcher's first edit leaves in its memory, made once by
//! the daemon and copied in by every later run of the same build
//! (docs/plan/design/launcher.md, "Placed code kept across runs").
//!
//! A launcher that starts is told its statics and the functions the runs before it called,
//! each as a record, and places them: it checks every record against its id, lays out its
//! pool and its data, writes every fixup and builds every unwind entry. That is the same
//! work every run of one build, and all of it is a function of what the daemon sends. So the
//! daemon does it once ([`lay`]) against addresses of no process and keeps the outcome, an
//! [`Image`]:
//!
//! - the bytes of the code area from its first offset, and of the program's data;
//! - which of their words hold an absolute address, and of what ([`Fix`]): the launcher adds
//!   where its own mappings, the outside symbols and its thread-local thunk are
//!   ([`Image::rebase`]);
//! - the tables a launcher keeps of what it placed: each body (its slot, range, code
//!   identity, name and unwind entry), each datum by id, each static by number, each
//!   thread-local, each outside symbol by name.
//!
//! What makes this sound is that placed code is position-independent but for those words:
//! a body reaches a slot's word, an entry thunk and its own pool relative to itself, all in
//! the launcher's one mapping, and reaches anything else through a pool cell
//! ([`crate::place`]). [`crate::place::absolutes`] names the cells; a fixup that is relative
//! to something outside the mapping is refused, and then there is no image.
//!
//! What a launcher checks before it uses one (`blaze-launch-rt`): the layout version, its
//! instruction set, system and page size; that the table's and the area's offsets in the
//! mapping are its own ([`Geometry`]); that its core hands each body the range the image
//! has it at; that every outside symbol is in the process. It does not hash the bytes: they
//! come from the daemon on the socket every record comes on, and the daemon made them from
//! its own records. An image is in the daemon's memory, never a file: a program does not
//! outlive its daemon's code (`Tell::Unheld`).
//!
//! The bytes ([`Image::encode`]) are little-endian fields in one fixed order, read back
//! whole ([`Image::decode`]); an image of another [`VERSION`] is refused by name.

// The image's own tables are `alloc`'s `Vec` and `String` on the global heap: its fields are
// read and filled by the drivers (blaze-launch-rt drive.rs, records.rs, control.rs), so
// `Image<A>` is a port with them (D170's vector seam). What `lay_in` uses on the way is in
// the allocator its caller names.
use alloc::string::String;
use alloc::vec::Vec;
use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::Vec as CapVec};

use crate::frame::FrameError;
use crate::place::{self, Abs, Bound, PlaceError};
use crate::record::{Place as Named, Record, To, What};
use crate::sink::Bytes;
use crate::wire::{Arch, Bind, List, Os, RecordId, StaticDef};
use crate::{CodeId, Slot, Tier, frame, wide};

/// The version of an image's layout: after its magic. An image of another is refused.
pub const VERSION: u32 = 1;

const MAGIC: &[u8; 8] = b"blazeimg";

/// The address the program's data has in an image nothing was rebased in: far from the code
/// mapping (which is at 0), so a fixup relative to data is past every reach and refused.
pub const DATA: u64 = 1 << 44;

/// Where the parts of a launcher's one mapping are, from its first byte: the slot words are
/// at 0. A function of the instruction set and the page size, the same in the launcher
/// (`blaze-launch-rt`'s `drive`), which checks an image's against its own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Geometry {
    /// The offset of slot 0's entry thunk.
    pub thunks: u64,
    /// The bytes of one entry thunk.
    pub thunk: u64,
    /// The offset of the code area's first byte.
    pub area: u64,
}

impl Geometry {
    /// The most slots a program's table holds (`Config::PROGRAM`).
    pub const SLOTS: u64 = 1 << 20;
    const STUB_HEAD: u64 = 32;

    /// A program's launcher's, for `arch` in pages of `page` bytes.
    pub fn of(arch: Arch, page: u64) -> Geometry {
        let (stub, thunk) = match arch {
            Arch::Aarch64 => (8, 16),
            Arch::X86_64 => (16, 8),
        };
        let stubs = Geometry::SLOTS * 8; // An even slot count gives 16-byte alignment.
        let thunks = stubs + Geometry::STUB_HEAD + Geometry::SLOTS * stub;
        let end = thunks + Geometry::SLOTS * thunk;
        let page = page.max(1);
        // A page larger than end gives exactly page. Otherwise the sum is below 2 * end.
        let area = end + (page - end % page) % page;
        Geometry { thunks, thunk, area }
    }
}

/// What an absolute word is an address of: what a launcher adds to it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Base {
    /// The launcher's code mapping.
    Code,
    /// The program's data.
    Data,
    /// An outside symbol, by its place in [`Image::outside`].
    Outside(u32),
    /// The launcher's thunk for thread-locals.
    TlsThunk,
    /// What names a thread-local to that thunk, by its place in [`Image::tls`].
    Tls(u32),
}

impl Base {
    fn check_index(self, outside: usize, tls: usize) -> Result<(), ImageError<'static>> {
        let listed = match self {
            Base::Outside(at) => crate::index(at) < outside,
            Base::Tls(at) => crate::index(at) < tls,
            Base::Code | Base::Data | Base::TlsThunk => true,
        };
        if listed { Ok(()) } else { Err(ImageError::FixUnlisted { base: self }) }
    }
}

/// One absolute word: 8 bytes at `at` of the area's bytes, or of the data's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fix {
    pub data: bool,
    pub at: u64,
    pub base: Base,
}

/// Where a launcher's mappings and what its process defines are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bases<'a> {
    /// The code mapping's first byte: slot 0's word.
    pub code: u64,
    /// The data's first byte.
    pub data: u64,
    /// Each outside symbol's address, as [`Image::outside`] lists them; 0 for a weak one
    /// nothing defines.
    pub outside: &'a [u64],
    pub tls_thunk: u64,
    /// What names each thread-local to the thunk, as [`Image::tls`] lists them.
    pub tls: &'a [u64],
}

impl Bases<'static> {
    /// The addresses of no process: what [`lay`] makes an image against.
    pub const NONE: Bases<'static> = Bases { code: 0, data: DATA, outside: &[], tls_thunk: 0, tls: &[] };
}

impl Bases<'_> {
    fn counts(&self, image: &Image) -> Result<(), ImageError<'static>> {
        if self.outside.len() != image.outside.len() || self.tls.len() != image.tls.len() {
            return Err(ImageError::BasesDiffer {
                outside: image.outside.len(),
                tls: image.tls.len(),
                given_outside: self.outside.len(),
                given_tls: self.tls.len(),
            });
        }
        Ok(())
    }

    fn mappings(&self, page: u64, code: u64, data: u64) -> Result<(), ImageError<'static>> {
        for (base, len) in [(self.code, code), (self.data, data)] {
            if !page.is_power_of_two() || base % page != 0 || base.checked_add(len).is_none() {
                return Err(ImageError::Mapping { base, page, len });
            }
        }
        Ok(())
    }
}

/// A static of the program, by its number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StaticAt {
    /// Its offset in the data.
    Data(u64),
    /// A thread-local: its place in [`Image::tls`].
    Tls(u32),
}

/// A thread-local static: its size and alignment, and its initial bytes in the data.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TlsVar {
    pub size: u64,
    pub align: u64,
    /// The offset in the data of its initial bytes; `init_len` is 0 for one all zeroes.
    pub init: u64,
    pub init_len: u64,
}

impl TlsVar {
    // The launcher allocates at least one byte per thread, even for a zero-sized static.
    fn fits_layout(&self) -> bool {
        let (Ok(size), Ok(align)) = (usize::try_from(self.size), usize::try_from(self.align)) else {
            return false;
        };
        core::alloc::Layout::from_size_align(size.max(1), align).is_ok()
    }
}

/// One body of the area.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BodyAt {
    pub slot: Slot,
    /// Its offset in the area, and its length placed.
    pub at: u64,
    pub len: u64,
    pub align: u32,
    pub tier: Tier,
    pub code: CodeId,
    /// What a backtrace calls it.
    pub name: String,
    /// Its unwind entry: its offset in the data, and its FDE's offset in the entry.
    pub frame: Option<(u64, u32)>,
}

/// An image. See the module's documentation.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Image {
    pub arch: Arch,
    pub os: Os,
    pub page: u64,
    pub geometry: Geometry,
    /// How many slots are declared.
    pub slots: u32,
    /// The slot of the program's entry.
    pub entry: Slot,
    /// The statics of the program's initializer sections, by number, in the order they run.
    pub inits: Vec<u32>,
    /// The code area from offset 0.
    pub area: Vec<u8>,
    /// The program's data from offset 0.
    pub data: Vec<u8>,
    pub fixes: Vec<Fix>,
    /// Each outside symbol by name, and whether it is linked weakly.
    pub outside: Vec<(String, bool)>,
    pub tls: Vec<TlsVar>,
    /// By number: `None` for a number no static has.
    pub statics: Vec<Option<StaticAt>>,
    /// Each datum placed, by id, with its offset in the data.
    pub datums: Vec<([u8; 32], u64)>,
    /// In the order their binds were given: the order a launcher's core hands them ranges.
    pub bodies: Vec<BodyAt>,
}

/// What a launcher's first edit is made of: what the daemon's `Welcome`, `Statics`, `Edit`
/// and `Start` say, for a launcher of `arch` and `os` in pages of `page` bytes.
#[derive(Clone, Copy)]
pub struct Input<'a> {
    pub arch: Arch,
    pub os: Os,
    pub page: u64,
    pub slots: u32,
    pub statics: &'a [StaticDef<'a>],
    pub binds: &'a [Bind<'a>],
    pub entry: Slot,
    pub inits: &'a [u32],
}

/// Each record an [`Input`] names, decoded, by id: `None` for one that was not given.
pub type Records<'r> = dyn Fn(&RecordId) -> Option<Record<'r>> + 'r;

/// The cases in which there is no image, each by name. The first four are a program's: its
/// launchers are then sent its records, and the daemon says which case and of what
/// (`blaze-launch-host`). The last two are a fault: of whoever made the input, or of bytes
/// that are no image.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Why {
    /// A static or a datum aligned past a page: the data's first byte is aligned to a page
    /// and no more, so its offset is not an aligned address in every process.
    Alignment,
    /// A thread-local static on an instruction set the launcher has none on yet.
    ThreadLocal,
    /// Code that reaches a static, a datum or an outside symbol relative to itself, with no
    /// word between: it cannot be moved apart from what it reaches.
    Relative,
    /// More bytes than one message carries ([`LONGEST`]).
    Long,
    /// What the image was to be made of does not hold together: a record that was not
    /// given, a number past what is declared, a record that does not place.
    Input,
    /// Bytes that are no image of this layout.
    Layout,
}

impl Why {
    /// The case's name, as a person and a count are given it.
    pub const fn name(self) -> &'static str {
        match self {
            Why::Alignment => "aligned past a page",
            Why::ThreadLocal => "a thread-local here",
            Why::Relative => "code relative to data",
            Why::Long => "longer than a message",
            Why::Input => "records that do not hold together",
            Why::Layout => "no image of this layout",
        }
    }
}

/// The most bytes of code and data an image holds: under a frame's 16 MiB with room for
/// its tables. [`ImageLimits::SHIPPED`]'s `longest`.
pub const LONGEST: usize = 12 << 20;

/// The caps of [`lay_in`] as one value (D165): the shipped values are [`ImageLimits::SHIPPED`],
/// and a simulation draws each down to its smallest legal value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImageLimits {
    /// The most bytes of code and data an image holds ([`Why::Long`] past it).
    pub longest: usize,
}

impl ImageLimits {
    /// What a launcher ships with.
    pub const SHIPPED: ImageLimits = ImageLimits { longest: LONGEST };

    /// Check both sections before growing either buffer.
    fn end<'r>(self, end: u64, other: usize, of: &'r str) -> Result<usize, ImageError<'r>> {
        let Ok(end) = usize::try_from(end) else { return Err(ImageError::EndsPastAddressSpace { of }) };
        if isize::try_from(end).is_err() {
            return Err(ImageError::EndsPastAddressSpace { of });
        }
        let bytes = end.checked_add(other).ok_or(ImageError::EndsPastAddressSpace { of })?;
        if bytes > self.longest {
            return Err(ImageError::Long { bytes, most: self.longest });
        }
        Ok(end)
    }
}

/// Why there is no image, or why bytes are not one: one variant a refusal, each naming what it
/// is about (a record by its name, a static by its number, a field of the bytes by what it is).
/// Its case is [`ImageError::why`]; the record names it borrows live as long as `'a` (the
/// records' for [`lay_in`], the bytes' for [`Image::decode`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImageError<'a> {
    // What the image was to be made of ([`lay_in`]).
    /// A static or a datum aligned past a page ([`Why::Alignment`]).
    AlignedPastPage { of: &'a str, align: u64, page: u64 },
    /// A static or a datum larger than the address space.
    PastAddressSpace { of: &'a str, size: u64 },
    /// A record's numbered places and its bind's numbers differ in count.
    Numbers { of: &'a str, names: usize, gives: usize },
    /// A record names a slot past those declared.
    SlotPastDeclared { of: &'a str, slot: u32, declared: u32 },
    /// A record names a static that was not defined.
    StaticUndefined { of: &'a str, number: u32 },
    /// A record holds the address of a thread-local or of no place of it.
    AddressOfNone { of: &'a str, place: u32 },
    /// A datum of a record does not place.
    Datum { of: &'a str, why: PlaceError },
    /// A static defined by a function's record.
    StaticByFunction { number: u32, of: &'a str },
    /// A static defined twice.
    StaticTwice { number: u32, of: &'a str },
    /// A thread-local static on an instruction set with none yet ([`Why::ThreadLocal`]).
    ThreadLocalOn { of: &'a str, arch: Arch },
    /// A static's value does not place.
    Static { of: &'a str, why: PlaceError },
    /// A static has no place.
    StaticNoPlace { number: u32 },
    /// A function's pool does not lay out.
    Pool { of: &'a str, why: PlaceError },
    /// A function's placed length differs from its bind's, or the bind's is 0.
    BindLength { of: &'a str, placed: u64, said: u64 },
    /// A bind's alignment is invalid or insufficient for its record.
    BindAlign { of: &'a str, align: u64 },
    /// A body ends past the address space.
    EndsPastAddressSpace { of: &'a str },
    /// A thread-local access of a place that is none.
    TlsAccessNone { of: &'a str, place: u32 },
    /// A thread-local access of the record's own bytes.
    TlsAccessOwn { of: &'a str },
    /// Code that reaches what is outside the mapping relative to itself ([`Why::Relative`]).
    Relative { of: &'a str, why: PlaceError },
    /// A function's code does not place.
    Place { of: &'a str, why: PlaceError },
    /// A function's unwind entry cannot be written.
    Unwind { of: &'a str, why: FrameError },
    /// A record named and not given.
    NotGiven { id: RecordId },
    /// A page size that is no power of two.
    Page { page: u64 },
    /// The launcher's mapping cannot be placed at the given base.
    Mapping { base: u64, page: u64, len: u64 },
    /// More slots than a launcher's table holds.
    TooManySlots { slots: u32, most: u64 },
    /// A record of another instruction set than the launcher's.
    OtherArch { of: &'a str, record: Arch, launcher: Arch },
    /// The entry's slot past those declared.
    EntryPastDeclared { entry: u32, declared: u32 },
    /// An initializer static with no address.
    InitNoAddress { number: u32 },
    /// More bytes of code and data than one message carries ([`Why::Long`]).
    Long { bytes: usize, most: usize },

    // Bytes that are no image of this layout ([`Image::decode`], [`Why::Layout`]).
    /// The bytes end inside a field.
    Ends { what: &'static str, at: usize, len: usize },
    /// A length past the address space.
    LengthPastAddressSpace { what: &'static str, len: u64 },
    /// A count of items more than the bytes left hold.
    Count { what: &'static str, count: u64 },
    /// Text that is not UTF-8.
    NotText { what: &'static str },
    /// The first 8 bytes are not the magic.
    Magic,
    /// An image of another layout version.
    Version { version: u32 },
    /// An instruction set this layout has not.
    ArchCode { code: u8 },
    /// A system this layout has not.
    OsCode { code: u8 },
    /// The mapping does not match the declared architecture and page size.
    Geometry,
    /// A zero-sized or misaligned body.
    BodyShape { name: &'a str },
    /// A range past the bytes of the code or the data.
    OutOfRange { what: &'static str, at: u64, len: u64, space: u64, data: bool },
    /// A fix of a kind this layout has not.
    FixKind { kind: u8 },
    /// A flag other than 0 or 1, or a nonzero unused field.
    InvalidField { what: &'static str, value: u64 },
    /// A thread-local with an invalid initializer or allocation layout.
    TlsShape,
    /// A static of a kind and value this image has not.
    StaticKind { kind: u8, value: u64 },
    /// A body of a tier this layout has not.
    TierCode { code: u8 },
    /// A body in a slot past those the image declares.
    BodySlot { name: &'a str, slot: u32, slots: u32 },
    /// Bytes after the image.
    Trailing { bytes: usize },
    /// The image's entry slot past those it declares.
    ImageEntry { entry: u32, slots: u32 },
    /// A fix against a symbol or thread-local the image does not list.
    FixUnlisted { base: Base },
    /// An initializer static with no address in the image.
    ImageInitNoAddress { number: u32 },

    // Addresses that do not fit the image ([`Image::rebase`]).
    /// Addresses for another count of outside symbols or thread-locals.
    BasesDiffer { outside: usize, tls: usize, given_outside: usize, given_tls: usize },
    /// A fix past its bytes.
    FixPastBytes { at: u64 },
}

impl ImageError<'_> {
    /// The case: which of [`Why`] this refusal is.
    pub const fn why(&self) -> Why {
        match self {
            ImageError::AlignedPastPage { .. } => Why::Alignment,
            ImageError::ThreadLocalOn { .. } => Why::ThreadLocal,
            ImageError::Relative { .. } => Why::Relative,
            ImageError::Long { .. } => Why::Long,
            ImageError::Ends { .. }
            | ImageError::LengthPastAddressSpace { .. }
            | ImageError::Count { .. }
            | ImageError::NotText { .. }
            | ImageError::Magic
            | ImageError::Version { .. }
            | ImageError::ArchCode { .. }
            | ImageError::OsCode { .. }
            | ImageError::Geometry
            | ImageError::BodyShape { .. }
            | ImageError::OutOfRange { .. }
            | ImageError::FixKind { .. }
            | ImageError::InvalidField { .. }
            | ImageError::TlsShape
            | ImageError::StaticKind { .. }
            | ImageError::TierCode { .. }
            | ImageError::BodySlot { .. }
            | ImageError::Trailing { .. }
            | ImageError::ImageEntry { .. }
            | ImageError::FixUnlisted { .. }
            | ImageError::ImageInitNoAddress { .. } => Why::Layout,
            ImageError::PastAddressSpace { .. }
            | ImageError::Numbers { .. }
            | ImageError::SlotPastDeclared { .. }
            | ImageError::StaticUndefined { .. }
            | ImageError::AddressOfNone { .. }
            | ImageError::Datum { .. }
            | ImageError::StaticByFunction { .. }
            | ImageError::StaticTwice { .. }
            | ImageError::Static { .. }
            | ImageError::StaticNoPlace { .. }
            | ImageError::Pool { .. }
            | ImageError::BindLength { .. }
            | ImageError::BindAlign { .. }
            | ImageError::EndsPastAddressSpace { .. }
            | ImageError::TlsAccessNone { .. }
            | ImageError::TlsAccessOwn { .. }
            | ImageError::Place { .. }
            | ImageError::Unwind { .. }
            | ImageError::NotGiven { .. }
            | ImageError::Page { .. }
            | ImageError::Mapping { .. }
            | ImageError::TooManySlots { .. }
            | ImageError::OtherArch { .. }
            | ImageError::EntryPastDeclared { .. }
            | ImageError::InitNoAddress { .. }
            | ImageError::BasesDiffer { .. }
            | ImageError::FixPastBytes { .. } => Why::Input,
        }
    }

    /// The record the refusal is about, by name, when it is about one.
    pub const fn record(&self) -> Option<&str> {
        match *self {
            ImageError::AlignedPastPage { of, .. }
            | ImageError::PastAddressSpace { of, .. }
            | ImageError::Numbers { of, .. }
            | ImageError::SlotPastDeclared { of, .. }
            | ImageError::StaticUndefined { of, .. }
            | ImageError::AddressOfNone { of, .. }
            | ImageError::Datum { of, .. }
            | ImageError::StaticByFunction { of, .. }
            | ImageError::StaticTwice { of, .. }
            | ImageError::ThreadLocalOn { of, .. }
            | ImageError::Static { of, .. }
            | ImageError::Pool { of, .. }
            | ImageError::BindLength { of, .. }
            | ImageError::BindAlign { of, .. }
            | ImageError::EndsPastAddressSpace { of }
            | ImageError::TlsAccessNone { of, .. }
            | ImageError::TlsAccessOwn { of }
            | ImageError::Relative { of, .. }
            | ImageError::Place { of, .. }
            | ImageError::Unwind { of, .. }
            | ImageError::OtherArch { of, .. } => Some(of),
            ImageError::BodySlot { name, .. } | ImageError::BodyShape { name } => Some(name),
            ImageError::StaticNoPlace { .. }
            | ImageError::NotGiven { .. }
            | ImageError::Page { .. }
            | ImageError::Mapping { .. }
            | ImageError::TooManySlots { .. }
            | ImageError::EntryPastDeclared { .. }
            | ImageError::InitNoAddress { .. }
            | ImageError::Long { .. }
            | ImageError::Ends { .. }
            | ImageError::LengthPastAddressSpace { .. }
            | ImageError::Count { .. }
            | ImageError::NotText { .. }
            | ImageError::Magic
            | ImageError::Version { .. }
            | ImageError::ArchCode { .. }
            | ImageError::OsCode { .. }
            | ImageError::Geometry
            | ImageError::OutOfRange { .. }
            | ImageError::FixKind { .. }
            | ImageError::InvalidField { .. }
            | ImageError::TlsShape
            | ImageError::StaticKind { .. }
            | ImageError::TierCode { .. }
            | ImageError::Trailing { .. }
            | ImageError::ImageEntry { .. }
            | ImageError::FixUnlisted { .. }
            | ImageError::ImageInitNoAddress { .. }
            | ImageError::BasesDiffer { .. }
            | ImageError::FixPastBytes { .. } => None,
        }
    }
}

impl fmt::Display for ImageError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ImageError::AlignedPastPage { of, align, page } => write!(
                f,
                "`{of}` is aligned to {align} bytes, past a page ({page}): its address in one process is not \
                 aligned in another"
            ),
            ImageError::PastAddressSpace { of, size } => write!(f, "`{of}` is {size} bytes, past the address space"),
            ImageError::Numbers { of, names, gives } => {
                write!(f, "`{of}` names {names} functions and statics and its bind gives {gives} numbers")
            }
            ImageError::SlotPastDeclared { of, slot, declared } => {
                write!(f, "`{of}` names slot {slot}, and {declared} are declared")
            }
            ImageError::StaticUndefined { of, number } => {
                write!(f, "`{of}` names static {number}, which was not defined")
            }
            ImageError::AddressOfNone { of, place } => write!(
                f,
                "`{of}` holds the address of place {place}, which is a thread-local or none of its places"
            ),
            ImageError::Datum { of, why } => write!(f, "a datum of `{of}`: {why}"),
            ImageError::StaticByFunction { number, of } => {
                write!(f, "static {number} is defined by `{of}`, a function's record")
            }
            ImageError::StaticTwice { number, of } => write!(f, "static {number} (`{of}`) is defined twice"),
            ImageError::ThreadLocalOn { of, arch } => write!(
                f,
                "`{of}` is a thread-local static, and the launcher has no thread-locals on {arch:?} yet"
            ),
            ImageError::Static { of, why } => write!(f, "the static `{of}`: {why}"),
            ImageError::StaticNoPlace { number } => write!(f, "static {number} has no place"),
            ImageError::Pool { of, why } | ImageError::Relative { of, why } | ImageError::Place { of, why } => {
                write!(f, "`{of}`: {why}")
            }
            ImageError::BindLength { of, placed, said } => {
                write!(f, "`{of}` is {placed} bytes placed, and its bind says {said}")
            }
            ImageError::BindAlign { of, align } => {
                write!(f, "`{of}` has an invalid or insufficient bind alignment of {align} bytes")
            }
            ImageError::EndsPastAddressSpace { of } => write!(f, "`{of}` ends past the address space"),
            ImageError::TlsAccessNone { of, place } => {
                write!(f, "`{of}`: a thread-local access of place {place}, which is none")
            }
            ImageError::TlsAccessOwn { of } => write!(f, "`{of}`: a thread-local access of its own bytes"),
            ImageError::Unwind { of, why } => write!(f, "`{of}`: its unwind entry: {why}"),
            ImageError::NotGiven { id } => {
                let [a, b, c, d, ..] = id.0;
                write!(f, "record {} is named and was not given", blaze_hex::Hex(&[a, b, c, d]))
            }
            ImageError::Page { page } => write!(f, "a page of {page} bytes is no power of two"),
            ImageError::Mapping { base, page, len } => {
                write!(f, "cannot map {len} bytes at {base:#x} in pages of {page} bytes")
            }
            ImageError::Geometry => f.write_str("image geometry differs from the declared layout"),
            ImageError::BodyShape { name } => write!(f, "body of `{name}` is empty or misaligned"),
            ImageError::TooManySlots { slots, most } => {
                write!(f, "{slots} slots, past the {most} a launcher's table holds")
            }
            ImageError::OtherArch { of, record, launcher } => {
                write!(f, "`{of}` is code for {record:?}, and the launcher is {launcher:?}")
            }
            ImageError::EntryPastDeclared { entry, declared } => {
                write!(f, "the entry is slot {entry}, and {declared} are declared")
            }
            ImageError::InitNoAddress { number } => {
                write!(f, "static {number} is an initializer and has no address")
            }
            ImageError::Long { bytes, most } => {
                write!(f, "{bytes} bytes of code and data, more than the {most} one message carries")
            }
            ImageError::Ends { what, at, len } => write!(f, "the image ends inside {what} (byte {at} of {len})"),
            ImageError::LengthPastAddressSpace { what, len } => {
                write!(f, "{what} of {len} bytes, past the address space")
            }
            ImageError::Count { what, count } => write!(f, "{count} {what}, more than the image has bytes for"),
            ImageError::NotText { what } => write!(f, "{what} that is not UTF-8"),
            ImageError::Magic => {
                f.write_str("the bytes are no image of placed code (their first 8 are not `blazeimg`)")
            }
            ImageError::Version { version } => write!(
                f,
                "an image of layout {version}; this launcher reads layout {VERSION}: the daemon and the \
                 launcher are of two versions of blaze"
            ),
            ImageError::ArchCode { code } => write!(f, "instruction set {code}, which this layout has not"),
            ImageError::OsCode { code } => write!(f, "system {code}, which this layout has not"),
            ImageError::OutOfRange { what, at, len, space, data } => write!(
                f,
                "{what} at {at} of {len} bytes, past the {space} bytes of its {}",
                if data { "data" } else { "code" }
            ),
            ImageError::FixKind { kind } => write!(f, "a fix of kind {kind}, which this layout has not"),
            ImageError::InvalidField { what, value } => write!(f, "invalid value {value} for {what}"),
            ImageError::TlsShape => f.write_str("a thread-local with an invalid initializer or allocation layout"),
            ImageError::StaticKind { kind, value } => {
                write!(f, "a static of kind {kind} and value {value}, which this image has not")
            }
            ImageError::TierCode { code } => write!(f, "a body of tier {code}, which this layout has not"),
            ImageError::BodySlot { name, slot, slots } => {
                write!(f, "`{name}` is in slot {slot}, and the image declares {slots}")
            }
            ImageError::Trailing { bytes } => write!(f, "{bytes} bytes after the image"),
            ImageError::ImageEntry { entry, slots } => {
                write!(f, "the entry is slot {entry}, and the image declares {slots}")
            }
            ImageError::FixUnlisted { base } => write!(f, "a fix against {base:?}, which the image does not list"),
            ImageError::ImageInitNoAddress { number } => {
                write!(f, "static {number} is an initializer and has no address in the image")
            }
            ImageError::BasesDiffer { outside, tls, given_outside, given_tls } => write!(
                f,
                "the image names {outside} outside symbols and {tls} thread-locals, and addresses were given \
                 for {given_outside} and {given_tls}"
            ),
            ImageError::FixPastBytes { at } => write!(f, "a fix at {at} past its bytes"),
        }
    }
}

impl core::error::Error for ImageError<'_> {}

/// What a place of a record is, for a fix.
#[derive(Clone, Copy)]
enum Class {
    Function,
    Data,
    Outside(u32),
    Tls(u32),
}

/// What each place of a record is bound to, and what it is for a fix ([`Layer::bounds`]).
struct Places<'a> {
    alloc: Alloc<'a>,
    bounds: CapVec<Bound>,
    classes: CapVec<Class>,
    addresses: CapVec<u64>,
}

impl Drop for Places<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.addresses.clear_and_free();
            self.classes.clear_and_free();
            self.bounds.clear_and_free();
        }
    }
}

struct Layer<'a, 'b, 'c> {
    limits: ImageLimits,
    input: Input<'a>,
    bases: Bases<'b>,
    image: Image,
    /// The caller's allocator for records, placement tables and scratch bytes.
    alloc: Alloc<'c>,
    /// One datum's, static's, body's or unwind entry's bytes on their way in.
    scratch: &'c mut CapVec<u8>,
}

/// Callers have already checked that the alignment is a power of two.
fn aligned_offset(len: usize, align: u64) -> Option<u64> {
    let mask = align.checked_sub(1)?;
    wide(len).checked_add(mask).map(|n| n & !mask)
}

/// Write a placed record into its reserved range, including zero-length records.
fn write_at<'r>(bytes: &mut [u8], at: u64, src: &[u8], of: &'r str) -> Result<(), ImageError<'r>> {
    let error = ImageError::EndsPastAddressSpace { of };
    let Ok(start) = usize::try_from(at) else { return Err(error) };
    let end = start.checked_add(src.len()).ok_or(error)?;
    bytes.get_mut(start..end).ok_or(error)?.copy_from_slice(src);
    Ok(())
}

impl<'c> Layer<'_, '_, 'c> {
    /// Hands out `size` bytes of the data aligned to `align`, zeroed: their offset.
    fn reserve<'r>(&mut self, size: u64, align: u64, of: &'r str) -> Result<u64, ImageError<'r>> {
        if !align.is_power_of_two() || align > self.input.page {
            // The data's first byte is aligned to a page and no more: an offset aligned
            // past it is not an aligned address in every process.
            return Err(ImageError::AlignedPastPage { of, align, page: self.input.page });
        }
        let at = aligned_offset(self.image.data.len(), align)
            .ok_or(ImageError::PastAddressSpace { of, size })?;
        let Some(end) = at.checked_add(size.max(1)) else {
            return Err(ImageError::PastAddressSpace { of, size });
        };
        let end = self.limits.end(end, self.image.area.len(), of)?;
        if self.bases.data.checked_add(wide(end)).is_none() {
            return Err(ImageError::PastAddressSpace { of, size });
        }
        self.image.data.resize(end, 0);
        Ok(at)
    }

    fn outside(&mut self, name: &str, weak: bool) -> Result<u32, ImageError<'static>> {
        let symbols = &mut self.image.outside;
        let found = symbols.iter().position(|it| it.0 == name && it.1 == weak);
        let at = found.unwrap_or(symbols.len());
        let Ok(index) = u32::try_from(at) else {
            return Err(ImageError::InvalidField { what: "an outside symbol index", value: wide(at) });
        };
        if found.is_none() {
            symbols.push((String::from(name), weak));
        }
        Ok(index)
    }

    /// What each place of `record` is, the numbers of its function and static places taken
    /// from `refs` in order.
    fn bounds<'r>(&mut self, record: &Record<'r>, refs: List<'_, u32>) -> Result<Places<'c>, ImageError<'r>> {
        let names = record.numbered();
        let gives = refs.len();
        let mismatch = ImageError::Numbers { of: record.name, names, gives };
        if gives != names {
            return Err(mismatch);
        }
        let mut numbers = refs.iter();
        let places = record.places.len();
        let mut tables = Places {
            alloc: self.alloc,
            bounds: CapVec::new(),
            classes: CapVec::new(),
            addresses: CapVec::new(),
        };
        with alloc = self.alloc {
            if tables.bounds.try_reserve_exact(places).is_err() || tables.classes.try_reserve_exact(places).is_err() {
                return Err(ImageError::Count { what: "places", count: wide(places) });
            }
        }
        for named in record.places.iter() {
            let (bound, class) = match named {
                Named::Function => {
                    let slot = numbers.next().ok_or(mismatch)?;
                    if slot >= self.input.slots {
                        return Err(ImageError::SlotPastDeclared {
                            of: record.name,
                            slot,
                            declared: self.input.slots,
                        });
                    }
                    let geometry = self.image.geometry;
                    let word = self.bases.code + u64::from(slot) * 8;
                    let thunk = self.bases.code + geometry.thunks + u64::from(slot) * geometry.thunk;
                    (Bound::Function { word, thunk }, Class::Function)
                }
                Named::Static => {
                    let number = numbers.next().ok_or(mismatch)?;
                    match self.image.statics.get(crate::index(number)).copied().flatten() {
                        Some(StaticAt::Data(at)) => (Bound::At(self.bases.data + at), Class::Data),
                        Some(StaticAt::Tls(var)) => {
                            let arg = self.bases.tls.get(crate::index(var)).copied().unwrap_or(0);
                            (Bound::Tls { thunk: self.bases.tls_thunk, arg }, Class::Tls(var))
                        }
                        None => return Err(ImageError::StaticUndefined { of: record.name, number }),
                    }
                }
                Named::Extern(name) | Named::Weak(name) => {
                    let outside = self.outside(name, matches!(named, Named::Weak(_)))?;
                    let at = self.bases.outside.get(crate::index(outside)).copied().unwrap_or(0);
                    (Bound::At(at), Class::Outside(outside))
                }
            };
            with alloc = self.alloc {
                tables.bounds.push(bound);
                tables.classes.push(class);
            }
        }
        self.data_of(record, &mut tables)?;
        Ok(tables)
    }

    /// What an absolute word against `to` is an address of.
    fn base<'r>(to: To, classes: &[Class], of: &'r str) -> Result<Base, ImageError<'r>> {
        match to {
            To::Own => Ok(Base::Code),
            To::Data(_) => Ok(Base::Data),
            To::Place(place) => match classes.get(crate::index(place)) {
                Some(Class::Function) => Ok(Base::Code),
                Some(Class::Data) => Ok(Base::Data),
                Some(Class::Outside(outside)) => Ok(Base::Outside(*outside)),
                Some(Class::Tls(_)) | None => Err(ImageError::AddressOfNone { of, place }),
            },
        }
    }

    /// The fixes of bytes whose every fixup is an absolute address ([`place::place_datum`],
    /// [`place::place_static`]), written at `at` of the data.
    fn absolute<'r>(
        &mut self,
        fixups: impl Iterator<Item = crate::record::Fixup>,
        at: u64,
        classes: &[Class],
        of: &'r str,
    ) -> Result<(), ImageError<'r>> {
        for fixup in fixups {
            let base = Self::base(fixup.to, classes, of)?;
            self.image.fixes.push(Fix { data: true, at: at + u64::from(fixup.at), base });
        }
        Ok(())
    }

    /// Place any missing data and record every datum's address.
    fn data_of<'r>(&mut self, record: &Record<'r>, tables: &mut Places<'_>) -> Result<(), ImageError<'r>> {
        let Places { bounds, classes, addresses, .. } = tables;
        with alloc = self.alloc {
            if addresses.try_reserve_exact(record.data.len()).is_err() {
                return Err(ImageError::Count { what: "data", count: wide(record.data.len()) });
            }
        }
        for datum in record.data.iter() {
            if let Some((_, at)) = self.image.datums.iter().find(|it| it.0 == datum.id) {
                with alloc = self.alloc { addresses.push(self.bases.data + at); }
                continue;
            }
            let at = self.reserve(wide(datum.bytes.len()), u64::from(datum.align), record.name)?;
            place::place_datum(&datum, bounds, addresses, &mut (&mut *self.scratch, self.alloc))
                .map_err(|why| ImageError::Datum { of: record.name, why })?;
            write_at(&mut self.image.data, at, self.scratch, record.name)?;
            self.absolute(datum.fixups.iter(), at, classes, record.name)?;
            self.image.datums.push((datum.id, at));
            with alloc = self.alloc { addresses.push(self.bases.data + at); }
        }
        Ok(())
    }

    fn statics<'r>(&mut self, records: &Records<'r>) -> Result<(), ImageError<'r>> {
        let defs = self.input.statics;
        let reserved = with alloc = self.alloc { CapVec::try_with_capacity(defs.len()) };
        let Ok(statics) = reserved else {
            return Err(ImageError::Count { what: "statics", count: wide(defs.len()) });
        };
        let alloc = self.alloc;
        let mut statics = LinearGuard::new(statics, |v| v.drop_with(alloc));
        // Every static's memory first, so that their values may name one another.
        for def in defs {
            let record = held(records, &def.record, self.input.arch)?;
            let What::Static { thread_local, .. } = record.what else {
                return Err(ImageError::StaticByFunction { number: def.number, of: record.name });
            };
            place::validate_static(&record).map_err(|why| ImageError::Static { of: record.name, why })?;
            let number = crate::index(def.number);
            // Even holes take a tag and an eight-byte value in the wire table.
            if number >= crate::index(crate::wire::LONGEST_FRAME) / 9 {
                return Err(ImageError::Count { what: "statics", count: u64::from(def.number) + 1 });
            }
            if self.image.statics.get(number).is_some_and(Option::is_some) {
                return Err(ImageError::StaticTwice { number: def.number, of: record.name });
            }
            if self.image.statics.len() <= number {
                self.image.statics.resize(number + 1, None);
            }
            let location = match thread_local {
                false => StaticAt::Data(self.reserve(record.size, u64::from(record.align), record.name)?),
                true => {
                    if !record.align.is_power_of_two() || u64::from(record.align) > self.input.page {
                        return Err(ImageError::AlignedPastPage {
                            of: record.name, align: u64::from(record.align), page: self.input.page,
                        });
                    }
                    if self.input.arch != Arch::Aarch64 {
                        return Err(ImageError::ThreadLocalOn { of: record.name, arch: self.input.arch });
                    }
                    let var = TlsVar {
                        size: record.size,
                        align: u64::from(record.align),
                        init: 0,
                        init_len: 0,
                    };
                    if !var.fits_layout() {
                        return Err(ImageError::PastAddressSpace { of: record.name, size: record.size });
                    }
                    let Ok(index) = u32::try_from(self.image.tls.len()) else {
                        return Err(ImageError::Count { what: "thread-locals", count: wide(self.image.tls.len()) });
                    };
                    self.image.tls.push(var);
                    StaticAt::Tls(index)
                }
            };
            let slot = self.image.statics.get_mut(number).ok_or(ImageError::StaticNoPlace { number: def.number })?;
            *slot = Some(location);
            with alloc = self.alloc { statics.push(record); }
        }
        // Place precisely the records whose lengths were reserved above.
        for (def, record) in defs.iter().zip(statics.iter().copied()) {
            let tables = self.bounds(&record, def.refs)?;
            let Places { bounds, classes, addresses, .. } = &tables;
            if record.bytes.is_empty() {
                // Zeroes are what the data holds already.
                continue;
            }
            let at = match self.image.statics.get(crate::index(def.number)).copied().flatten() {
                Some(StaticAt::Data(at)) => at,
                // A thread-local's initial bytes, which each thread's copy is made of.
                Some(StaticAt::Tls(var)) => {
                    let at = self.reserve(record.size, u64::from(record.align), record.name)?;
                    let var = self.image.tls.get_mut(crate::index(var)).ok_or(ImageError::TlsShape)?;
                    (var.init, var.init_len) = (at, record.size);
                    at
                }
                None => return Err(ImageError::StaticNoPlace { number: def.number }),
            };
            place::place_static(&record, bounds, addresses, &mut (&mut *self.scratch, self.alloc))
                .map_err(|why| ImageError::Static { of: record.name, why })?;
            write_at(&mut self.image.data, at, self.scratch, record.name)?;
            self.absolute(record.fixups.iter(), at, classes, record.name)?;
        }
        Ok(())
    }

    fn bodies<'r>(&mut self, records: &Records<'r>) -> Result<(), ImageError<'r>> {
        let binds = self.input.binds;
        // The mapping through the start of the area was checked by lay_in.
        let area = self.bases.code + self.image.geometry.area;
        for bind in binds {
            let record = held(records, &bind.record, self.input.arch)?;
            if bind.slot.0 >= self.input.slots {
                return Err(ImageError::SlotPastDeclared {
                    of: record.name, slot: bind.slot.0, declared: self.input.slots,
                });
            }
            let pool = place::pool(&record, self.alloc).map_err(|why| ImageError::Pool { of: record.name, why })?;
            if pool.len != bind.len || bind.len == 0 {
                return Err(ImageError::BindLength { of: record.name, placed: pool.len, said: bind.len });
            }
            let align = u64::from(bind.align);
            if !align.is_power_of_two() || !record.align.is_power_of_two() || bind.align < record.align {
                return Err(ImageError::BindAlign { of: record.name, align });
            }
            if align > self.input.page {
                return Err(ImageError::AlignedPastPage { of: record.name, align, page: self.input.page });
            }
            // As the core's area hands ranges out: each after the last, aligned.
            let at = aligned_offset(self.image.area.len(), align)
                .ok_or(ImageError::EndsPastAddressSpace { of: record.name })?;
            let Some(end) = at.checked_add(bind.len) else {
                return Err(ImageError::EndsPastAddressSpace { of: record.name });
            };
            let end = self.limits.end(end, self.image.data.len(), record.name)?;
            if area.checked_add(wide(end)).is_none() {
                return Err(ImageError::EndsPastAddressSpace { of: record.name });
            }
            self.image.area.resize(end, 0);
            let address = area + at;
            let tables = self.bounds(&record, bind.refs)?;
            let Places { bounds, classes, addresses, .. } = &tables;
            // Which of its words are addresses, before it is placed: code that cannot be moved
            // is refused as that, not as a fixup past its reach against addresses of no process.
            let mut refused = None;
            // Refusal discards the entire image, so fixes can be appended directly.
            let fixes = &mut self.image.fixes;
            place::absolutes(&record, &pool, |offset, abs| {
                let base = match abs {
                    Abs::Own => Ok(Base::Code),
                    Abs::Of(to) => Self::base(to, classes, record.name),
                    Abs::TlsThunk => Ok(Base::TlsThunk),
                    Abs::TlsArg(To::Place(place)) => match classes.get(crate::index(place)) {
                        Some(Class::Tls(var)) => Ok(Base::Tls(*var)),
                        Some(Class::Data | Class::Function | Class::Outside(_)) | None => {
                            Err(ImageError::TlsAccessNone { of: record.name, place })
                        }
                    },
                    Abs::TlsArg(To::Own | To::Data(_)) => Err(ImageError::TlsAccessOwn { of: record.name }),
                };
                match base {
                    Ok(base) => fixes.push(Fix { data: false, at: at + offset, base }),
                    Err(why) => refused = Some(why),
                }
            })
            .map_err(|why| ImageError::Relative { of: record.name, why })?;
            if let Some(why) = refused {
                return Err(why);
            }
            place::place(&record, &pool, address, bounds, addresses, &mut (&mut *self.scratch, self.alloc))
                .map_err(|why| ImageError::Place { of: record.name, why })?;
            if wide(self.scratch.len()) != bind.len {
                return Err(ImageError::BindLength { of: record.name, placed: wide(self.scratch.len()), said: bind.len });
            }
            write_at(&mut self.image.area, at, self.scratch, record.name)?;
            let frame = match &record.unwind {
                None => None,
                Some(unwind) => {
                    let invalid = |what, index: u32| ImageError::Place {
                        of: record.name,
                        why: PlaceError { at: None, what, value: u64::from(index) },
                    };
                    let personality = match unwind.personality {
                        None => None,
                        Some(index) => {
                            let Some(Bound::Function { thunk, .. }) = bounds.get(crate::index(index)) else {
                                return Err(invalid("unwind personality does not name a function", index));
                            };
                            Some(*thunk)
                        }
                    };
                    let lsda = match unwind.lsda {
                        None => None,
                        Some(index) => {
                            let Some(address) = addresses.get(crate::index(index)) else {
                                return Err(invalid("unwind data area does not name a datum", index));
                            };
                            Some(*address)
                        }
                    };
                    let made = frame::write_entry(
                        unwind, address, record.size, personality, lsda, &mut (&mut *self.scratch, self.alloc),
                    ).map_err(|why| ImageError::Unwind { of: record.name, why })?;
                    let entry = self.reserve(wide(self.scratch.len()), 8, record.name)?;
                    write_at(&mut self.image.data, entry, self.scratch, record.name)?;
                    let fixes = &mut self.image.fixes;
                    fixes.push(Fix { data: true, at: entry + wide(made.start), base: Base::Code });
                    if let Some(at) = made.personality {
                        fixes.push(Fix { data: true, at: entry + wide(at), base: Base::Code });
                    }
                    if let Some(at) = made.lsda {
                        fixes.push(Fix { data: true, at: entry + wide(at), base: Base::Data });
                    }
                    let Ok(fde) = u32::try_from(made.fde) else {
                        return Err(ImageError::Unwind { of: record.name, why: FrameError::EntryTooLong });
                    };
                    Some((entry, fde))
                }
            };
            self.image.bodies.push(BodyAt {
                slot: bind.slot,
                at,
                len: bind.len,
                align: bind.align,
                tier: bind.tier,
                code: bind.code,
                name: String::from(record.name),
                frame,
            });
        }
        Ok(())
    }
}

/// The record `id`, for the image's instruction set.
fn held<'r>(records: &Records<'r>, id: &RecordId, arch: Arch) -> Result<Record<'r>, ImageError<'r>> {
    let record = records(id).ok_or(ImageError::NotGiven { id: *id })?;
    if record.arch != arch {
        return Err(ImageError::OtherArch { of: record.name, record: record.arch, launcher: arch });
    }
    Ok(record)
}

/// What a launcher that starts with nothing has in its memory once it carried out `input`
/// (its statics defined, then its binds placed in one edit), with its mappings and its
/// process's symbols at `bases`: the image. `records` gives each record named, decoded.
///
/// With [`Bases::NONE`] this is the image the daemon keeps. With a process's own bases it
/// is, in `area` and `data`, what that image is after [`Image::rebase`] to them: the
/// refinement its test holds (`tests::image`).
///
/// What it uses on the way is in `alloc`; the image itself is on the global heap (see the
/// imports). `limits` are its caps, [`ImageLimits::SHIPPED`] where it ships.
pub fn lay_in<'r, A: Allocator + Copy>(
    input: &Input<'_>,
    records: &Records<'r>,
    bases: &Bases<'_>,
    alloc: A,
    limits: ImageLimits,
) -> Result<Image, ImageError<'r>> {
    if !input.page.is_power_of_two() {
        return Err(ImageError::Page { page: input.page });
    }
    if u64::from(input.slots) > Geometry::SLOTS {
        return Err(ImageError::TooManySlots { slots: input.slots, most: Geometry::SLOTS });
    }
    let geometry = Geometry::of(input.arch, input.page);
    bases.mappings(input.page, geometry.area, 0)?;
    let erased = Erased::new(alloc);
    let alloc = erased.handle();
    let mut scratch = LinearGuard::new(CapVec::new(), |bytes| bytes.drop_with(alloc));
    let mut layer = Layer {
        limits,
        input: *input,
        bases: *bases,
        image: Image {
            arch: input.arch,
            os: input.os,
            page: input.page,
            geometry,
            slots: input.slots,
            entry: input.entry,
            inits: input.inits.to_vec(),
            area: Vec::new(),
            data: Vec::new(),
            fixes: Vec::new(),
            outside: Vec::new(),
            tls: Vec::new(),
            statics: Vec::new(),
            datums: Vec::new(),
            bodies: Vec::new(),
        },
        alloc,
        scratch: &mut scratch,
    };
    layer.statics(records)?;
    layer.bodies(records)?;
    // Only an unbased image may keep zero placeholders for addresses supplied later.
    if bases != &Bases::NONE {
        bases.counts(&layer.image)?;
    }
    if input.entry.0 >= input.slots {
        return Err(ImageError::EntryPastDeclared { entry: input.entry.0, declared: input.slots });
    }
    for number in input.inits {
        if !matches!(layer.image.statics.get(crate::index(*number)), Some(Some(StaticAt::Data(_)))) {
            return Err(ImageError::InitNoAddress { number: *number });
        }
    }
    Ok(layer.image)
}

/// [`lay_in`] with what it uses on the way on the global heap and the shipped caps.
///
/// Deprecated (D170 C1): call [`lay_in`] with the allocator the caller holds. Kept for its
/// callers blaze-launch-rt drive.rs (the image the daemon keeps) and launch-rt tests.rs:534,
/// :633, until each names one.
pub fn lay<'r>(input: &Input<'_>, records: &Records<'r>, bases: &Bases<'_>) -> Result<Image, ImageError<'r>> {
    lay_in(input, records, bases, crate::KEPT, ImageLimits::SHIPPED)
}

struct Out<'a, O: Bytes>(&'a mut O);

impl<O: Bytes> Out<'_, O> {
    fn u8(&mut self, value: u8) {
        self.0.push(value);
    }

    fn u32(&mut self, value: u32) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }

    fn u64(&mut self, value: u64) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.u64(wide(bytes.len()));
        self.0.extend_from_slice(bytes);
    }
}

struct In<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> In<'a> {
    fn take(&mut self, len: usize, what: &'static str) -> Result<&'a [u8], ImageError<'a>> {
        let error = ImageError::Ends { what, at: self.at, len: self.bytes.len() };
        let end = self.at.checked_add(len).ok_or(error)?;
        let taken = self.bytes.get(self.at..end).ok_or(error)?;
        self.at = end;
        Ok(taken)
    }

    fn u8(&mut self, what: &'static str) -> Result<u8, ImageError<'a>> {
        self.take(1, what)?.first().copied()
            .ok_or(ImageError::Ends { what, at: self.at, len: self.bytes.len() })
    }

    fn flag(&mut self, what: &'static str) -> Result<bool, ImageError<'a>> {
        match self.u8(what)? {
            0 => Ok(false),
            1 => Ok(true),
            value => Err(ImageError::InvalidField { what, value: u64::from(value) }),
        }
    }

    fn u32(&mut self, what: &'static str) -> Result<u32, ImageError<'a>> {
        let mut word = [0; 4];
        word.copy_from_slice(self.take(4, what)?);
        Ok(u32::from_le_bytes(word))
    }

    fn u64(&mut self, what: &'static str) -> Result<u64, ImageError<'a>> {
        let mut word = [0; 8];
        word.copy_from_slice(self.take(8, what)?);
        Ok(u64::from_le_bytes(word))
    }

    fn id(&mut self, what: &'static str) -> Result<[u8; 32], ImageError<'a>> {
        let mut id = [0; 32];
        id.copy_from_slice(self.take(32, what)?);
        Ok(id)
    }

    fn bytes(&mut self, what: &'static str) -> Result<&'a [u8], ImageError<'a>> {
        let len = self.u64(what)?;
        let Ok(len) = usize::try_from(len) else {
            return Err(ImageError::LengthPastAddressSpace { what, len });
        };
        self.take(len, what)
    }

    /// Bound the rows by remaining wire bytes before reserving their in-memory layout.
    fn table<T>(&mut self, least: usize, what: &'static str) -> Result<(usize, Vec<T>), ImageError<'a>> {
        let count = self.u64(what)?;
        let left = (self.bytes.len() - self.at) / least.max(1);
        let rows = match usize::try_from(count) {
            Ok(rows) if rows <= left => rows,
            Ok(_) | Err(_) => return Err(ImageError::Count { what, count }),
        };
        let mut table = Vec::new();
        if table.try_reserve_exact(rows).is_err() {
            return Err(ImageError::Count { what, count });
        }
        Ok((rows, table))
    }

    /// Text in the image's bytes, borrowed from them.
    fn text(&mut self, what: &'static str) -> Result<&'a str, ImageError<'a>> {
        let bytes = self.bytes(what)?;
        let Ok(text) = core::str::from_utf8(bytes) else { return Err(ImageError::NotText { what }) };
        Ok(text)
    }
}

impl Image {
    /// Writes the image onto the end of `out`.
    pub fn encode<O: Bytes>(&self, out: &mut O) {
        let mut to = Out(out);
        to.0.extend_from_slice(MAGIC);
        to.u32(VERSION);
        to.u8(match self.arch {
            Arch::X86_64 => 0,
            Arch::Aarch64 => 1,
        });
        to.u8(match self.os {
            Os::Linux => 0,
            Os::Macos => 1,
        });
        to.u64(self.page);
        to.u64(self.geometry.thunks);
        to.u64(self.geometry.thunk);
        to.u64(self.geometry.area);
        to.u32(self.slots);
        to.u32(self.entry.0);
        to.u64(wide(self.inits.len()));
        for number in &self.inits {
            to.u32(*number);
        }
        to.bytes(&self.area);
        to.bytes(&self.data);
        to.u64(wide(self.fixes.len()));
        for fix in &self.fixes {
            to.u8(u8::from(fix.data));
            let (kind, index) = match fix.base {
                Base::Code => (0, 0),
                Base::Data => (1, 0),
                Base::Outside(at) => (2, at),
                Base::TlsThunk => (3, 0),
                Base::Tls(at) => (4, at),
            };
            to.u8(kind);
            to.u32(index);
            to.u64(fix.at);
        }
        to.u64(wide(self.outside.len()));
        for (name, weak) in &self.outside {
            to.u8(u8::from(*weak));
            to.bytes(name.as_bytes());
        }
        to.u64(wide(self.tls.len()));
        for var in &self.tls {
            to.u64(var.size);
            to.u64(var.align);
            to.u64(var.init);
            to.u64(var.init_len);
        }
        to.u64(wide(self.statics.len()));
        for of in &self.statics {
            match of {
                None => {
                    to.u8(0);
                    to.u64(0);
                }
                Some(StaticAt::Data(at)) => {
                    to.u8(1);
                    to.u64(*at);
                }
                Some(StaticAt::Tls(var)) => {
                    to.u8(2);
                    to.u64(u64::from(*var));
                }
            }
        }
        to.u64(wide(self.datums.len()));
        for (id, at) in &self.datums {
            to.0.extend_from_slice(id);
            to.u64(*at);
        }
        to.u64(wide(self.bodies.len()));
        for body in &self.bodies {
            to.u32(body.slot.0);
            to.u64(body.at);
            to.u64(body.len);
            to.u32(body.align);
            to.u8(match body.tier {
                Tier::Zero => 0,
                Tier::Optimized => 1,
            });
            to.0.extend_from_slice(&body.code.0);
            match body.frame {
                None => {
                    to.u8(0);
                    to.u64(0);
                    to.u32(0);
                }
                Some((entry, fde)) => {
                    to.u8(1);
                    to.u64(entry);
                    to.u32(fde);
                }
            }
            to.bytes(body.name.as_bytes());
        }
    }

    /// Reads an image's bytes, all of them, and checks every offset in its tables against
    /// the bytes it is an offset into: nothing read from a decoded image is out of range.
    ///
    /// Every refusal is of [`Why::Layout`]; a body's name it borrows from `bytes`.
    pub fn decode(bytes: &[u8]) -> Result<Image, ImageError<'_>> {
        let mut from = In { bytes, at: 0 };
        if from.take(8, "its magic")? != MAGIC {
            return Err(ImageError::Magic);
        }
        let version = from.u32("its version")?;
        if version != VERSION {
            return Err(ImageError::Version { version });
        }
        let arch = match from.u8("its instruction set")? {
            0 => Arch::X86_64,
            1 => Arch::Aarch64,
            code => return Err(ImageError::ArchCode { code }),
        };
        let os = match from.u8("its system")? {
            0 => Os::Linux,
            1 => Os::Macos,
            code => return Err(ImageError::OsCode { code }),
        };
        let page = from.u64("its page size")?;
        let geometry = Geometry {
            thunks: from.u64("its geometry")?,
            thunk: from.u64("its geometry")?,
            area: from.u64("its geometry")?,
        };
        let slots = from.u32("its slots")?;
        if !page.is_power_of_two() || geometry != Geometry::of(arch, page) || u64::from(slots) > Geometry::SLOTS {
            return Err(ImageError::Geometry);
        }
        let entry = Slot(from.u32("its entry")?);
        let (count, mut inits) = from.table(4, "initializers")?;
        for _ in 0..count {
            inits.push(from.u32("an initializer")?);
        }
        let area = from.bytes("its code")?.to_vec();
        let data = from.bytes("its data")?.to_vec();
        let within = |data_space: bool, at: u64, len: u64, what: &'static str| {
            let space = wide(if data_space { data.len() } else { area.len() });
            match at.checked_add(len) {
                Some(end) if end <= space => Ok(()),
                Some(_) | None => Err(ImageError::OutOfRange { what, at, len, space, data: data_space }),
            }
        };
        let (count, mut fixes) = from.table(14, "fixes")?;
        for _ in 0..count {
            let in_data = from.flag("a fix's data flag")?;
            let kind = from.u8("a fix")?;
            let index = from.u32("a fix")?;
            let at = from.u64("a fix")?;
            let base = match kind {
                0 | 1 | 3 if index != 0 => {
                    return Err(ImageError::InvalidField { what: "an unused fix index", value: u64::from(index) });
                }
                0 => Base::Code,
                1 => Base::Data,
                2 => Base::Outside(index),
                3 => Base::TlsThunk,
                4 => Base::Tls(index),
                kind => return Err(ImageError::FixKind { kind }),
            };
            within(in_data, at, 8, "a fix")?;
            fixes.push(Fix { data: in_data, at, base });
        }
        let (count, mut outside) = from.table(9, "outside symbols")?;
        for _ in 0..count {
            let weak = from.flag("an outside symbol's weak flag")?;
            outside.push((String::from(from.text("an outside symbol's name")?), weak));
        }
        let (count, mut tls) = from.table(32, "thread-locals")?;
        for _ in 0..count {
            let var = TlsVar {
                size: from.u64("a thread-local")?,
                align: from.u64("a thread-local")?,
                init: from.u64("a thread-local")?,
                init_len: from.u64("a thread-local")?,
            };
            within(true, var.init, var.init_len, "a thread-local's initial bytes")?;
            if var.init_len == 0 && var.init != 0 {
                return Err(ImageError::InvalidField { what: "an unused thread-local initializer", value: var.init });
            }
            if var.init_len > var.size || !var.fits_layout() || var.align > page {
                return Err(ImageError::TlsShape);
            }
            tls.push(var);
        }
        let (count, mut statics) = from.table(9, "statics")?;
        for _ in 0..count {
            let kind = from.u8("a static")?;
            let value = from.u64("a static")?;
            statics.push(match kind {
                0 if value == 0 => None,
                1 => {
                    within(true, value, 1, "a static")?;
                    Some(StaticAt::Data(value))
                }
                2 if value < wide(tls.len()) => {
                    let Ok(index) = u32::try_from(value) else {
                        return Err(ImageError::StaticKind { kind, value });
                    };
                    Some(StaticAt::Tls(index))
                }
                _ => return Err(ImageError::StaticKind { kind, value }),
            });
        }
        let (count, mut datums) = from.table(40, "data")?;
        for _ in 0..count {
            let id = from.id("a datum")?;
            let at = from.u64("a datum")?;
            within(true, at, 1, "a datum")?;
            datums.push((id, at));
        }
        let (count, mut bodies) = from.table(78, "bodies")?;
        for _ in 0..count {
            let slot = Slot(from.u32("a body")?);
            let at = from.u64("a body")?;
            let len = from.u64("a body")?;
            let align = from.u32("a body")?;
            let tier = match from.u8("a body")? {
                0 => Tier::Zero,
                1 => Tier::Optimized,
                code => return Err(ImageError::TierCode { code }),
            };
            let code = CodeId(from.id("a body")?);
            let has = from.flag("a body's unwind flag")?;
            let entry = from.u64("a body")?;
            let fde = from.u32("a body")?;
            let name = from.text("a body's name")?;
            within(false, at, len, "a body")?;
            if len == 0 || !align.is_power_of_two() || u64::from(align) > page || at % u64::from(align) != 0 {
                return Err(ImageError::BodyShape { name });
            }
            if slot.0 >= slots {
                return Err(ImageError::BodySlot { name, slot: slot.0, slots });
            }
            let frame = match has {
                false if entry != 0 => {
                    return Err(ImageError::InvalidField { what: "an unused unwind entry", value: entry });
                }
                false if fde != 0 => {
                    return Err(ImageError::InvalidField { what: "an unused FDE", value: u64::from(fde) });
                }
                false => None,
                true => {
                    within(true, entry, u64::from(fde) + 8, "an unwind entry")?;
                    Some((entry, fde))
                }
            };
            bodies.push(BodyAt { slot, at, len, align, tier, code, name: String::from(name), frame });
        }
        if from.at != bytes.len() {
            return Err(ImageError::Trailing { bytes: bytes.len() - from.at });
        }
        if entry.0 >= slots {
            return Err(ImageError::ImageEntry { entry: entry.0, slots });
        }
        for fix in &fixes {
            fix.base.check_index(outside.len(), tls.len())?;
        }
        for number in &inits {
            if !matches!(statics.get(crate::index(*number)), Some(Some(StaticAt::Data(_)))) {
                return Err(ImageError::ImageInitNoAddress { number: *number });
            }
        }
        Ok(Image { arch, os, page, geometry, slots, entry, inits, area, data, fixes, outside, tls, statics, datums, bodies })
    }

    /// Makes `area` and `data` what they are in a process whose mappings and symbols are at
    /// `bases`: adds to each absolute word where what it is an address of is. For an image
    /// made against [`Bases::NONE`] ([`lay`]'s), once.
    pub fn rebase(&mut self, bases: &Bases<'_>) -> Result<(), ImageError<'static>> {
        let code = self.geometry.area.checked_add(wide(self.area.len())).ok_or(ImageError::Geometry)?;
        bases.mappings(self.page, code, wide(self.data.len()))?;
        bases.counts(self)?;
        // The tables are public. Check every index and destination before changing any word.
        for fix in &self.fixes {
            fix.base.check_index(bases.outside.len(), bases.tls.len())?;
            let len = if fix.data { self.data.len() } else { self.area.len() };
            if fix.at.checked_add(8).map_or(true, |end| end > wide(len)) {
                return Err(ImageError::FixPastBytes { at: fix.at });
            }
        }
        for fix in &self.fixes {
            let add = match fix.base {
                Base::Code => bases.code,
                Base::Data => bases.data.wrapping_sub(DATA),
                Base::Outside(at) => bases.outside.get(crate::index(at)).copied()
                    .ok_or(ImageError::FixUnlisted { base: fix.base })?,
                Base::TlsThunk => bases.tls_thunk,
                Base::Tls(at) => bases.tls.get(crate::index(at)).copied()
                    .ok_or(ImageError::FixUnlisted { base: fix.base })?,
            };
            let bytes = if fix.data { &mut self.data } else { &mut self.area };
            let Ok(at) = usize::try_from(fix.at) else { return Err(ImageError::FixPastBytes { at: fix.at }) };
            let field = bytes.get_mut(at..).and_then(|tail| tail.get_mut(..8))
                .ok_or(ImageError::FixPastBytes { at: fix.at })?;
            let mut word = [0; 8];
            word.copy_from_slice(field);
            field.copy_from_slice(&u64::from_le_bytes(word).wrapping_add(add).to_le_bytes());
        }
        Ok(())
    }
}
