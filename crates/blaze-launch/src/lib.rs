//! blaze's launcher under the `edit` goal, step 1 (docs/plan/design/launcher.md): what
//! decides, with nothing that does.
//!
//! A program built for `edit` is not linked. A small launcher, the program's own process, maps
//! compiled functions from the store into a code area and reaches each through one *slot*, a
//! word of a table: the lazy stub (the first call asks the daemon for the function), the patch
//! point of an edit and the switch between tiers are all a store to that word. This crate is
//! the launcher's core and the wire it speaks:
//!
//! | module | what |
//! |---|---|
//! | [`area`] | the code area: appended to, an offset never handed out twice, whole freed pages given back |
//! | [`launch`] | [`Launch`]: the slot table, the bodies, an edit staged and committed all or nothing (through a gate when its binds must switch together), and the retirement of replaced bodies by per-thread epochs |
//! | [`record`] | one function's code or one static's value as the launcher takes it: position- and process-independent bytes with the places an address goes, by place |
//! | [`place`] | a record made code at an address: its pool of cells, each fixup written against what its place is in this process |
//! | [`frame`] | a placed function's unwind entry as bytes, and where its addresses are in them |
//! | [`grants`] | `BLAZE_LAUNCH_GRANTS`: the grants `blaze run` hands a hosted program's launcher, written and read in one place |
//! | [`image`] | what a launcher's first edit leaves in its memory, made once by the daemon against the addresses of no process: the bytes, the words to move, the launcher's tables |
//! | [`wire`] | the patch protocol between the launcher and the daemon: one versioned schema in deterministic CBOR, written and read without an allocator of its own |
//! | [`sink`] | the caller's buffers the core writes into ([`sink::Items`], [`sink::Bytes`]): blaze-own's `Vec` in the caller's allocator |
//!
//! [`Launch`] is one sans-IO core: a synchronous state machine that maps no memory, writes no
//! code, reads no clock and knows no instruction set. It hands back [`Write`]s, in the order
//! a driver must carry them out, and takes what threads report. The drivers (step 2: Linux
//! and macOS) do the mapping, the copying, the hashing and the stack walks. So the hard part,
//! which is the order of the stores against threads that never stop, runs in a deterministic
//! simulation (`tests/sim.rs`) whose oracle states the invariants and whose controls plant a
//! bug each.
//!
//! It is `no_std` on `core` and blaze-own: its tables are blaze-own collections in the
//! allocator its maker names ([`Launch::new`] takes any `A: Allocator`, in a program a
//! `blaze_own::Alloc<'_>` its entry hands down; D170 C1), a message is encoded into the
//! caller's buffer, every refusal is a typed enum ([`Error`], [`image::ImageError`],
//! [`frame::FrameError`], [`place::PlaceError`], [`grants::GrantsError`],
//! [`wire::WireError`]), its planted bugs come through blaze-own's seam
//! (`blaze_own::planted`, [`launch::LaunchPlant`], [`observe::ObservePlant`]; `NoPlant` where it
//! ships) and its caps are values ([`launch::Config`], which its driver chooses per program,
//! and [`image::ImageLimits`] with its `SHIPPED`; D165; the grant text's bounds in [`grants`]
//! are the format's, which host and program share, not caps). It is not on bstd (docs/plan/design/std.md) yet: bstd
//! uses syntax only blaze accepts, and while cargo with the pinned nightly builds and tests
//! blaze in the dev loop (AGENTS.md, `blaze-builds-blaze`) a crate that must be verified now
//! cannot depend on it.
//!
//! Every output buffer (a list of writes, a message's, a record's, a placed body's, an unwind
//! entry's, an image's bytes) is the caller's, through [`sink`]: blaze-own's `Vec`, and
//! `alloc`'s only while the drivers in blaze-launch-rt, blaze-cli, blaze-run, blaze-launcher
//! and blaze-ladder still pass one. Left for a port with its callers (D170's seams):
//! [`image::Image`]'s own tables are still `alloc`'s `Vec` and `String` on the global heap, as
//! the drivers in blaze-launch-rt read and fill them; [`Kept`] and [`KEPT`] stay only for them.

#![cfg_attr(not(test), no_std)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
// Not yet `blaze::std_use`: `extern crate alloc`, `Kept`/`KEPT`, `image::Image`, and the wire/
// record/frame/place tables stay on `alloc` until callers in `blaze-launch-rt` and `blaze-cli`
// port to explicit allocators.
#![forbid(unsafe_code)]

extern crate alloc;

pub mod area;
pub mod bundle_archive;
pub mod frame;
pub mod grants;
pub mod image;
pub mod launch;
pub mod observe;
pub mod place;
pub mod record;
pub mod sink;
pub mod telemetry;
pub mod wire;

#[cfg(test)]
mod tests;

use core::fmt;

pub(crate) use blaze_own::blaze_int::idx as index;

pub(crate) const fn wide(value: usize) -> u64 {
    blaze_own::blaze_int::Cast::<usize, u64>::widen(value)
}

pub use launch::{Bind, Committed, Config, Edit, Launch, LaunchPlant, Placed, Target, Write};

/// The global heap, under the name the drivers knew it by.
///
/// Deprecated (D170 C1, rule 75): in this crate only [`image::Image`]'s tables and the
/// deprecated [`image::lay`] still allocate in it. Name the allocator instead: a `blaze_own::Alloc<'_>` the program's entry hands down, passed to
/// [`Launch::new`], [`area::Area::new`], [`observe::Observe::new`], [`place::pool`] and
/// [`image::lay_in`]. Kept only for its callers in blaze-launch-rt (records.rs:32, :371;
/// run_mode.rs:1665, :1683, :1783; drive.rs:42, :245, :268, :305), until they take an allocator.
pub type Kept = alloc::alloc::Global;

/// The one [`Kept`]. Deprecated as [`Kept`] is.
pub const KEPT: Kept = alloc::alloc::Global;

/// A function's slot: its index in the table. A slot is a path and an ABI, so a function
/// whose signature changes gets another (launcher.md, section 4).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Slot(pub u32);

/// A thread of the program, by the id its driver gives it for the thread's life.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Thread(pub u64);

/// One edit's transaction, numbered by the daemon.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Txn(pub u64);

/// The tier of a body (`blaze_api::Goal`'s two levels; docs/plan/design/backend-next.md).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tier {
    /// Copy-and-patch code: what `edit` waits for.
    Zero,
    /// LLVM's, landed by promotion; taken away again when an edit changes a function it
    /// built in.
    Optimized,
}

/// A function's code identity: what its body was compiled from (`fn_info(&f).code_id`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CodeId(pub [u8; 32]);

/// Windows ARM64 single-use run entry: `v1:c:<symbol>` (C main) or
/// `v1:u:<symbol>` (unit), with 64 lowercase hexadecimal symbol digits.
pub const WINDOWS_ENTRY_VAR: &str = "BLAZE_LAUNCH_WINDOWS_ENTRY";

pub const WARM_BOOT_IMAGE_ENV: &str = "BLAZE_LAUNCH_IMAGE";
pub const WARM_BOOT_IMAGE_ENV_C: &core::ffi::CStr = {
    let name = core::ffi::CStr::from_bytes_with_nul(b"BLAZE_LAUNCH_IMAGE\0");
    assert!(name.is_ok(), "invalid launch image variable");
    match name {
        Ok(name) => name,
        // The const assertion rejects malformed literals before this arm.
        Err(_) => loop {},
    }
};
pub const WARM_BOOT_IMAGE_DIGEST_ENV: &str = "BLAZE_LAUNCH_IMAGE_DIGEST";
pub const WARM_BOOT_IMAGE_DIGEST_ENV_C: &core::ffi::CStr = {
    let name = core::ffi::CStr::from_bytes_with_nul(b"BLAZE_LAUNCH_IMAGE_DIGEST\0");
    assert!(name.is_ok(), "invalid launch image digest variable");
    match name {
        Ok(name) => name,
        // The const assertion rejects malformed literals before this arm.
        Err(_) => loop {},
    }
};
/// The maximum byte length of a BZEX01 image, embedded or on disk.
pub const MOST_BOOT_IMAGE_BYTES: usize = 512 << 20;
/// A bundled BZEX01 image enters through C `main(argc, argv)`.
pub const BUNDLE_C_MAIN_IMAGE_FLAG: u32 = 1 << 3;
/// A bundled BZEX01 image enters through bstd's hosted entry.
pub const BUNDLE_HOSTED_IMAGE_FLAG: u32 = 1 << 4;
/// A bundled BZEX01 image may omit cold function bodies.
pub const BUNDLE_HOT_IMAGE_FLAG: u32 = 1 << 5;

/// Capacity of the in-binary stub configuration slot in `blaze-launcher` (16 KiB, 4 KiB-aligned
/// so macOS Mach-O ad-hoc page re-hashing touches at most 4 code pages).
pub const STUB_SLOT_SIZE: usize = 16 * 1024;
/// Header length of the in-binary stub slot: 16-byte magic + 16-byte state tag + 4-byte LE len.
pub const STUB_SLOT_HEADER: usize = 36;
/// 16-byte magic identifying the embedded stub slot in `blaze-launcher`.
pub const STUB_SLOT_MAGIC: &[u8; 16] = b"BZSTUB_SLOT_0001";
/// 16-byte tag marking an unpatched `blaze-launcher` stub slot.
pub const STUB_SLOT_UNPATCHED: &[u8; 16] = b"UNPATCHED_CFG_01";
/// 16-byte tag marking a patched `blaze-launcher` stub slot.
pub const STUB_SLOT_PATCHED: &[u8; 16] = b"PATCHED_STUB_001";
/// Combined 32-byte initial unpatched stub slot header (`STUB_SLOT_MAGIC || STUB_SLOT_UNPATCHED`).
pub const STUB_SLOT_UNPATCHED_HEADER: [u8; 32] = {
    let mut header = [0u8; 32];
    let (magic, state) = header.split_at_mut(STUB_SLOT_MAGIC.len());
    magic.copy_from_slice(STUB_SLOT_MAGIC);
    state.copy_from_slice(STUB_SLOT_UNPATCHED);
    header
};

/// Bytes of the code area, by offset from where the driver mapped it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Range {
    pub at: u64,
    pub len: u64,
}

impl Range {
    /// Exclusive end, saturating at `u64::MAX` for an unrepresentable range.
    pub fn end(&self) -> u64 {
        self.at.saturating_add(self.len)
    }

    /// Whether a thread with `frame` is in this range. A program counter is in `[at, end)`. A
    /// return address is in `(at, end]`: it follows a call, so it is never the first byte,
    /// and it is the end itself when the call is the range's last instruction (a call that
    /// does not return), where the next range may begin.
    pub fn holds(&self, frame: Frame) -> bool {
        let Some(end) = self.at.checked_add(self.len) else { return false };
        match frame.kind {
            FrameKind::Pc => frame.at >= self.at && frame.at < end,
            FrameKind::Return => frame.at > self.at && frame.at <= end,
        }
    }
}

/// How a thread's frame names code.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FrameKind {
    /// Where the thread is running: its program counter (a thread stopped from outside, or
    /// one inside a gate).
    Pc,
    /// Where a call of the thread returns to.
    Return,
}

/// One frame of a thread's stack that lies in the code area, as an offset in it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Frame {
    pub at: u64,
    pub kind: FrameKind,
}

/// Why the core refused a call. Each names what it is about; none changes the core's state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    /// A [`Config`] the core cannot be made from.
    Config { what: &'static str, value: u64 },
    /// The code area has no room for what was asked: the program is restarted in place.
    Full { need: u64, room: u64 },
    /// More slots than the table was made for.
    Slots { asked: u32, declared: u32, most: u32 },
    /// A slot that was never declared.
    NoSlot { slot: Slot, declared: u32 },
    /// An edit with no bind.
    Empty { txn: Txn },
    /// An edit that binds one slot twice.
    Twice { txn: Txn, slot: Slot },
    /// A bind whose code has no length, or an alignment that is not a power of two.
    Code { txn: Txn, slot: Slot, what: &'static str, value: u64 },
    /// An edit staged while another is: one transaction at a time.
    Open { open: Txn, asked: Txn },
    /// A commit or an abort of a transaction that is not the staged one.
    NotStaged { asked: Txn, open: Option<Txn> },
    /// A thread the core was not told of.
    NoThread { thread: Thread },
    /// A thread the core was told of twice.
    ThreadTwice { thread: Thread },
    /// An epoch a thread cannot have loaded: past the last the core published.
    Epoch { thread: Thread, said: u64, what: &'static str, against: u64 },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Error::Config { what, value } => write!(f, "the launcher's core: {what} ({value})"),
            Error::Full { need, room } => write!(
                f,
                "the code area has {room} bytes left and {need} are needed: the program must \
                 be started again"
            ),
            Error::Slots { asked, declared, most } => write!(
                f,
                "{asked} more slots asked for with {declared} declared: the table holds {most}"
            ),
            Error::NoSlot { slot, declared } => {
                write!(f, "slot {} was not declared: the table has {declared}", slot.0)
            }
            Error::Empty { txn } => write!(f, "edit {} binds nothing", txn.0),
            Error::Twice { txn, slot } => {
                write!(f, "edit {} binds slot {} twice", txn.0, slot.0)
            }
            Error::Code { txn, slot, what, value } => {
                write!(f, "edit {}, slot {}: {what} ({value})", txn.0, slot.0)
            }
            Error::Open { open, asked } => write!(
                f,
                "edit {} was staged while edit {} is: one transaction at a time",
                asked.0, open.0
            ),
            Error::NotStaged { asked, open: Some(open) } => {
                write!(f, "edit {} is not the staged one, which is edit {}", asked.0, open.0)
            }
            Error::NotStaged { asked, open: None } => {
                write!(f, "edit {} is not staged: nothing is", asked.0)
            }
            Error::NoThread { thread } => {
                write!(f, "thread {} was never said to have begun", thread.0)
            }
            Error::ThreadTwice { thread } => {
                write!(f, "thread {} was said to have begun twice", thread.0)
            }
            Error::Epoch { thread, said, what, against } => {
                write!(f, "thread {} reported epoch {said}, which {what} ({against})", thread.0)
            }
        }
    }
}

impl core::error::Error for Error {}
