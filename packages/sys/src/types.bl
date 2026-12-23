//! The types every target's layer shares: a descriptor, a path view and a time.

use core::{ffi::CStr, time::Duration};

use crate::Errno;

// TryFromIntError has a single value, with no additional cause or payload.
#[cfg(unix)]
#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn overflow(_: core::num::TryFromIntError) -> Errno {
    Errno::Overflow
}

// From is not const. Use zero extension in const OS record decoders.
#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) const fn u32_to_u64(v: u32) -> u64 {
    let [a, b, c, d] = v.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
}

#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) const fn u128_from_u64(v: u64) -> u128 {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = v.to_le_bytes();
    u128::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7, 0, 0, 0, 0, 0, 0, 0, 0])
}

#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) const fn u32_to_usize(v: u32) -> usize {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    #[cfg(target_pointer_width = "64")]
    {
        usize::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
    }
    #[cfg(target_pointer_width = "32")]
    {
        usize::from_le_bytes([b0, b1, b2, b3])
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) const fn usize_to_u64(v: usize) -> u64 {
    #[cfg(target_pointer_width = "64")]
    {
        u64::from_le_bytes(v.to_le_bytes())
    }
    #[cfg(target_pointer_width = "32")]
    {
        u32_to_u64(u32::from_le_bytes(v.to_le_bytes()))
    }
}

/// A descriptor's number, borrowed: it closes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Fd(i32);

impl Fd {
    /// Standard error: the one descriptor the panic handler writes to (sys.md, "Runtime").
    pub const STDERR: Fd = Fd(2);

    /// The descriptor numbered `raw`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn new(raw: i32) -> Fd {
        Fd(raw)
    }

    /// Its number.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn raw(self) -> i32 {
        self.0
    }
}

/// A terminal's size in cells, as `ioctl(TIOCGWINSZ)` reads it (`struct winsize`'s first two
/// fields; its pixel sizes are not kept).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WindowSize {
    pub cols: u16,
    pub rows: u16,
}

/// `struct winsize` (sys/ttycom.h on macOS, asm-generic/termios.h on Linux): the same four
/// `unsigned short`s on both.
#[repr(C)]
#[derive(Default)]
#[cfg_attr(not(unix), expect(dead_code, reason = "a terminal's size is read on Unix only"))]
pub(crate) struct Winsize {
    pub(crate) rows: u16,
    pub(crate) cols: u16,
    pub(crate) x_pixels: u16,
    pub(crate) y_pixels: u16,
}

/// A path as the kernel takes it: bytes ending in a NUL, lent. Never allocated here; a caller
/// with bytes and no NUL makes one in a buffer of its own ([`Path::in_buffer`]).
///
/// Held as the bytes with their NUL, not as a `&CStr`: `CStr`'s own accessors go through
/// unchecked slicing whose precondition check is an abort path, which a `#[blaze::nopanic]`
/// function cannot call. The invariant: the last byte is the only NUL.
#[derive(Clone, Copy)]
pub struct Path<'a>(&'a [u8]);

impl<'a> Path<'a> {
    /// The empty path: with `AT_EMPTY_PATH`, the descriptor itself.
    pub const EMPTY: Path<'static> = Path(b"\0");

    /// `path`, as it is.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn new(path: &'a CStr) -> Path<'a> {
        // Not `CStr::to_bytes_with_nul`: it asserts its length unchecked, whose precondition
        // check is an abort path no nopanic function may reach. A `CStr` is its bytes with
        // their NUL (core's `#[repr(transparent)]` over `[c_char]`, which blaze's pinned core
        // has), so a cast of the pointer keeps the length and calls nothing.
        let raw: *const CStr = path;
        // SAFETY: `CStr` is `repr(transparent)` over `[c_char]`, and `c_char` is a byte: the
        // cast names the same bytes, as long, for as long as `path` is lent.
        // Pointer cast::<T>() requires a sized target and cannot carry slice metadata.
        let bytes: &'a [u8] = unsafe { &*(raw as *const [u8]) };
        let [.., 0] = bytes else {
            // Never: a `CStr` always ends in its NUL. The empty path keeps the invariant.
            return Path::EMPTY;
        };
        Path(bytes)
    }

    /// `bytes` as a [`Path`] when non-empty, ending in a single NUL with no interior NULs.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn from_bytes_with_nul(bytes: &'a [u8]) -> Option<Path<'a>> {
        let [body @ .., 0] = bytes else {
            return None;
        };
        let mut rest = body;
        while let [byte, tail @ ..] = rest {
            if *byte == 0 {
                return None;
            }
            rest = tail;
        }
        Some(Path(bytes))
    }

    /// `bytes` and a NUL written into `buffer`: [`Errno::NameTooLong`] where they do not fit,
    /// [`Errno::Inval`] where `bytes` holds a NUL.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn in_buffer(bytes: &[u8], buffer: &'a mut [u8]) -> Result<Path<'a>, Errno> {
        let Some(room) = buffer.get_mut(..bytes.len().saturating_add(1)) else {
            return Err(Errno::NameTooLong);
        };
        let Some((end, name)) = room.split_last_mut() else {
            return Err(Errno::NameTooLong);
        };
        // By index with `get`: a slice's iterator and `copy_from_slice` both have a check
        // that aborts, which no nopanic function may reach. `name` is as long as `bytes`.
        let mut at = 0usize;
        while let (Some(&byte), Some(to)) = (bytes.get(at), name.get_mut(at)) {
            if byte == 0 {
                return Err(Errno::Inval);
            }
            *to = byte;
            // Below `bytes.len()`, so it cannot wrap; the wrapping form has no overflow check.
            at = at.wrapping_add(1);
        }
        *end = 0;
        Ok(Path(room))
    }

    /// The bytes, without the NUL.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn bytes(self) -> &'a [u8] {
        match self.0 {
            [name @ .., _nul] => name,
            // Never built (the invariant); it has no bytes either way.
            [] => self.0,
        }
    }

    /// The pointer the kernel reads to the NUL.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(crate) const fn as_ptr(self) -> *const u8 {
        self.0.as_ptr()
    }
}

impl core::fmt::Debug for Path<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Path(\"{}\")", self.bytes().escape_ascii())
    }
}

/// `struct __kernel_timespec`: seconds and nanoseconds, 64 bits each on every target blaze
/// runs on. A time on some clock, or a length of time; the call says which.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(C)]
pub struct Timespec {
    /// Whole seconds.
    pub sec: i64,
    /// Nanoseconds, below one second.
    pub nsec: i64,
}

impl Timespec {
    /// Zero.
    pub const ZERO: Timespec = Timespec { sec: 0, nsec: 0 };

    /// `time` as a timespec; its seconds stop at `i64::MAX` (292 billion years).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn from_duration(time: Duration) -> Timespec {
        let secs = time.as_secs();
        let sec = if secs > u64::from_ne_bytes(i64::MAX.to_ne_bytes()) { i64::MAX } else { i64::from_ne_bytes(secs.to_ne_bytes()) };
        Timespec { sec, nsec: i64::from_ne_bytes(u32_to_u64(time.subsec_nanos()).to_ne_bytes()) }
    }

    /// The timespec as a duration; `None` for a negative one or nanoseconds out of range.
    #[blaze::noalloc]
    #[blaze::nopanic(trusted = "Duration::new panics only when nanos of 1_000_000_000 or more carry the seconds past u64::MAX; nsec is refused above before it is called")]
    pub const fn to_duration(self) -> Option<Duration> {
        if self.sec < 0 || self.nsec < 0 || self.nsec >= 1_000_000_000 {
            return None;
        }
        let [a, b, c, d, ..] = self.nsec.to_le_bytes();
        Some(Duration::new(u64::from_ne_bytes(self.sec.to_ne_bytes()), u32::from_le_bytes([a, b, c, d])))
    }
}
