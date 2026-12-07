//! Zero-allocation `#![no_std]` diagnostic messages and typed Apple Silicon driver errors.
//!
//! Every Metal, IOSurface, ANE, and platform failure returns a rich [`SiliconError`] carrying
//! the exact `NSError::localizedDescription`, MSL compiler diagnostic, or POSIX `errno` — never
//! silently falling back to CPU execution (Rule 3).

use blaze_text::Put;
use core::fmt::{self, Write as _};
use core::ops::Deref;

/// Fixed UTF-8 byte capacity of [`ErrorMsg`].
pub const ERROR_MSG_CAP: usize = 512;

/// Fixed-capacity 512-byte stack UTF-8 buffer for `#![no_std]` zero-allocation diagnostics.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ErrorMsg {
    buf: [u8; ERROR_MSG_CAP],
    len: u16,
}

/// Alias for [`ErrorMsg`] used by FFI string-copy helpers.
pub type FixedMsg = ErrorMsg;

impl ErrorMsg {
    /// Creates an empty [`ErrorMsg`].
    #[inline]
    pub const fn new() -> Self {
        Self { buf: [0u8; ERROR_MSG_CAP], len: 0 }
    }

    /// Creates an [`ErrorMsg`] from `s`, truncating cleanly at a UTF-8 character boundary if
    /// `s.len() > ERROR_MSG_CAP`.
    pub fn from_str_trunc(s: &str) -> Self {
        let mut msg = Self::new();
        msg.push_str(s);
        msg
    }

    /// Writes a diagnostic into the inline buffer, truncating at a UTF-8 boundary.
    pub fn from_text(write: impl FnOnce(&mut Self) -> &mut Self) -> Self {
        let mut msg = Self::new();
        write(&mut msg);
        msg
    }

    /// Formats `args` into a fresh [`ErrorMsg`], truncating cleanly at [`ERROR_MSG_CAP`].
    pub fn from_fmt(args: fmt::Arguments<'_>) -> Self {
        let mut msg = Self::new();
        if msg.write_fmt(args).is_err() {
            // `ErrorMsg::write_str` is infallible; branch retained to avoid discarding `#[must_use]`.
        }
        msg
    }

    /// Appends as many complete UTF-8 characters from `s` as fit within [`ERROR_MSG_CAP`].
    pub fn push_str(&mut self, s: &str) {
        let used = usize::from(self.len);
        let avail = ERROR_MSG_CAP.saturating_sub(used);
        if avail == 0 || s.is_empty() {
            return;
        }
        let copy_len = if s.len() <= avail {
            s.len()
        } else {
            let mut end = avail;
            while end > 0 && !s.is_char_boundary(end) {
                end -= 1;
            }
            end
        };
        if copy_len > 0 {
            self.buf[used..used + copy_len].copy_from_slice(&s.as_bytes()[..copy_len]);
            self.len = (used + copy_len) as u16;
        }
    }

    /// Appends UTF-8 or lossy ASCII bytes from raw byte slice `bytes` (e.g. C error strings).
    pub fn push_bytes_lossy(&mut self, bytes: &[u8]) {
        if let Ok(s) = core::str::from_utf8(bytes) {
            self.push_str(s);
            return;
        }
        for &b in bytes {
            let used = usize::from(self.len);
            if used >= ERROR_MSG_CAP {
                break;
            }
            let ch = if b.is_ascii() { b } else { b'?' };
            self.buf[used] = ch;
            self.len = (used + 1) as u16;
        }
    }

    #[inline]
    fn push_ascii_byte(&mut self, b: u8) {
        let used = usize::from(self.len);
        if let Some(slot) = self.buf.get_mut(used) {
            *slot = if b.is_ascii() { b } else { b'?' };
            self.len = self.len.saturating_add(1);
        }
    }

    /// Appends decimal digits of `n` without touching `core::fmt`.
    pub fn push_u64(&mut self, mut n: u64) {
        if n == 0 {
            self.push_ascii_byte(b'0');
            return;
        }
        let mut tmp = [b'0'; 20];
        let mut len = 0usize;
        while n > 0 {
            let d = match n % 10 {
                0 => b'0',
                1 => b'1',
                2 => b'2',
                3 => b'3',
                4 => b'4',
                5 => b'5',
                6 => b'6',
                7 => b'7',
                8 => b'8',
                _ => b'9',
            };
            if let Some(slot) = tmp.get_mut(len) {
                *slot = d;
                len += 1;
            }
            n /= 10;
        }
        while len > 0 {
            len -= 1;
            if let Some(&b) = tmp.get(len) {
                self.push_ascii_byte(b);
            }
        }
    }

    /// Appends decimal digits of `n` without touching `core::fmt`.
    pub fn push_usize(&mut self, mut n: usize) {
        if n == 0 {
            self.push_ascii_byte(b'0');
            return;
        }
        let mut tmp = [b'0'; 20];
        let mut len = 0usize;
        while n > 0 {
            let d = match n % 10 {
                0 => b'0',
                1 => b'1',
                2 => b'2',
                3 => b'3',
                4 => b'4',
                5 => b'5',
                6 => b'6',
                7 => b'7',
                8 => b'8',
                _ => b'9',
            };
            if let Some(slot) = tmp.get_mut(len) {
                *slot = d;
                len += 1;
            }
            n /= 10;
        }
        while len > 0 {
            len -= 1;
            if let Some(&b) = tmp.get(len) {
                self.push_ascii_byte(b);
            }
        }
    }

    /// Appends `0x` followed by 16 lowercase hexadecimal digits of `n` without touching `core::fmt`.
    pub fn push_hex_u64(&mut self, n: u64) {
        self.push_ascii_byte(b'0');
        self.push_ascii_byte(b'x');
        let mut shift = 60u32;
        loop {
            let d = match (n >> shift) & 0xF {
                0 => b'0',
                1 => b'1',
                2 => b'2',
                3 => b'3',
                4 => b'4',
                5 => b'5',
                6 => b'6',
                7 => b'7',
                8 => b'8',
                9 => b'9',
                10 => b'a',
                11 => b'b',
                12 => b'c',
                13 => b'd',
                14 => b'e',
                _ => b'f',
            };
            self.push_ascii_byte(d);
            if shift == 0 {
                break;
            }
            shift -= 4;
        }
    }

    /// Resets the message to empty.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Returns the stored UTF-8 string slice.
    #[inline]
    pub fn as_str(&self) -> &str {
        let len = usize::from(self.len).min(ERROR_MSG_CAP);
        core::str::from_utf8(&self.buf[..len]).unwrap_or("")
    }

    /// Returns the byte length of the stored message.
    #[inline]
    pub fn len(&self) -> usize {
        usize::from(self.len)
    }

    /// Returns `true` if no bytes are stored.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl Default for ErrorMsg {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for ErrorMsg {
    type Target = str;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_str()
    }
}

impl AsRef<str> for ErrorMsg {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl Put for ErrorMsg {
    fn put_str(&mut self, text: &str) {
        self.push_str(text);
    }
}

impl fmt::Write for ErrorMsg {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
        Ok(())
    }
}

impl fmt::Display for ErrorMsg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Typed failure returned by every Apple Silicon live driver operation.
///
/// All variants carry an inline [`ErrorMsg`] so failures are `#![no_std]`, zero-allocation,
/// and never trigger silent CPU fallbacks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SiliconError {
    /// Host OS is not macOS; Metal and Apple Neural Engine are unavailable.
    UnsupportedPlatform(ErrorMsg),
    /// No Metal GPU device or command queue could be obtained.
    MetalUnavailable(ErrorMsg),
    /// Metal buffer allocation, alignment, or size check failed.
    MetalBufferFailed(ErrorMsg),
    /// Metal Shading Language (MSL) compilation or compute pipeline creation failed.
    MetalCompileFailed(ErrorMsg),
    /// Metal command buffer encoding or GPU execution failed.
    MetalExecutionFailed(ErrorMsg),
    /// `AppleNeuralEngine.framework` could not be opened or no ANE hardware is present.
    AneUnavailable(ErrorMsg),
    /// `IOSurface` allocation, lock/unlock, or capacity validation failed.
    IoSurfaceFailed(ErrorMsg),
    /// Staging temporary MIL artifacts on disk for ANE compilation failed.
    AneIoFailed(ErrorMsg),
    /// `_ANEInMemoryModel` compilation failed.
    AneCompileFailed(ErrorMsg),
    /// `_ANEInMemoryModel` load failed.
    AneLoadFailed(ErrorMsg),
    /// `_ANEInMemoryModel` evaluation failed.
    AneEvalFailed(ErrorMsg),
    /// Live hardware microbenchmark calibration via `blaze-hw-probe` failed.
    ProbeCalibrationFailed(ErrorMsg),
    /// Caller supplied an invalid argument (e.g. zero buffer size or zero dispatch dimension).
    InvalidArgument(ErrorMsg),
}

impl SiliconError {
    /// Returns the diagnostic message carried by this error.
    pub fn message(&self) -> &str {
        match self {
            Self::UnsupportedPlatform(m)
            | Self::MetalUnavailable(m)
            | Self::MetalBufferFailed(m)
            | Self::MetalCompileFailed(m)
            | Self::MetalExecutionFailed(m)
            | Self::AneUnavailable(m)
            | Self::IoSurfaceFailed(m)
            | Self::AneIoFailed(m)
            | Self::AneCompileFailed(m)
            | Self::AneLoadFailed(m)
            | Self::AneEvalFailed(m)
            | Self::ProbeCalibrationFailed(m)
            | Self::InvalidArgument(m) => m.as_str(),
        }
    }
}

impl fmt::Display for SiliconError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedPlatform(m) => write!(f, "unsupported platform: {m}"),
            Self::MetalUnavailable(m) => write!(f, "Metal unavailable: {m}"),
            Self::MetalBufferFailed(m) => write!(f, "Metal buffer error: {m}"),
            Self::MetalCompileFailed(m) => write!(f, "Metal compile error: {m}"),
            Self::MetalExecutionFailed(m) => write!(f, "Metal execution failed: {m}"),
            Self::AneUnavailable(m) => write!(f, "ANE unavailable: {m}"),
            Self::IoSurfaceFailed(m) => write!(f, "IOSurface error: {m}"),
            Self::AneIoFailed(m) => write!(f, "ANE staging I/O failed: {m}"),
            Self::AneCompileFailed(m) => write!(f, "ANE compile failed: {m}"),
            Self::AneLoadFailed(m) => write!(f, "ANE load failed: {m}"),
            Self::AneEvalFailed(m) => write!(f, "ANE eval failed: {m}"),
            Self::ProbeCalibrationFailed(m) => write!(f, "hardware probe calibration failed: {m}"),
            Self::InvalidArgument(m) => write!(f, "invalid argument: {m}"),
        }
    }
}

impl fmt::Debug for SiliconError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for SiliconError {}

impl From<blaze_hw_probe::ProbeError> for SiliconError {
    fn from(err: blaze_hw_probe::ProbeError) -> Self {
        Self::ProbeCalibrationFailed(ErrorMsg::from_fmt(format_args!("{err}")))
    }
}
