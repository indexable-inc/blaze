//! Windows console handles, ANSI virtual terminal processing, and window dimensions:
//! `Win32::System::Console`, declared from the Win32 API reference (`consoleapi.h`,
//! `consoleapi2.h`, `processenv.h`, `wincontypes.h`).

use core::mem::{align_of, size_of};

use super::foundation::{ERROR_INVALID_FUNCTION, ERROR_INVALID_HANDLE};
use super::{Bool, Handle, WinError};

/// `STD_HANDLE` (processenv.h): standard stream selector for `GetStdHandle`.
///
/// replaces windows_sys::Win32::System::Console::STD_HANDLE
pub type STD_HANDLE = u32;
/// `CONSOLE_MODE` (consoleapi.h): console input/output mode flags.
///
/// replaces windows_sys::Win32::System::Console::CONSOLE_MODE
pub type CONSOLE_MODE = u32;

/// `STD_INPUT_HANDLE` (`(DWORD)-10`).
/// replaces windows_sys::Win32::System::Console::STD_INPUT_HANDLE
pub const STD_INPUT_HANDLE: STD_HANDLE = u32::from_ne_bytes((-10i32).to_ne_bytes());
/// `STD_OUTPUT_HANDLE` (`(DWORD)-11`).
/// replaces windows_sys::Win32::System::Console::STD_OUTPUT_HANDLE
pub const STD_OUTPUT_HANDLE: STD_HANDLE = u32::from_ne_bytes((-11i32).to_ne_bytes());
/// `STD_ERROR_HANDLE` (`(DWORD)-12`).
/// replaces windows_sys::Win32::System::Console::STD_ERROR_HANDLE
pub const STD_ERROR_HANDLE: STD_HANDLE = u32::from_ne_bytes((-12i32).to_ne_bytes());

/// `ENABLE_PROCESSED_OUTPUT` (`0x0001`).
/// replaces windows_sys::Win32::System::Console::ENABLE_PROCESSED_OUTPUT
pub const ENABLE_PROCESSED_OUTPUT: CONSOLE_MODE = 0x0001u32;
/// `ENABLE_VIRTUAL_TERMINAL_PROCESSING` (`0x0004`): parse ANSI / VT100 SGR & cursor sequences.
/// replaces windows_sys::Win32::System::Console::ENABLE_VIRTUAL_TERMINAL_PROCESSING
pub const ENABLE_VIRTUAL_TERMINAL_PROCESSING: CONSOLE_MODE = 0x0004u32;

/// `COORD` (wincontypes.h): a character cell coordinate.
/// replaces windows_sys::Win32::System::Console::COORD
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct COORD {
    pub X: i16,
    pub Y: i16,
}

/// `SMALL_RECT` (wincontypes.h): inclusive rectangle in character cells.
/// replaces windows_sys::Win32::System::Console::SMALL_RECT
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct SMALL_RECT {
    pub Left: i16,
    pub Top: i16,
    pub Right: i16,
    pub Bottom: i16,
}

/// `CONSOLE_SCREEN_BUFFER_INFO` (consoleapi2.h): screen buffer and visible window geometry.
/// replaces windows_sys::Win32::System::Console::CONSOLE_SCREEN_BUFFER_INFO
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct CONSOLE_SCREEN_BUFFER_INFO {
    pub dwSize: COORD,
    pub dwCursorPosition: COORD,
    pub wAttributes: u16,
    pub srWindow: SMALL_RECT,
    pub dwMaximumWindowSize: COORD,
}

const _: () = {
    assert!(size_of::<COORD>() == 4 && align_of::<COORD>() == 2);
    assert!(size_of::<SMALL_RECT>() == 8 && align_of::<SMALL_RECT>() == 2);
    assert!(size_of::<CONSOLE_SCREEN_BUFFER_INFO>() == 22 && align_of::<CONSOLE_SCREEN_BUFFER_INFO>() == 2);
    assert!(core::mem::offset_of!(CONSOLE_SCREEN_BUFFER_INFO, dwSize) == 0);
    assert!(core::mem::offset_of!(CONSOLE_SCREEN_BUFFER_INFO, dwCursorPosition) == 4);
    assert!(core::mem::offset_of!(CONSOLE_SCREEN_BUFFER_INFO, wAttributes) == 8);
    assert!(core::mem::offset_of!(CONSOLE_SCREEN_BUFFER_INFO, srWindow) == 10);
    assert!(core::mem::offset_of!(CONSOLE_SCREEN_BUFFER_INFO, dwMaximumWindowSize) == 18);
};

// SAFETY: these WINAPI declarations use pointer-sized HANDLE, 32-bit DWORD
// and BOOL, and the console structure layout checked above.
#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    /// `GetStdHandle` (processenv.h): [`Handle::INVALID`] on error, [`Handle::NULL`] when the
    /// process has no standard handle attached.
    /// replaces windows_sys::Win32::System::Console::GetStdHandle
    pub fn GetStdHandle(nstdhandle: STD_HANDLE) -> Handle;

    /// `GetConsoleMode` (consoleapi.h).
    /// replaces windows_sys::Win32::System::Console::GetConsoleMode
    pub fn GetConsoleMode(hconsolehandle: Handle, lpmode: *mut CONSOLE_MODE) -> Bool;

    /// `SetConsoleMode` (consoleapi.h).
    /// replaces windows_sys::Win32::System::Console::SetConsoleMode
    pub fn SetConsoleMode(hconsolehandle: Handle, dwmode: CONSOLE_MODE) -> Bool;

    /// `GetConsoleScreenBufferInfo` (consoleapi2.h).
    /// replaces windows_sys::Win32::System::Console::GetConsoleScreenBufferInfo
    pub fn GetConsoleScreenBufferInfo(
        hconsoleoutput: Handle,
        lpconsolescreenbufferinfo: *mut CONSOLE_SCREEN_BUFFER_INFO,
    ) -> Bool;
}

// ---- Typed wrappers --------------------------------------------------------------------------

/// Which standard stream handle to query.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StdStream {
    Input,
    Output,
    Error,
}

impl StdStream {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn id(self) -> STD_HANDLE {
        match self {
            StdStream::Input => STD_INPUT_HANDLE,
            StdStream::Output => STD_OUTPUT_HANDLE,
            StdStream::Error => STD_ERROR_HANDLE,
        }
    }
}

/// Returns the borrowed standard handle for `stream`, or `Ok(None)` when detached.
/// The process can replace it and Windows validates it only on use. Do not close it.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn std_handle(stream: StdStream) -> Result<Option<Handle>, WinError> {
    // SAFETY: `GetStdHandle` takes a constant selector and reads no caller memory.
    let handle = unsafe { GetStdHandle(stream.id()) };
    if handle.is_invalid() {
        Err(WinError::last())
    } else if handle.is_null() {
        Ok(None)
    } else {
        Ok(Some(handle))
    }
}

/// Enables ANSI / VT100 escape processing (`ENABLE_VIRTUAL_TERMINAL_PROCESSING`) on `stream`
/// when it is attached to a Windows console.
///
/// Returns `Ok(true)` if VT processing is now active on a real console, `Ok(false)` if the
/// handle is detached or is not a console screen buffer, and `Err(WinError)` for unexpected errors.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn enable_virtual_terminal(stream: StdStream) -> Result<bool, WinError> {
    let Some(handle) = std_handle(stream)? else {
        return Ok(false);
    };
    // GetConsoleMode accepts input handles too, where bit 0x4 enables echo.
    // Check the actual handle since any standard stream can be redirected.
    if screen_buffer_info(handle)?.is_none() {
        return Ok(false);
    }
    let mut mode: CONSOLE_MODE = 0;
    // SAFETY: `mode` is a live `u32` written by `GetConsoleMode`; a non-console handle returns
    // `FALSE` with `ERROR_INVALID_HANDLE` or `ERROR_INVALID_FUNCTION`.
    if !unsafe { GetConsoleMode(handle, core::ptr::addr_of_mut!(mode)) }.is_true() {
        let err = WinError::last();
        if err.code() == ERROR_INVALID_HANDLE || err.code() == ERROR_INVALID_FUNCTION {
            return Ok(false);
        }
        return Err(err);
    }
    let desired = mode | ENABLE_PROCESSED_OUTPUT | ENABLE_VIRTUAL_TERMINAL_PROCESSING;
    if desired != mode {
        // SAFETY: Windows validates the borrowed handle and takes mode bits by value.
        unsafe { SetConsoleMode(handle, desired) }.ok()?;
    }
    Ok(true)
}

/// Queries the visible console dimensions (`cols x rows`) for `stream`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn window_size(stream: StdStream) -> Result<Option<crate::WindowSize>, WinError> {
    let Some(handle) = std_handle(stream)? else {
        return Ok(None);
    };
    let Some(info) = screen_buffer_info(handle)? else {
        return Ok(None);
    };
    let cols = i32::from(info.srWindow.Right)
        .saturating_sub(i32::from(info.srWindow.Left))
        .saturating_add(1);
    let rows = i32::from(info.srWindow.Bottom)
        .saturating_sub(i32::from(info.srWindow.Top))
        .saturating_add(1);
    if cols <= 0 || rows <= 0 {
        return Ok(None);
    }
    Ok(Some(crate::WindowSize {
        cols: u16::try_from(cols).unwrap_or(u16::MAX),
        rows: u16::try_from(rows).unwrap_or(u16::MAX),
    }))
}

#[blaze::noalloc]
#[blaze::nopanic]
fn screen_buffer_info(handle: Handle) -> Result<Option<CONSOLE_SCREEN_BUFFER_INFO>, WinError> {
    let mut info = CONSOLE_SCREEN_BUFFER_INFO::default();
    // SAFETY: Windows checks the borrowed handle and synchronously writes to
    // exclusive, aligned storage of the checked console buffer layout.
    if !unsafe { GetConsoleScreenBufferInfo(handle, core::ptr::addr_of_mut!(info)) }.is_true() {
        let err = WinError::last();
        if err.code() == ERROR_INVALID_HANDLE || err.code() == ERROR_INVALID_FUNCTION {
            return Ok(None);
        }
        return Err(err);
    }
    Ok(Some(info))
}
