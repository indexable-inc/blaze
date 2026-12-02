//! Windows console handles, ANSI virtual terminal processing, and window dimensions:
//! `Win32::System::Console`, declared from the Win32 API reference (`consoleapi.h`,
//! `consoleapi2.h`, `processenv.h`, `wincontypes.h`).

use core::mem::MaybeUninit;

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
pub const STD_INPUT_HANDLE: STD_HANDLE = (-10i32) as u32;
/// `STD_OUTPUT_HANDLE` (`(DWORD)-11`).
/// replaces windows_sys::Win32::System::Console::STD_OUTPUT_HANDLE
pub const STD_OUTPUT_HANDLE: STD_HANDLE = (-11i32) as u32;
/// `STD_ERROR_HANDLE` (`(DWORD)-12`).
/// replaces windows_sys::Win32::System::Console::STD_ERROR_HANDLE
pub const STD_ERROR_HANDLE: STD_HANDLE = (-12i32) as u32;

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
    use core::mem::offset_of;
    assert!(size_of::<COORD>() == 4 && align_of::<COORD>() == 2);
    assert!(size_of::<SMALL_RECT>() == 8 && align_of::<SMALL_RECT>() == 2);
    assert!(size_of::<CONSOLE_SCREEN_BUFFER_INFO>() == 22 && align_of::<CONSOLE_SCREEN_BUFFER_INFO>() == 2);
    assert!(offset_of!(CONSOLE_SCREEN_BUFFER_INFO, dwSize) == 0);
    assert!(offset_of!(CONSOLE_SCREEN_BUFFER_INFO, dwCursorPosition) == 4);
    assert!(offset_of!(CONSOLE_SCREEN_BUFFER_INFO, wAttributes) == 8);
    assert!(offset_of!(CONSOLE_SCREEN_BUFFER_INFO, srWindow) == 10);
    assert!(offset_of!(CONSOLE_SCREEN_BUFFER_INFO, dwMaximumWindowSize) == 18);
};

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

/// Returns the non-null, valid standard handle for `stream`, or `Ok(None)` when the process has
/// no handle attached to that stream (e.g. a detached GUI process).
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
/// stream is redirected (pipe/file) or detached, and `Err(WinError)` for any unexpected OS error.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn enable_virtual_terminal(stream: StdStream) -> Result<bool, WinError> {
    let Some(handle) = std_handle(stream)? else {
        return Ok(false);
    };
    let mut mode: CONSOLE_MODE = 0;
    // SAFETY: `mode` is a live `u32` written by `GetConsoleMode`; a non-console handle returns
    // `FALSE` with `ERROR_INVALID_HANDLE` or `ERROR_INVALID_FUNCTION`.
    if !unsafe { GetConsoleMode(handle, &raw mut mode) }.is_true() {
        let err = WinError::last();
        if err.code() == ERROR_INVALID_HANDLE || err.code() == ERROR_INVALID_FUNCTION {
            return Ok(false);
        }
        return Err(err);
    }
    let desired = mode | ENABLE_PROCESSED_OUTPUT | ENABLE_VIRTUAL_TERMINAL_PROCESSING;
    if desired != mode {
        // SAFETY: `handle` is a valid console output handle verified by `GetConsoleMode` above.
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
    let mut info = MaybeUninit::<CONSOLE_SCREEN_BUFFER_INFO>::uninit();
    // SAFETY: `info` has the exact documented `CONSOLE_SCREEN_BUFFER_INFO` layout.
    if !unsafe { GetConsoleScreenBufferInfo(handle, info.as_mut_ptr()) }.is_true() {
        let err = WinError::last();
        if err.code() == ERROR_INVALID_HANDLE || err.code() == ERROR_INVALID_FUNCTION {
            return Ok(None);
        }
        return Err(err);
    }
    // SAFETY: `GetConsoleScreenBufferInfo` succeeded and initialized all fields.
    let info = unsafe { info.assume_init() };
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
        cols: cols.min(i32::from(u16::MAX)) as u16,
        rows: rows.min(i32::from(u16::MAX)) as u16,
    }))
}
