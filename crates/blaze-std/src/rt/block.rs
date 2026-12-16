//! The process's start block: the command line and environment where the kernel left them
//! (docs/plan/design/std.md, "What a program pays for at start"). On Unix the
//! arguments are checked to be UTF-8 and kept as `&'static str`s over the kernel's bytes, and the
//! environment's pointer array is taken as `&'static CStr`s; a variable is found by a scan when
//! asked ([`crate::env::Env`]).
//!
//! Where each comes from:
//! - macOS: a C entry supplies its own arguments, which can differ from the host's in a JIT.
//!   A Rust entry uses libSystem's `_NSGetArgc` and `_NSGetArgv`. Both use `_NSGetEnviron`
//!   (Darwin's `crt_externs.h`).
//! - Linux (glibc): glibc calls each `.init_array` function with `(argc, argv, envp)`, as it
//!   calls `main`; [`capture`] keeps them (Rust std does the same for its own `args`). Another
//!   C library is refused by name at start: no other source is guessed at.
//! - Windows: decode both UTF-16 blocks into one process-lifetime UTF-8 allocation.
//!   Reject an unreadable environment rather than silently losing inherited restrictions.
//!
//! Why `'static` is sound on Unix: the argument and environment strings the kernel placed at exec live
//! on the initial stack's top, above every frame, until the process exits; nothing frees them.
//! The environment's pointer array is copied here (pointers only), so a later change of the
//! array is not seen. The one assumption: no code in the process replaced a variable before this
//! snapshot with a string it later frees (`setenv`/`putenv` from a library's constructor, or
//! Rust's `set_var`, which is `unsafe` for this reason and which bstd never calls).

use alloc::{boxed::Box, format, string::String, vec::Vec};
use core::ffi::CStr;
#[cfg(not(windows))]
use core::ffi::{c_char, c_int};

/// The command line and environment the process was started with, for its whole life.
pub(crate) struct Block {
    pub(crate) args: Box<[&'static str]>,
    pub(crate) env: Box<[&'static CStr]>,
}

#[cfg(target_os = "macos")]
mod darwin {
    use core::ffi::{c_char, c_int};

    // libSystem's crt_externs.h (rule 45: Darwin-only, tested to exist below).
    unsafe extern "C" {
        pub(super) fn _NSGetArgc() -> *mut c_int;
        pub(super) fn _NSGetArgv() -> *mut *mut *mut c_char;
        pub(super) fn _NSGetEnviron() -> *mut *mut *mut c_char;
    }
}

/// `(argc, argv, envp)` as glibc handed them to [`capture`], before `main`.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
mod glibc {
    use core::ffi::{c_char, c_int};
    use core::sync::atomic::{AtomicI32, AtomicPtr, Ordering};

    static ARGC: AtomicI32 = AtomicI32::new(-1);
    static ARGV: AtomicPtr<*const c_char> = AtomicPtr::new(core::ptr::null_mut());
    static ENVP: AtomicPtr<*const c_char> = AtomicPtr::new(core::ptr::null_mut());

    /// What glibc calls each `.init_array` entry with (its `_dl_init` and `__libc_csu_init`
    /// pass `main`'s three arguments); the number orders it among Rust std's own (`.00099`).
    #[used]
    #[unsafe(link_section = ".init_array.00098")]
    static CAPTURE: extern "C" fn(c_int, *const *const c_char, *const *const c_char) = capture;

    extern "C" fn capture(argc: c_int, argv: *const *const c_char, envp: *const *const c_char) {
        ARGV.store(argv.cast_mut(), Ordering::Relaxed);
        ENVP.store(envp.cast_mut(), Ordering::Relaxed);
        ARGC.store(argc, Ordering::Release);
    }

    /// `None` when glibc never called [`capture`].
    pub(super) fn get() -> Option<(c_int, *const *const c_char, *const *const c_char)> {
        let argc = ARGC.load(Ordering::Acquire);
        (argc >= 0).then(|| {
            (argc, ARGV.load(Ordering::Relaxed).cast_const(), ENVP.load(Ordering::Relaxed).cast_const())
        })
    }
}

/// `argc`, `argv` and `envp` as the platform keeps them.
#[cfg(target_os = "macos")]
fn raw() -> Result<(c_int, *const *const c_char, *const *const c_char), String> {
    // SAFETY: the three calls take nothing and return pointers to libSystem's own variables,
    // set by `start` before any initialiser ran; each is valid for the process's life.
    unsafe {
        Ok((
            *darwin::_NSGetArgc(),
            (*darwin::_NSGetArgv()).cast_const().cast(),
            (*darwin::_NSGetEnviron()).cast_const().cast(),
        ))
    }
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn raw() -> Result<(c_int, *const *const c_char, *const *const c_char), String> {
    glibc::get().ok_or_else(|| {
        // alloc: an error's message.
        String::from("bstd::rt: glibc never called the start block's `.init_array` entry, so the command line is not known")
    })
}

#[cfg(not(any(target_os = "macos", windows, all(target_os = "linux", target_env = "gnu"))))]
fn raw() -> Result<(c_int, *const *const c_char, *const *const c_char), String> {
    // alloc: an error's message.
    Err(String::from("bstd::rt: this target's start block is not read yet (macOS and Linux with glibc are)"))
}

/// Parses a Windows UTF-16 command line (`GetCommandLineW`) using Win32 `CommandLineToArgvW`
/// rules, calling `on_event(Some(unit), idx)` for each unescaped UTF-16 code unit and
/// `on_event(None, idx)` at each argument boundary.
#[cfg(any(windows, test))]
fn parse_windows_cmd_line(
    mut rest: &[u16],
    mut on_event: impl FnMut(Option<u16>, usize) -> Result<(), usize>,
) -> Result<(), usize> {
    const SPACE: u16 = 0x20;
    const TAB: u16 = 0x09;
    const QUOTE: u16 = 0x22;
    const BACKSLASH: u16 = 0x5c;

    while let Some((&ch, tail)) = rest.split_first() {
        if ch == SPACE || ch == TAB {
            rest = tail;
        } else {
            break;
        }
    }
    if rest.is_empty() {
        return Ok(());
    }

    // Argument 0 (program name): quotes group spaces, backslashes are literal (never escape).
    let mut in_quotes = false;
    while let Some((&ch, tail)) = rest.split_first() {
        if !in_quotes && (ch == SPACE || ch == TAB) {
            break;
        }
        rest = tail;
        if ch == QUOTE {
            in_quotes = !in_quotes;
        } else {
            on_event(Some(ch), 0)?;
        }
    }
    on_event(None, 0)?;

    let mut arg_idx = 1usize;
    loop {
        while let Some((&ch, tail)) = rest.split_first() {
            if ch == SPACE || ch == TAB {
                rest = tail;
            } else {
                break;
            }
        }
        if rest.is_empty() {
            break;
        }
        let mut quoted = false;
        while let Some((&ch, tail)) = rest.split_first() {
            if !quoted && (ch == SPACE || ch == TAB) {
                break;
            }
            if ch == BACKSLASH {
                let mut slashes = 1usize;
                let mut scan = tail;
                while let Some((&next, next_tail)) = scan.split_first() {
                    if next == BACKSLASH {
                        slashes += 1;
                        scan = next_tail;
                    } else {
                        break;
                    }
                }
                if let Some((&QUOTE, after_quote)) = scan.split_first() {
                    for _ in 0..(slashes / 2) {
                        on_event(Some(BACKSLASH), arg_idx)?;
                    }
                    if slashes % 2 == 1 {
                        on_event(Some(QUOTE), arg_idx)?;
                        rest = after_quote;
                    } else if quoted && after_quote.first().copied() == Some(QUOTE) {
                        on_event(Some(QUOTE), arg_idx)?;
                        rest = after_quote.get(1..).unwrap_or(&[]);
                    } else {
                        quoted = !quoted;
                        rest = after_quote;
                    }
                } else {
                    for _ in 0..slashes {
                        on_event(Some(BACKSLASH), arg_idx)?;
                    }
                    rest = scan;
                }
            } else if ch == QUOTE {
                if quoted && tail.first().copied() == Some(QUOTE) {
                    on_event(Some(QUOTE), arg_idx)?;
                    rest = tail.get(1..).unwrap_or(&[]);
                } else {
                    quoted = !quoted;
                    rest = tail;
                }
            } else {
                on_event(Some(ch), arg_idx)?;
                rest = tail;
            }
        }
        on_event(None, arg_idx)?;
        arg_idx += 1;
    }
    Ok(())
}

/// A snapshot owned by Windows. Release it even if decoding fails partway through.
#[cfg(windows)]
struct WindowsEnvironment(*mut u16);

#[cfg(windows)]
impl WindowsEnvironment {
    fn units(&self) -> Result<&[u16], &'static str> {
        if self.0.is_null() {
            return Err("bstd::entry: GetEnvironmentStringsW failed");
        }
        let mut len = 0usize;
        let mut first = true;
        loop {
            // SAFETY: GetEnvironmentStringsW supplies NUL-terminated strings up to
            // an empty one. Stop on its first NUL, including for an empty block.
            let unit = unsafe { *self.0.add(len) };
            len += 1;
            if first && unit == 0 {
                break;
            }
            first = unit == 0;
        }
        // SAFETY: the snapshot contains these units and lives for this borrow.
        Ok(unsafe { core::slice::from_raw_parts(self.0, len) })
    }
}

#[cfg(windows)]
impl Drop for WindowsEnvironment {
    fn drop(&mut self) {
        if !self.0.is_null() {
            // SAFETY: our non-null snapshot came from GetEnvironmentStringsW.
            let _freed = unsafe { blaze_sys::windows::system::FreeEnvironmentStringsW(self.0) };
        }
    }
}

/// Validate the entire environment, including values. Dropping an entry could
/// hide an inherited policy. Never include environment contents in a diagnostic.
#[cfg(any(windows, test))]
fn parse_windows_env_block<A: core::alloc::Allocator>(
    mut rest: &[u16],
    slab: &mut blaze_own::Vec<u8, A>,
    spans: &mut blaze_own::Vec<(usize, usize), A>,
) -> Result<(), &'static str> {
    const EQUALS: u16 = 0x3d;
    loop {
        let Some(nul) = rest.iter().position(|&u| u == 0) else {
            return Err("bstd::entry: unterminated Windows environment block");
        };
        let (entry, tail) = rest.split_at(nul);
        if entry.is_empty() {
            return Ok(());
        }
        if !entry.contains(&EQUALS) {
            return Err("bstd::entry: missing name separator in Windows environment");
        }
        // Per-drive entries such as `=C:=...` are hidden from Env.
        let hidden = entry.first().copied() == Some(EQUALS);
        let start = slab.len();
        let mut utf8 = [0u8; 4];
        for decoded in core::char::decode_utf16(entry.iter().copied()) {
            let Ok(ch) = decoded else {
                return Err("bstd::entry: unpaired UTF-16 surrogate in Windows environment");
            };
            if !hidden {
                slab.extend_from_slice(ch.encode_utf8(&mut utf8).as_bytes());
            }
        }
        if !hidden {
            slab.push(0);
            spans.push((start, slab.len() - start));
        }
        rest = &tail[1..];
    }
}

/// Read the platform's process start block.
pub(crate) fn read() -> Result<&'static Block, String> {
    #[cfg(not(windows))]
    {
        let (argc, argv, envp) = raw()?;
        // SAFETY: the platform start block lives until exit (see module doc).
        unsafe { decode(argc, argv, envp) }
    }
    #[cfg(windows)]
    decode()
}

/// Like [`crate::entry::run_with_heap_at`], using the C entry's arguments even when
/// libSystem belongs to a different program hosting this one.
///
/// # Safety
/// `argc` must be nonnegative and `argv` must contain that many pointers to immutable
/// NUL-terminated strings that remain valid for the lifetime of this program.
#[cfg(target_os = "macos")]
pub unsafe fn run_with_argv<R: crate::entry::Outcome>(
    os: &'static blaze_core::Os,
    argc: c_int,
    argv: *const *const c_char,
    level: fn(&crate::args::Args) -> crate::telemetry::Level,
    main: impl FnOnce(&crate::cx::Cx, crate::io::Io, crate::mem::Heap) -> R,
) -> super::Exit {
    // SAFETY: the caller supplies main's vector. libSystem owns the environment as in raw().
    let start = || unsafe { decode(argc, argv, (*darwin::_NSGetEnviron()).cast_const().cast()) };
    super::run_from_start(os, start, level, main)
}

/// The vectors must be readable during this call and their strings must live until exit.
#[cfg(not(windows))]
unsafe fn decode(argc: c_int, argv: *const *const c_char, envp: *const *const c_char) -> Result<&'static Block, String> {
    // alloc: once per process, one pointer and length per argument.
    let mut args = Vec::new();
    let mut env = Vec::new();
    let mut bad_arg: Option<(usize, Option<(&'static CStr, usize)>)> = None;

    {
        let mut at = 0usize;
        for _ in 0..argc {
            // SAFETY: the caller guarantees `argc` pointers to program-lifetime C strings.
            let arg: &'static CStr = unsafe { CStr::from_ptr(*argv.add(at)) };
            match arg.to_str() {
                Ok(text) => args.push(text),
                Err(err) => {
                    bad_arg = Some((at, Some((arg, err.valid_up_to()))));
                    break;
                }
            }
            at += 1;
        }
        if bad_arg.is_none() && !envp.is_null() {
            let mut at = 0;
            loop {
                // SAFETY: `envp` is a NULL-terminated array of pointers to NUL-terminated strings
                // (the module's doc says why each lives until exit).
                let entry = unsafe { *envp.add(at) };
                if entry.is_null() {
                    break;
                }
                // SAFETY: as above.
                env.push(unsafe { CStr::from_ptr(entry) });
                at += 1;
            }
        }
    }

    finish(args, env, bad_arg)
}

#[cfg(windows)]
fn decode() -> Result<&'static Block, String> {
    let mut args = Vec::new();
    let mut env = Vec::new();
    let mut bad_arg = None;
    {
        let shared = crate::entry::process_heap().shared();
        let mut slab = blaze_own::Vec::<u8, _>::new_in(shared);
        let mut arg_spans = blaze_own::Vec::<(usize, usize), _>::new_in(shared);
        let mut env_spans = blaze_own::Vec::<(usize, usize), _>::new_in(shared);
        let mut scratch = blaze_own::Vec::<u16, _>::new_in(shared);

        // SAFETY: `GetCommandLineW` returns a process-lifetime NUL-terminated UTF-16 string.
        let cmd_ptr = unsafe { blaze_sys::windows::system::GetCommandLineW() };
        let cmd_units = if cmd_ptr.is_null() {
            &[][..]
        } else {
            let mut len = 0usize;
            // SAFETY: `GetCommandLineW` is NUL-terminated.
            while unsafe { *cmd_ptr.add(len) } != 0 {
                len += 1;
            }
            // SAFETY: `cmd_ptr` is valid for `len` `u16` units for the process's life.
            unsafe { core::slice::from_raw_parts(cmd_ptr, len) }
        };

        if let Err(at) = parse_windows_cmd_line(cmd_units, |ev, idx| match ev {
            Some(u) => {
                scratch.push(u);
                Ok(())
            }
            None => {
                let start = slab.len();
                let mut utf8 = [0u8; 4];
                for decoded in core::char::decode_utf16(scratch.iter().copied()) {
                    let Ok(ch) = decoded else {
                        scratch.clear();
                        return Err(idx);
                    };
                    slab.extend_from_slice(ch.encode_utf8(&mut utf8).as_bytes());
                }
                let len = slab.len() - start;
                arg_spans.push((start, len));
                scratch.clear();
                Ok(())
            }
        }) {
            bad_arg = Some((at, None));
        }

        if bad_arg.is_none() {
            // SAFETY: GetEnvironmentStringsW takes no arguments. The guard owns its result.
            let snapshot = WindowsEnvironment(unsafe { blaze_sys::windows::system::GetEnvironmentStringsW() });
            parse_windows_env_block(snapshot.units()?, &mut slab, &mut env_spans)?;
            drop(snapshot);

            // Leak the single contiguous byte slab once for the process's life.
            let static_bytes: &'static [u8] = slab.leak_static();

            args.reserve(arg_spans.len());
            for &(start, len) in arg_spans.iter() {
                let bytes = static_bytes.get(start..).and_then(|tail| tail.get(..len))
                    .ok_or_else(|| String::from("bstd::rt: invalid Windows argument span"))?;
                let text = core::str::from_utf8(bytes)
                    .map_err(|_| String::from("bstd::rt: invalid UTF-8 in decoded Windows argument"))?;
                args.push(text);
            }
            env.reserve(env_spans.len());
            for &(start, len) in env_spans.iter() {
                let bytes = static_bytes.get(start..).and_then(|tail| tail.get(..len))
                    .ok_or_else(|| String::from("bstd::rt: invalid Windows environment span"))?;
                let entry = CStr::from_bytes_with_nul(bytes)
                    .map_err(|_| String::from("bstd::rt: invalid NUL in decoded Windows environment entry"))?;
                env.push(entry);
            }
        }
    }

    finish(args, env, bad_arg)
}

fn finish(
    args: Vec<&'static str>,
    env: Vec<&'static CStr>,
    bad_arg: Option<(usize, Option<(&'static CStr, usize)>)>,
) -> Result<&'static Block, String> {
    if let Some((at, bad)) = bad_arg {
        let (shown, offset) = match bad {
            Some((arg, valid_up_to)) => (arg, valid_up_to),
            None => (c"unpaired UTF-16 surrogate", 0),
        };
        // alloc: an error's message.
        return Err(format!(
            "bstd::entry: argument {at} of the command line is not UTF-8 at byte {offset} ({}): `Args` holds text",
            shown.to_string_lossy()
        ));
    }
    // alloc: once per process, the block, kept until exit.
    Ok(Box::leak(Box::new(Block { args: args.into_boxed_slice(), env: env.into_boxed_slice() })))
}

#[cfg(test)]
mod tests {
    #[cfg(target_os = "macos")]
    #[test]
    fn c_entry_uses_the_guest_vector_and_checks_utf8() {
        let argv = [c"nested-blaze".as_ptr(), c"".as_ptr(), c"check".as_ptr(), core::ptr::null()];
        // SAFETY: the vector holds three static C strings and there is no environment.
        let block = unsafe { super::decode(3, argv.as_ptr(), core::ptr::null()) }.expect("guest arguments");
        assert_eq!(&*block.args, &["nested-blaze", "", "check"]);

        let bad = [c"nested-blaze".as_ptr(), c"x\xff".as_ptr(), core::ptr::null()];
        // SAFETY: both C strings are static, even though the second is invalid UTF-8.
        let err = unsafe { super::decode(2, bad.as_ptr(), core::ptr::null()) }.err().expect("invalid UTF-8");
        assert!(err.contains("argument 1 of the command line is not UTF-8 at byte 1"));
    }

    /// The block a test process was started with: its first argument is its own path, and
    /// its environment holds what Rust std sees.
    #[test]
    fn the_block_is_what_the_process_was_started_with() {
        let block = super::read().expect("the start block");
        let std_args: alloc::vec::Vec<_> = super::super::std::env::args().collect();
        assert_eq!(block.args.len(), std_args.len());
        assert!(block.args.iter().zip(&std_args).all(|(a, b)| *a == b.as_str()));
        let path = super::super::std::env::var("PATH").expect("a test runs with PATH set");
        // Windows preserves the spelling of names such as Path. Check through
        // Env's platform-aware lookup without printing the variable's contents.
        let env = crate::env::Env::new(crate::env::Vars::process(block), crate::Plant::None);
        let name = crate::env::VarName::new("PATH").expect("a name");
        assert!(matches!(env.get(&name), Ok(Some(found)) if found == path.as_str()), "`Env` finds PATH in the block");
        let args = crate::args::Args::new(crate::args::ArgList::process(block));
        assert_eq!(args.get(0), std_args.first().map(alloc::string::String::as_str));
    }

    #[test]
    fn windows_cmd_line_and_env_block_parsers() {
        fn assert_args(cmd: &str, expected: &[&str]) {
            let mut units = [0u16; 256];
            let mut n_units = 0usize;
            for u in cmd.encode_utf16() {
                units[n_units] = u;
                n_units += 1;
            }
            let mut cur = [0u16; 128];
            let mut cur_len = 0usize;
            let mut bytes = [0u8; 256];
            let mut byte_len = 0usize;
            let mut spans = [(0usize, 0usize); 16];
            let mut n_args = 0usize;
            super::parse_windows_cmd_line(&units[..n_units], |ev, _| {
                match ev {
                    Some(u) => {
                        cur[cur_len] = u;
                        cur_len += 1;
                    }
                    None => {
                        let start = byte_len;
                        let mut utf8 = [0u8; 4];
                        for ch in core::char::decode_utf16(cur[..cur_len].iter().copied()) {
                            let encoded = ch.expect("utf16").encode_utf8(&mut utf8).as_bytes();
                            bytes[byte_len..byte_len + encoded.len()].copy_from_slice(encoded);
                            byte_len += encoded.len();
                        }
                        spans[n_args] = (start, byte_len);
                        n_args += 1;
                        cur_len = 0;
                    }
                }
                Ok(())
            })
            .expect("valid cmd");
            assert_eq!(n_args, expected.len());
            for (i, want) in expected.iter().enumerate() {
                let (s, e) = spans[i];
                assert_eq!(core::str::from_utf8(&bytes[s..e]).expect("utf8"), *want);
            }
        }

        assert_args(
            r#""C:\Program Files\blaze\blaze.exe" check --dir "C:\a b\" --msg "hi "win""" plain"#,
            &[
                r"C:\Program Files\blaze\blaze.exe",
                "check",
                "--dir",
                r#"C:\a b" --msg hi"#,
                r#"win""#,
                "plain",
            ],
        );
        assert_args(
            r#""C:\blaze\bin\blaze.exe" check --offline --dir "C:\Users\runneradmin\hello\\""#,
            &[
                r"C:\blaze\bin\blaze.exe",
                "check",
                "--offline",
                "--dir",
                r"C:\Users\runneradmin\hello\",
            ],
        );

        let heap = blaze_own::testing::heap().shared();
        let mut slab = blaze_own::Vec::new_in(heap);
        let mut spans = blaze_own::Vec::new_in(heap);
        super::parse_windows_env_block(&[0], &mut slab, &mut spans).expect("empty environment");
        assert!(spans.is_empty());
        let units: alloc::vec::Vec<_> = "=C:=C:\\work\0Path=C:\\Windows\0USERPROFILE=C:\\Users\\me\0KEY=😀=\0\0".encode_utf16().collect();
        super::parse_windows_env_block(&units, &mut slab, &mut spans).expect("valid environment");
        assert_eq!(spans.len(), 3);
        for (&(start, len), expected) in spans.iter().zip(["Path=C:\\Windows\0", "USERPROFILE=C:\\Users\\me\0", "KEY=😀=\0"]) {
            assert_eq!(&slab[start..start + len], expected.as_bytes());
        }
    }

    #[test]
    fn windows_env_rejects_malformed_entries_without_disclosing_values() {
        let heap = blaze_own::testing::heap().shared();
        for bad in [0xd800, 0xdc00] {
            for prefix in ["OK=1\0BLAZE_LAUNCH_GRANTS=private", "KEY"] {
                let mut units: alloc::vec::Vec<_> = prefix.encode_utf16().collect();
                units.extend([bad, 0x3d, 0, 0]);
                let mut slab = blaze_own::Vec::new_in(heap);
                let mut spans = blaze_own::Vec::new_in(heap);
                let result = super::parse_windows_env_block(&units, &mut slab, &mut spans);
                assert_eq!(result, Err("bstd::entry: unpaired UTF-16 surrogate in Windows environment"));
            }
        }
        for malformed in ["KEY=value\0", "KEY\0\0"] {
            let units: alloc::vec::Vec<_> = malformed.encode_utf16().collect();
            let mut slab = blaze_own::Vec::new_in(heap);
            let mut spans = blaze_own::Vec::new_in(heap);
            assert!(super::parse_windows_env_block(&units, &mut slab, &mut spans).is_err());
        }
    }

    #[cfg(windows)]
    #[test]
    fn windows_env_refuses_a_missing_snapshot() {
        let missing = super::WindowsEnvironment(core::ptr::null_mut());
        assert_eq!(missing.units(), Err("bstd::entry: GetEnvironmentStringsW failed"));
    }
}
