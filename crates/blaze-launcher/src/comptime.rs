//! A compile-time program's side of the launcher (D175, docs/plan/design/comptime-native.md):
//! the `comptime:` entry form. The process is a compile-time child: its code records run
//! natively as any program's do (run_mode, the parent's socket on descriptor 3), and every C
//! name they bind goes through blaze-comptime-sys's table ([`blaze_launch_rt::run_mode::Table`]),
//! whose functions answer from the layer installed here, speaking blaze-comptime's protocol to
//! the compile-time host on descriptor [`FD`] (4).
//!
//! The order: [`install`] (the layer, its `Hello`, the arguments the host sends), then the
//! run with [`Handed::Comptime`](blaze_launch_rt::run_mode::Handed) of [`argv`] and
//! [`End::Return`](blaze_launch_rt::run_mode::End) (G5: the run returns the entry's status),
//! then [`exit`]: a C `main`'s return is the layer's `exit`, which sends `Exit` and ends the
//! process through [`Pipe`]'s `end`. The launcher owns the process from first to last.
//!
//! [`real`] (the real C library's functions the layer needs) is blaze-sys's
//! `posix::io::real()` on macOS. LEFT, named where it stops: on Linux it is refused, as
//! blaze-sys has no `dlsym` there and blaze-comptime-sys's `Real::dlsym` is required.

use core::ffi::{c_char, c_int};
use core::time::Duration;

use blaze_comptime::wire::split_frame;
use blaze_comptime::{Nanos, WireLimits};
use blaze_comptime_sys::child::{self, Binding, ChildFault, ChildOpts, InstallError, Real, Transport, TransportError};
use blaze_comptime_sys::{Limits, Os};
use blaze_own::{Alloc, cap::Vec};
use blaze_sys::posix::io::{ClockId, PollEvents, PollFd, clock_gettime, close_on_exec, poll, read, write};
use blaze_sys::posix::signal::exit_now;
use blaze_sys::{Errno, Fd, Timespec};

use super::unix::retry_intr;

/// The compile-time host's descriptor: the parent opens it beside the run's socket (3).
pub const FD: Fd = Fd::new(4);

/// The longest the child waits for one frame of the host (rule 18): an answer to a call the
/// host serves from its own state or a file it reads. A host that has not answered in this long
/// is a hang, and the child ends with a fault naming it.
const ANSWER_WITHIN_NS: u64 = 120 * 1_000_000_000;

/// The bytes one `read` takes off the descriptor.
const CHUNK: usize = 16 << 10;

/// Why the compile-time child could not start: each names what is missing.
#[derive(Debug)]
pub enum ComptimeError {
    /// Descriptor 4 is not open: the child was not started by a compile-time host.
    NoHost,
    /// The system's page size did not read (blaze-sys facts.rs).
    Page { why: blaze_sys::facts::AuxError },
    /// The real C library's functions the layer needs are not reachable without a new
    /// `libc::` use (the launcher's port to blaze-sys): the blaze-sys items named.
    NoReal { missing: &'static str },
    TransportAlloc(blaze_own::AllocFailure),
    Install(InstallError),
    Args(ChildFault),
    /// The table has no `exit` of the layer: a bug of blaze-comptime-sys (every row has a
    /// function, its test says).
    NoExit,
}

impl core::fmt::Display for ComptimeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ComptimeError::NoHost => {
                f.write_str("BLAZE_LAUNCH_ENTRY names a compile-time entry and descriptor 4 (the compile-time host) is not open")
            }
            ComptimeError::Page { why } => write!(f, "the system's page size did not read (blaze-sys facts.rs `Aux`): {why:?}"),
            ComptimeError::NoReal { missing } => {
                f.write_str("a compile-time program needs the real C library's functions as values, and blaze-sys does not give them yet: ")?;
                f.write_str(missing)
            }
            ComptimeError::TransportAlloc(why) => write!(f, "allocating the compile-time host transport failed: {why}"),
            ComptimeError::Install(why) => write!(f, "the compile-time layer did not install (blaze-comptime-sys child::install): {why:?}"),
            ComptimeError::Args(why) => write!(f, "the compile-time host's arguments did not arrive (child::argv): {why:?}"),
            ComptimeError::NoExit => f.write_str("blaze-comptime-sys's table binds no `exit` of the layer (child::binding)"),
        }
    }
}

/// The system the compile-time code was built for: this process's, as the layer answers it.
pub const OS: Os = if cfg!(target_os = "macos") { Os::Mac } else { Os::Linux };

/// The transport over [`FD`]: whole frames out, whole frames in (a u32 big-endian length and
/// the body, blaze-comptime wire.rs), each wait to a deadline.
pub struct Pipe {
    fd: Fd,
    /// Unconsumed suffix of the last read. A partial frame accumulates in the caller's buffer.
    pending: core::ops::Range<usize>,
    chunk: [u8; CHUNK],
}

/// Monotonic nanoseconds, or the errno of the clock.
fn mono() -> Result<u64, Errno> {
    let now = clock_gettime(ClockId::Monotonic)?;
    if now.sec < 0 || now.nsec < 0 {
        return Err(Errno::Inval);
    }
    now.sec.unsigned_abs().checked_mul(1_000_000_000)
        .and_then(|s| s.checked_add(now.nsec.unsigned_abs()))
        .ok_or(Errno::Inval)
}

fn io(errno: Errno) -> TransportError {
    TransportError::Io { errno: i32::from(errno.raw()) }
}

// The child transport carries only a category or errno. Report the underlying
// failure here, before it crosses that boundary.
fn malformed_frame(why: blaze_comptime::wire::WireError) -> TransportError {
    crate::write_stderr_line("blaze: invalid compile-time host frame: ", &format_args!("{why:?}"));
    TransportError::Frame
}

fn frame_alloc(why: blaze_own::AllocFailure) -> TransportError {
    crate::write_stderr_line("blaze: allocating compile-time host frame failed: ", &why);
    io(Errno::NoMem)
}

impl Pipe {
    /// Takes at most one body, leaving later frames in the read buffer. While a frame is
    /// incomplete, `into` holds its prefix and all bytes seen so far.
    fn take_frame(&mut self, into: &mut Vec<u8>, alloc: Alloc<'_>) -> Result<bool, TransportError> {
        if self.pending.is_empty() {
            return Ok(false);
        }
        let bytes = self.chunk.get(self.pending.clone()).ok_or(TransportError::Frame)?;
        if into.is_empty() {
            // Coalesced whole frames need only one copy.
            if let Some((body, took)) = split_frame(bytes, WireLimits::SHIPPED).map_err(malformed_frame)? {
                with alloc = alloc { into.try_extend_from_slice(body).map_err(frame_alloc)?; }
                self.pending.start = self.pending.start.checked_add(took)
                    .filter(|end| *end <= self.pending.end)
                    .ok_or(TransportError::Frame)?;
                return Ok(true);
            }
            with alloc = alloc { into.try_extend_from_slice(bytes).map_err(frame_alloc)?; }
            self.pending.start = self.pending.end;
            return Ok(false);
        }
        with alloc = alloc { into.try_extend_from_slice(bytes).map_err(frame_alloc)?; }
        self.pending.start = self.pending.end;
        let frame = into.as_mut_slice();
        let Some((body, took)) = split_frame(frame, WireLimits::SHIPPED).map_err(malformed_frame)? else {
            return Ok(false);
        };
        // The previous read did not complete this frame. All trailing bytes still live
        // in the current chunk, so the next call can start there.
        let len = body.len();
        let trailing = frame.len().checked_sub(took).ok_or(TransportError::Frame)?;
        self.pending.start = self.pending.start.checked_sub(trailing).ok_or(TransportError::Frame)?;
        let start = took.checked_sub(len).ok_or(TransportError::Frame)?;
        frame.copy_within(start..took, 0);
        into.truncate(len);
        Ok(true)
    }
}

impl Transport for Pipe {
    fn send(&mut self, frame: &[u8]) -> Result<(), TransportError> {
        let mut left = frame;
        while !left.is_empty() {
            match retry_intr(|| write(self.fd, left)) {
                Ok(0) => return Err(TransportError::Closed),
                Ok(wrote) => left = left.get(wrote..).ok_or(TransportError::Closed)?,
                Err(errno) => return Err(io(errno)),
            }
        }
        Ok(())
    }

    fn receive(&mut self, into: &mut Vec<u8>) -> Result<(), TransportError> using alloc: Alloc<'_> {
        into.clear();
        let deadline = mono().map_err(io)?.saturating_add(ANSWER_WITHIN_NS);
        loop {
            if self.take_frame(into, alloc)? {
                return Ok(());
            }
            // Recheck the frame deadline and readiness after either syscall is interrupted.
            let received = retry_intr(|| {
                let left = deadline.checked_sub(mono()?).filter(|&left| left > 0).ok_or(Errno::TimedOut)?;
                let timeout = Timespec::from_duration(Duration::from_nanos(left));
                let mut fds = [PollFd::new(self.fd, PollEvents::IN)];
                if poll(&mut fds, Some(timeout))? == 0 {
                    return Ok(None);
                }
                read(self.fd, &mut self.chunk).map(Some)
            }).map_err(io)?;
            match received {
                None => continue,
                Some(0) => return Err(TransportError::Closed),
                Some(got) => self.pending = 0..got,
            }
        }
    }

    fn now(&mut self) -> Nanos {
        match mono() {
            Ok(now) => Nanos(now),
            Err(errno) => self.fault(ChildFault::Transport(io(errno))),
        }
    }

    fn end(&mut self, code: c_int) -> ! {
        // The layer's `exit` sent `Exit` and the host has it: nothing of this process is owed.
        exit_now(code)
    }

    fn fault(&mut self, fault: ChildFault) -> ! {
        // The process ends below whether or not its last words could be written.
        crate::write_stderr_line("blaze: the compile-time program stopped: ", &format_args!("{fault:?}"));
        exit_now(blaze_launch_rt::run_mode::STOPPED)
    }
}

/// The real process's functions the layer itself needs ([`Real`]): `errno`'s cell, `mmap`,
/// `mprotect`, `dlsym` and `RTLD_DEFAULT`. macOS: libSystem's, as values (blaze-sys
/// posix/io/real.rs).
#[cfg(target_os = "macos")]
fn real() -> Result<Real, ComptimeError> {
    let it = blaze_sys::posix::io::real();
    Ok(Real { errno: it.errno, mmap: it.mmap, mprotect: it.mprotect, dlsym: it.dlsym, default_handle: it.default_handle })
}

/// Linux: refused by name. blaze-sys references no C-library symbol there (posix/io/real.rs),
/// so there is no `dlsym` to hand, and blaze-comptime-sys's [`Real`] requires one (for a row the
/// table answers `Own`). The errno cell and `mmap`/`mprotect` could be the layer's own over
/// `blaze_sys::linux::{mmap, mprotect}`, but a `Real` without `dlsym` cannot be made, so building
/// them here would be a half that runs nothing.
#[cfg(target_os = "linux")]
fn real() -> Result<Real, ComptimeError> {
    Err(ComptimeError::NoReal {
        missing: "on Linux blaze-sys offers no `dlsym` (no C-library symbol, posix/io/real.rs), and \
                  blaze-comptime-sys child.rs `Real::dlsym` is required: the layer must own its errno cell and \
                  `mmap`/`mprotect` wrappers over blaze_sys::linux and take `Own` rows' addresses from the launcher's binder",
    })
}

/// The system's page size, which the layer's `sysconf(_SC_PAGESIZE)` answers: macOS's
/// `sysconf`, Linux's auxiliary vector (blaze-sys facts.rs).
fn page() -> Result<u64, ComptimeError> {
    #[cfg(target_os = "macos")]
    let aux = blaze_sys::facts::Aux::from_system();
    #[cfg(target_os = "linux")]
    let aux = blaze_sys::facts::Aux::from_proc();
    aux.map(|aux| blaze_own::blaze_int::Cast::<usize, u64>::widen(aux.page_size())).map_err(|why| ComptimeError::Page { why })
}

/// Installs the layer on [`FD`]: the host's `Hello`, the working directory and the arguments
/// cross now. `alloc` is the process's, for the layer's own state (never the code's `malloc`,
/// never `Global`).
pub fn install(alloc: Alloc<'static>) -> Result<(), ComptimeError> {
    // Inherited across the launcher's exec only. A later exec must not keep
    // the host waiting for EOF on this child's transport.
    match retry_intr(|| {
        if close_on_exec(FD)? { Ok(()) } else { blaze_sys::posix::io::set_close_on_exec(FD, true) }
    }) {
        Ok(()) => {}
        Err(Errno::BadF) => return Err(ComptimeError::NoHost),
        Err(errno) => {
            return Err(ComptimeError::Install(InstallError::Fault(ChildFault::Transport(io(errno)))));
        }
    }
    let page = page()?;
    let real = real()?;
    let pipe = Pipe { fd: FD, pending: 0..0, chunk: [0; CHUNK] };
    // The layer keeps its transport for the process's life: a box in `alloc`, never freed.
    let pipe = blaze_own::Box::try_new_in(pipe, alloc)
        .map_err(|refused| ComptimeError::TransportAlloc(refused.why))?;
    let transport: &'static mut dyn Transport = blaze_own::Box::leak_static(pipe);
    let opts = ChildOpts { os: OS, limits: Limits { page, .. }, alloc, transport, real };
    child::install(opts).map_err(ComptimeError::Install)
}

/// The arguments the host sent, for the entry.
pub fn argv() -> Result<(c_int, *const *const c_char), ComptimeError> {
    child::argv().map_err(ComptimeError::Args)
}

/// Ends the process as a C `main`'s return does: the layer's `exit` with `status`, which sends
/// `Exit` and ends through [`Pipe`]'s `end`. Returns only when the table has no such function.
pub fn exit(status: c_int) -> ComptimeError {
    const _: () = assert!(
        core::mem::size_of::<usize>() == core::mem::size_of::<unsafe extern "C" fn(c_int) -> !>()
    );
    let Ok(Binding::Here(at)) = child::binding("exit", OS) else {
        return ComptimeError::NoExit;
    };
    if at == 0 {
        return ComptimeError::NoExit;
    }
    // SAFETY: `at` is non-zero and is the layer's `exit` (blaze-comptime-sys child.rs `c_exit`),
    // an `unsafe extern "C" fn(c_int) -> !` by the table's row, installed above; `usize` and the
    // function pointer have identical size (asserted above) and `c_exit` ends the process on every
    // path.
    let exit: unsafe extern "C" fn(c_int) -> ! = unsafe { core::mem::transmute(at) };
    // SAFETY: called on the program's one thread after its entry returned, as C's `exit` is.
    unsafe { exit(status) }
}

#[cfg(test)]
mod tests {
    #![forbid(unsafe_code)]

    use blaze_own::{DropWith, LinearGuard};

    use super::*;

    #[test]
    fn frames_survive_split_and_coalesced_reads() {
        let wire = b"\0\0\0\x03abc\0\0\0\0\0\0\0\x02de";
        let expected: [&[u8]; 3] = [b"abc", b"", b"de"];
        let alloc = blaze_own::testing::heap().alloc();
        let mut body = LinearGuard::new(Vec::new(), |bytes| bytes.drop_with(alloc));
        let mut pipe = Pipe { fd: FD, pending: 0..0, chunk: [0; CHUNK] };
        for width in 1..=wire.len() {
            let mut seen = 0;
            for chunk in wire.chunks(width) {
                pipe.chunk[..chunk.len()].copy_from_slice(chunk);
                pipe.pending = 0..chunk.len();
                while pipe.take_frame(&mut body, alloc).expect("valid frame") {
                    assert_eq!(body.as_slice(), expected[seen]);
                    seen += 1;
                    body.clear();
                }
                assert!(pipe.pending.is_empty());
            }
            assert_eq!(seen, expected.len());
            assert!(body.is_empty());
        }
    }
}
