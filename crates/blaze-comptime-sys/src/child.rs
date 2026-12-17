//! THE C FUNCTIONS (feature `child`): linked into blaze-launcher, never exported under the C
//! names (no `no_mangle`: the launcher's own calls keep the real C library). The launcher's
//! binder asks [`binding`] for every outside name of a compile-time run's code records and
//! binds the address it gets, or the process's own definition for [`Binding::Own`], or refuses
//! the record with the [`BindRefused`] it gets.
//!
//! Each function is thin: C arguments in, one [`Sys`] call, [`drive`] while the call is with
//! the host, the C answer out (a value, or `-1` with `errno` set through [`Real::errno`]).
//!
//! THE ONE PROCESS STATIC (the C7 exception this crate names): the C functions are reached by
//! address from code that passes them no context, so the layer lives in one cell, [`LAYER`],
//! installed once by [`install`] before the entry runs. It is sound because a compile-time
//! child has ONE thread (`pthread_create` is refused), and a reentrant call (a signal handler,
//! a callback into the layer from the layer) is a typed fault, never a second borrow.
//!
//! # Safety of bound addresses
//! Invoke only with the matching native C prototype on the installing thread, outside
//! signal handlers. The installer must have supplied the actual libc operations in
//! `Real`. Foreign buffers must be live in one allocation, initialized for reads and
//! exclusive for writes, and remain so across callbacks. No callback may unwind into
//! Rust or invalidate layer storage. These are non-unwinding `extern "C"` boundaries:
//! a Rust panic reaching one aborts, including a fault with no C error return.

#![expect(unsafe_code, reason = "C ABI entry points and guarded process state for the child")]

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};
use core::ffi::{CStr, c_char, c_int, c_long, c_uint, c_void};

use blaze_comptime::{GuestEffect, GuestEvent, Nanos};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use crate::errno::{Errno, Os};
use crate::sys::{DirEnt, Fault, Fd, Kind, Limits, Ret, StatOut, Sys, SysOpts, SysState, consts, mmap_allowed, mprotect_allowed};
use crate::table::{BindRefused, How, find};

/// The launcher's side of the protocol descriptor, and the process's end.
pub trait Transport {
    /// One frame, whole (`GuestEffect::Send`).
    fn send(&mut self, frame: &[u8]) -> Result<(), TransportError>;
    /// The next frame's BODY (the length prefix read and checked by `split_frame`), into
    /// `into`, cleared first. Preserve its allocation region: use the supplied
    /// grant for every growth and never swap in storage from another allocator.
    fn receive(&mut self, into: &mut Vec<u8>) -> Result<(), TransportError> using alloc: Alloc<'_>;
    /// The launcher's clock, for the machines' `now` (never answered to the code).
    fn now(&mut self) -> Nanos;
    /// The run is over: `exit`, `abort`, a macro's `Return`. The launcher ends the process
    /// with `code` (G5: today's `run` ends with `libc::exit`).
    fn end(&mut self, code: i32) -> !;
    /// The layer cannot go on: the launcher reports `fault` on its own stream and ends.
    fn fault(&mut self, fault: ChildFault) -> !;
}

/// Why the transport failed: the host is gone or sent bytes that are not a frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TransportError {
    Closed,
    Io { errno: i32 },
    Frame,
}

/// Why the child stops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ChildFault {
    Sys(Fault),
    Transport(TransportError),
    /// A C function of the layer was called from inside the layer (a signal handler).
    Reentered,
    /// A C function before [`install`].
    NotInstalled,
    /// A C function with no failure value whose host call failed (`arc4random_buf`).
    Unanswerable { name: &'static str },
    /// The machine finished a call with another kind of answer than the call gives
    /// (`want` names the kind expected): a bug of this crate, and no C answer would be true.
    WrongAnswer { want: &'static str },
    /// The machine finished a call but the state the answer points at is not there
    /// (`what`: the arguments after `Args`, the words after `EnvAll`, a `getenv` index).
    AnswerMissing { what: &'static str },
}

/// The real C library's functions the layer itself needs, handed in (rule 75: nothing found
/// by the layer on its own).
#[derive(Clone, Copy)]
pub struct Real {
    /// `__error` (macOS) or `__errno_location` (Linux).
    pub errno: unsafe extern "C" fn() -> *mut c_int,
    pub mmap: unsafe extern "C" fn(*mut c_void, usize, c_int, c_int, c_int, i64) -> *mut c_void,
    pub mprotect: unsafe extern "C" fn(*mut c_void, usize, c_int) -> c_int,
    /// The real loader's lookup, used ONLY for a name the table answers [`How::Own`] (a weak
    /// lookup by the code of such a name: the table admitted it already).
    pub dlsym: unsafe extern "C" fn(*mut c_void, *const c_char) -> *mut c_void,
    /// `RTLD_DEFAULT` (macOS `(void *)-2`, Linux `NULL`).
    pub default_handle: *mut c_void,
}

/// [`install`]'s arguments.
pub struct ChildOpts {
    pub os: Os,
    pub limits: Limits,
    /// The process's allocator for the layer's own state: never the code's `malloc` (which
    /// the code may have replaced) and never `Global` (rule 75).
    pub alloc: Alloc<'static>,
    pub transport: &'static mut dyn Transport,
    pub real: Real,
}

/// Why [`install`] refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InstallError {
    /// A layer is installed already: one per process.
    Twice,
    Fault(ChildFault),
    /// The host refused the arguments.
    Args { errno: Errno },
}

/// Launcher transports are borrowed. The C entry points own their transport for
/// exactly the layer's lifetime, including a failed installation.
pub(crate) enum TransportSlot {
    Launcher(&'static mut dyn Transport),
    #[cfg(test)]
    Mock(crate::tests::child_transport_tests::MockTransport),
    #[cfg(feature = "export-c-abi")]
    Pipe(crate::c_export::Pipe),
    #[cfg(feature = "export-c-abi")]
    Inproc(crate::c_export::InprocTransport),
}

impl TransportSlot {
    fn get(&mut self) -> &mut dyn Transport {
        match self {
            Self::Launcher(transport) => &mut **transport,
            #[cfg(test)]
            Self::Mock(transport) => transport,
            #[cfg(feature = "export-c-abi")]
            Self::Pipe(pipe) => pipe,
            #[cfg(feature = "export-c-abi")]
            Self::Inproc(callback) => callback,
        }
    }
}

struct Layer {
    sys: Sys<'static>,
    transport: TransportSlot,
    real: Real,
    buffers: LinearGuard<(LayerBuffers, Alloc<'static>), fn((LayerBuffers, Alloc<'static>))>,
}

struct LayerBuffers {
    /// Shared with the launcher's implementation of Transport::receive.
    frame: Vec<u8>,
    /// Pointer arrays into the layer's words, NULL-ended.
    argv: Vec<*const c_char>,
    environ: Vec<*const c_char>,
    /// `posix_spawn` words: `argv[1..]` and `envp`.
    words: Vec<u8>,
    envp: Vec<u8>,
    gather: Vec<u8>,
    /// One stable, independently allocated dirent per active descriptor.
    dirents: Vec<Vec<u64>>,
    /// Opaque copyfile handles address slots, never layer memory.
    copies: Vec<Option<u64>>,
    free_copies: Vec<usize>,
}

impl LayerBuffers {
    fn release((buffers, alloc): (Self, Alloc<'_>)) {
        let Self { frame, argv, environ, words, envp, gather, dirents, copies, free_copies } = buffers;
        // The nested vectors need element teardown. Keep them guarded while
        // tuple DropWith releases the flat buffers, including on unwind.
        let _dirents = LinearGuard::new(dirents, |slots| slots.drop_with_alloc_elems(alloc));
        let inputs = ((frame, argv), (environ, words));
        let scratch = ((envp, gather), (copies, free_copies));
        (inputs, scratch).drop_with(alloc);
    }
}

/// The cell (the module doc: one thread, reentry refused).
struct Cell {
    busy: AtomicBool,
    layer: UnsafeCell<Option<Layer>>,
    // C retains these addresses across calls. Borrowing Layer must never invalidate them.
    argc: UnsafeCell<c_int>,
    argv: UnsafeCell<*const *const c_char>,
    environ: UnsafeCell<*const *const c_char>,
}

// SAFETY: the gate serializes installation and access. Only the installing
// thread may use or drop the !Send payload. The C contract above confines
// escaped pointers to that thread outside layer calls.
unsafe impl Sync for Cell {}

// A mutex alone cannot authorize using a launcher transport on a different
// thread. A fresh thread starts with false even if the OS reuses a thread ID.
#[thread_local]
static OWNS_LAYER: core::cell::Cell<bool> = core::cell::Cell::new(false);

static LAYER: Cell = Cell {
    busy: AtomicBool::new(false),
    layer: UnsafeCell::new(None),
    argc: UnsafeCell::new(0),
    argv: UnsafeCell::new(core::ptr::null()),
    environ: UnsafeCell::new(core::ptr::null()),
};

struct Access<'a>(&'a AtomicBool);

impl<'a> Access<'a> {
    fn acquire(flag: &'a AtomicBool) -> Result<Self, ChildFault> {
        match flag.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed) {
            Ok(_) => Ok(Self(flag)),
            Err(_) => Err(ChildFault::Reentered),
        }
    }
}

impl Drop for Access<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

/// Arithmetic and alignment checks only. The caller still supplies a live
/// allocation with the required access and initialization.
pub(crate) fn valid_range<T>(p: *const T, len: usize) -> bool {
    let Some(bytes) = len.checked_mul(core::mem::size_of::<T>()) else { return false };
    !p.is_null() && p.is_aligned() && bytes <= isize::MAX.cast_unsigned() && p.addr().checked_add(bytes).is_some()
}

#[cfg(test)]
#[test]
fn access_rejects_nested_borrows_and_releases_on_return() {
    let flag = AtomicBool::new(false);
    let access = Access::acquire(&flag).unwrap();
    assert!(matches!(Access::acquire(&flag), Err(ChildFault::Reentered)));
    drop(access);
    assert!(Access::acquire(&flag).is_ok());
    assert!(!valid_range(core::ptr::null::<u8>(), 0));
    assert!(!valid_range(core::ptr::without_provenance::<u64>(1), 1));
    assert!(!valid_range(core::ptr::without_provenance::<u64>(8), usize::MAX));
    assert!(!valid_range(core::ptr::without_provenance::<u8>(usize::MAX), 1));
}

/// Installs the layer: `Hello`, the working directory and the arguments cross now.
pub fn install(opts: ChildOpts) -> Result<(), InstallError> {
    install_layer(opts.os, opts.limits, opts.alloc, TransportSlot::Launcher(opts.transport), opts.real)
}

pub(crate) fn install_layer(
    os: Os,
    limits: Limits,
    alloc: Alloc<'static>,
    transport: TransportSlot,
    real: Real,
) -> Result<(), InstallError> {
    // Struct sizes, variadic argument lists and flag values are native ABI facts.
    let native = match os {
        Os::Mac => cfg!(target_os = "macos"),
        Os::Linux => cfg!(all(target_os = "linux", any(target_env = "gnu", target_env = "musl"))),
    };
    if !native || !cfg!(all(target_pointer_width = "64", any(target_arch = "aarch64", target_arch = "x86_64"))) {
        return Err(InstallError::Fault(ChildFault::Unanswerable { name: "native child ABI" }));
    }
    let _access = Access::acquire(&LAYER.busy).map_err(InstallError::Fault)?;
    // SAFETY: `_access` serializes access to `LAYER.layer`; read only the Option discriminant
    // before checking ownership so a non-owner thread never takes `&mut` to a `!Send` `Layer`.
    if !OWNS_LAYER.get() && unsafe { (*LAYER.layer.get()).is_some() } {
        return Err(InstallError::Twice);
    }
    // SAFETY: `_access` is held and either the slot is empty or the calling thread owns it.
    let cell = unsafe { &mut *LAYER.layer.get() };
    #[cfg(feature = "export-c-abi")]
    if OWNS_LAYER.get() && matches!((&*cell, &transport), (Some(Layer { transport: TransportSlot::Inproc(_), .. }), TransportSlot::Inproc(_))) {
        OWNS_LAYER.set(false);
        // SAFETY: `_access` is held; clear C-facing pointers before dropping their backing buffers.
        unsafe {
            *LAYER.argc.get() = 0;
            *LAYER.argv.get() = core::ptr::null();
            *LAYER.environ.get() = core::ptr::null();
        }
        drop(cell.take());
    }
    if cell.is_some() {
        return Err(InstallError::Twice);
    }
    let buffers = LayerBuffers {
        frame: Vec::new(),
        argv: Vec::new(),
        environ: Vec::new(),
        words: Vec::new(),
        envp: Vec::new(),
        gather: Vec::new(),
        dirents: Vec::new(),
        copies: Vec::new(),
        free_copies: Vec::new(),
    };
    let release: fn((LayerBuffers, Alloc<'static>)) = LayerBuffers::release;
    let mut layer = Layer {
        sys: Sys::new(SysOpts { os, limits, alloc, .. }),
        transport,
        real,
        buffers: LinearGuard::new((buffers, alloc), release),
    };
    start(&mut layer).map_err(InstallError::Fault)?;
    if let Err(fault) = layer.sys.args() {
        return Err(InstallError::Fault(ChildFault::Sys(fault)));
    }
    if let Err(errno) = drive(&mut layer) {
        return Err(InstallError::Args { errno });
    }
    with alloc = alloc { build_argv(&mut layer).map_err(InstallError::Fault)?; }
    *cell = Some(layer);
    OWNS_LAYER.set(true);
    Ok(())
}

/// `argc` and `argv` for the entry (the launcher's `comptime:` form passes them to `main`).
pub fn argv() -> Result<(c_int, *const *const c_char), ChildFault> {
    // SAFETY: the gate protects the installed C words.
    with(|_| unsafe { Ok((*LAYER.argc.get(), *LAYER.argv.get())) })
}

fn start(layer: &mut Layer) -> Result<(), ChildFault> {
    while layer.sys.state() == SysState::Starting {
        pump(layer)?;
    }
    if layer.sys.state() == SysState::Broken {
        return Err(ChildFault::Sys(match layer.sys.result() {
            Err(fault) => fault,
            Ok(_) => Fault::Busy { state: SysState::Broken },
        }));
    }
    Ok(())
}

/// One exchange: send what the machine has, read one frame, step it in.
fn pump(layer: &mut Layer) -> Result<(), ChildFault> {
    while let Some(GuestEffect::Send { frame }) = layer.sys.next_effect() {
        layer.transport.get().send(frame).map_err(ChildFault::Transport)?;
    }
    if let SysState::Ended { code } = layer.sys.state() {
        layer.transport.get().end(code);
    }
    with alloc = layer.buffers.1 {
        layer.transport.get().receive(&mut layer.buffers.0.frame).map_err(ChildFault::Transport)?;
    }
    let now = layer.transport.get().now();
    layer.sys.step(now, GuestEvent::Frame(&layer.buffers.0.frame)).map_err(ChildFault::Sys)
}

/// Drives the call in flight to its answer.
fn drive(layer: &mut Layer) -> Result<Ret, Errno> {
    loop {
        match layer.sys.state() {
            SysState::Done | SysState::Broken => {
                return match layer.sys.result() {
                    Ok(result) => result,
                    Err(fault) => layer.transport.get().fault(ChildFault::Sys(fault)),
                };
            }
            SysState::Asking | SysState::Starting | SysState::Ended { .. } => {
                if let Err(fault) = pump(layer) {
                    layer.transport.get().fault(fault);
                }
            }
            SysState::Ready => layer.transport.get().fault(ChildFault::Sys(Fault::Busy { state: SysState::Ready })),
        }
    }
}

/// Runs `body` on the layer, refusing reentry.
fn with<T>(body: impl FnOnce(&mut Layer) -> Result<T, ChildFault>) -> Result<T, ChildFault> {
    let _access = Access::acquire(&LAYER.busy)?;
    if !OWNS_LAYER.get() {
        return Err(ChildFault::NotInstalled);
    }
    // SAFETY: the guard is held across the entire borrow, including callbacks.
    let layer = unsafe { (*LAYER.layer.get()).as_mut() }.ok_or(ChildFault::NotInstalled)?;
    body(layer)
}

#[cfg(any(feature = "export-c-abi", test))]
pub(crate) fn clear_inproc() -> Result<(), ChildFault> {
    let _access = Access::acquire(&LAYER.busy)?;
    if !OWNS_LAYER.get() {
        return Err(ChildFault::NotInstalled);
    }
    // SAFETY: the owner holds the gate and the previous invocation has returned.
    let cell = unsafe { &mut *LAYER.layer.get() };
    match cell.as_ref().map(|layer| &layer.transport) {
        None | Some(TransportSlot::Launcher(_)) => return Ok(()),
        #[cfg(feature = "export-c-abi")]
        Some(TransportSlot::Pipe(_)) => return Ok(()),
        #[cfg(feature = "export-c-abi")]
        Some(TransportSlot::Inproc(_)) => {}
        #[cfg(test)]
        Some(TransportSlot::Mock(_)) => {}
    }
    OWNS_LAYER.set(false);
    // SAFETY: the owner holds `_access`; clear C-facing pointers before dropping backing buffers.
    unsafe {
        *LAYER.argc.get() = 0;
        *LAYER.argv.get() = core::ptr::null();
        *LAYER.environ.get() = core::ptr::null();
    }
    drop(cell.take());
    Ok(())
}

fn c<T>(body: impl FnOnce(&mut Layer) -> T) -> T {
    match with(|layer| Ok(body(layer))) {
        Ok(value) => value,
        // Reentry cannot even borrow the transport to report the fault.
        Err(fault) => panic!("blaze-comptime-sys: unavailable child layer ({fault:?})"),
    }
}

fn os(layer: &Layer) -> Os {
    layer.sys.os()
}

fn set_errno(layer: &Layer, errno: Errno) {
    set_errno_code(layer, errno.code(os(layer)));
}

fn set_errno_code(layer: &Layer, code: c_int) {
    // SAFETY: only bound C calls use Real, with the native TLS accessor
    // required by the bound-address contract on this thread.
    let slot = unsafe { (layer.real.errno)() };
    assert!(valid_range(slot, 1), "invalid child errno slot");
    // SAFETY: the accessor supplies the calling thread's writable errno word.
    unsafe { slot.write(code) };
}

/// Evaluate the result before borrowing the layer to set errno. The caller's
/// return type selects int, ssize_t or long. Sys bounds descriptors and PIDs
/// to i32, and buffer ranges to isize::MAX.
fn answer<T: TryFrom<i64> + From<i8>>(result: Result<i64, Errno>, layer: &Layer) -> T {
    let errno = match result {
        Ok(value) => match T::try_from(value) {
            Ok(n) => return n,
            Err(_) => Errno::Range,
        },
        Err(errno) => errno,
    };
    set_errno(layer, errno);
    T::from(-1i8)
}

/// Drives a call already started on the machine (for a start that borrows the layer's own
/// buffers, which `ask`'s closure cannot).
fn started(layer: &mut Layer, start: Result<(), Fault>) -> Result<Ret, Errno> {
    if let Err(fault) = start {
        layer.transport.get().fault(ChildFault::Sys(fault));
    }
    drive(layer)
}

/// Starts a call on the machine and drives it.
fn ask(layer: &mut Layer, start: impl FnOnce(&mut Sys<'static>) -> Result<(), Fault>) -> Result<Ret, Errno> {
    if let Err(fault) = start(&mut layer.sys) {
        layer.transport.get().fault(ChildFault::Sys(fault));
    }
    drive(layer)
}

/// The integer answer of a call that answers `Ret::Int`; any other kind ends the run
/// (`ChildFault::WrongAnswer`), never a made-up `0`.
fn as_int(layer: &mut Layer, ret: Result<Ret, Errno>) -> Result<i64, Errno> {
    match ret? {
        Ret::Int(value) => Ok(value),
        Ret::Nanos(_) | Ret::Stat(_) | Ret::Env(_) | Ret::Scratch | Ret::State => layer.transport.get().fault(ChildFault::WrongAnswer { want: "Int" }),
    }
}

/// The bytes of a C string.
///
/// # Safety
/// A non-null `p` must point to one readable, immutable allocation through
/// the first NUL (inclusive), within isize::MAX bytes, for all of `'p`.
unsafe fn bytes<'p>(p: *const c_char) -> &'p [u8] {
    if p.is_null() {
        return &[];
    }
    // SAFETY: the caller guarantees the complete string and its lifetime.
    unsafe { CStr::from_ptr(p) }.to_bytes()
}


fn build_argv(layer: &mut Layer) -> Result<(), ChildFault> using alloc: Alloc<'_> {
    layer.buffers.0.argv.clear();
    // `Args` was answered (the caller drove it to `Ok`): no words is a bug, not an empty argv.
    // C main may modify the argument strings. Preserve write permission even
    // though the launcher's public argv accessor returns const pointers.
    let words = layer.sys.args_words_mut().ok_or(ChildFault::AnswerMissing { what: "args words after Args" })?;
    if !words.is_empty() && words.last() != Some(&0) {
        return Err(ChildFault::AnswerMissing { what: "argv terminator" });
    }
    let mut count: c_int = 0;
    for word in words.split_inclusive_mut(|b| *b == 0) {
        layer.buffers.0.argv.push(word.as_mut_ptr().cast::<c_char>().cast_const());
        count = count.checked_add(1).ok_or(ChildFault::Unanswerable { name: "argc" })?;
    }
    layer.buffers.0.argv.push(core::ptr::null());
    // SAFETY: install holds the gate and publishes only complete arrays.
    unsafe {
        *LAYER.argv.get() = layer.buffers.0.argv.as_mut_ptr();
        *LAYER.argc.get() = count;
        *LAYER.environ.get() = core::ptr::null();
    }
    Ok(())
}

/// `environ` and `_NSGetEnviron` have no failure value: an `EnvAll` the host does not answer
/// ends the run (`Unanswerable`), never an empty environment the code would read as "unset".
fn build_environ(layer: &mut Layer) {
    if !layer.buffers.0.environ.is_empty() && layer.sys.environ_words().is_some() {
        return;
    }
    if ask(layer, |sys| sys.environ()).is_err() {
        layer.transport.get().fault(ChildFault::Unanswerable { name: "environ" });
    }
    if layer.sys.environ_words().is_none() {
        layer.transport.get().fault(ChildFault::AnswerMissing { what: "environ words after EnvAll" });
    }
    with alloc = layer.buffers.1 {
        layer.buffers.0.environ.clear();
        if let Some(words) = layer.sys.environ_words_mut() {
            if !words.is_empty() && words.last() != Some(&0) {
                layer.transport.get().fault(ChildFault::AnswerMissing { what: "environ terminator" });
            }
            for word in words.split_inclusive_mut(|b| *b == 0) {
                layer.buffers.0.environ.push(word.as_mut_ptr().cast::<c_char>().cast_const());
            }
        }
        layer.buffers.0.environ.push(core::ptr::null());
    }
    // SAFETY: published under the gate after rebuilding every pointer.
    unsafe { *LAYER.environ.get() = layer.buffers.0.environ.as_mut_ptr() };
}

// ---- binding --------------------------------------------------------------------------------

/// How the launcher binds one outside name of a compile-time run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binding {
    /// The process's own definition (the launcher's `dlsym`).
    Own,
    /// This address.
    Here(usize),
}

/// The binding of `name` on the installed layer's system: the table's row, then this
/// module's function for it. A `How::Data` row's binding builds its word IN THE LAYER, so it is
/// asked only on the thread that installed the layer (the cell's SAFETY); every other row is
/// answered from constants and may be asked from any thread. A row with no function here is a bug of this crate, refused like a
/// missing row (a test checks every row has one).
pub fn binding(name: &str, os: Os) -> Result<Binding, BindRefused<'_>> {
    Ok(match binding_ptr(name, os)? {
        None => Binding::Own,
        Some(ptr) => Binding::Here(ptr.expose_provenance()),
    })
}

// Preserve provenance for dlsym. Only the launcher's integer address API
// needs to expose it. None delegates a table-approved name to the loader.
fn binding_ptr(name: &str, os: Os) -> Result<Option<*mut c_void>, BindRefused<'_>> {
    let row = find(name, os)?;
    let ptr = match row.how {
        How::Own => return Ok(None),
        How::Data => data(name),
        How::Local | How::Asks(_) | How::Refused(_) | How::OwnChecked => function_ptr(name).map(|p| p.cast_mut().cast()),
    };
    ptr.map(Some).ok_or(BindRefused { name, why: crate::table::Unbound::NotInTable })
}

fn data(name: &str) -> Option<*mut c_void> {
    match name {
        "environ" => match with(|layer| {
            build_environ(layer);
            Ok(LAYER.environ.get().cast::<c_void>())
        }) {
            Ok(address) => Some(address),
            Err(ChildFault::NotInstalled | ChildFault::Reentered) => None,
            Err(fault) => panic!("unexpected child data fault: {fault:?}"),
        },
        _ => None,
    }
}

macro_rules! table_fns {
    ($($c:literal => $f:ident),* $(,)?) => {
        /// The function bound for each `Local`, `Asks`, `Refused` and `OwnChecked` row.
        pub fn function(name: &str) -> Option<usize> {
            function_ptr(name).map(|address| address.expose_provenance())
        }

        pub(crate) fn function_ptr(name: &str) -> Option<*const ()> {
            match name {
                $($c => Some($f as *const ()),)*
                _ => None,
            }
        }
    };
}

// Every address returned by function() is also callable without the static export
// layer. Keep the full native prototype even for arguments the policy ignores.
#[cfg(target_os = "macos")]
type GroupCount = c_int;
#[cfg(not(target_os = "macos"))]
type GroupCount = usize;

fn deny_call(name: &[u8], errno: Errno) -> c_int {
    c(|layer| {
        let ret = ask(layer, |sys| sys.denied(name, errno));
        answer(as_int(layer, ret), layer)
    })
}

// SAFETY: child ABI only. Denial reads no caller memory and never forks or execs.
unsafe extern "C" fn chmod(_: *const c_char, _: Mode) -> c_int { deny_call(b"chmod", Errno::Perm) }
unsafe extern "C" fn chown(_: *const c_char, _: c_uint, _: c_uint) -> c_int { deny_call(b"chown", Errno::Perm) }
unsafe extern "C" fn chroot(_: *const c_char) -> c_int { deny_call(b"chroot", Errno::Perm) }
unsafe extern "C" fn execve(_: *const c_char, _: *const *const c_char, _: *const *const c_char) -> c_int { deny_call(b"execve", Errno::NoSys) }
unsafe extern "C" fn execvp(_: *const c_char, _: *const *const c_char) -> c_int { deny_call(b"execvp", Errno::NoSys) }
unsafe extern "C" fn fchmod(_: c_int, _: Mode) -> c_int { deny_call(b"fchmod", Errno::Perm) }
unsafe extern "C" fn fchmodat(_: c_int, _: *const c_char, _: Mode, _: c_int) -> c_int { deny_call(b"fchmodat", Errno::Perm) }
unsafe extern "C" fn fchown(_: c_int, _: c_uint, _: c_uint) -> c_int { deny_call(b"fchown", Errno::Perm) }
unsafe extern "C" fn fork() -> c_int { deny_call(b"fork", Errno::NoSys) }
unsafe extern "C" fn fsetattrlist(_: c_int, _: *mut c_void, _: *mut c_void, _: usize, _: c_uint) -> c_int { deny_call(b"fsetattrlist", Errno::Perm) }
unsafe extern "C" fn futimens(_: c_int, _: *const c_void) -> c_int { deny_call(b"futimens", Errno::Perm) }
unsafe extern "C" fn lchown(_: *const c_char, _: c_uint, _: c_uint) -> c_int { deny_call(b"lchown", Errno::Perm) }
unsafe extern "C" fn link(_: *const c_char, _: *const c_char) -> c_int { deny_call(b"link", Errno::Perm) }
unsafe extern "C" fn linkat(_: c_int, _: *const c_char, _: c_int, _: *const c_char, _: c_int) -> c_int { deny_call(b"linkat", Errno::Perm) }
unsafe extern "C" fn mkfifo(_: *const c_char, _: Mode) -> c_int { deny_call(b"mkfifo", Errno::Perm) }
unsafe extern "C" fn pause() -> c_int { deny_call(b"pause", Errno::Intr) }
unsafe extern "C" fn setattrlist(_: *const c_char, _: *mut c_void, _: *mut c_void, _: usize, _: c_uint) -> c_int { deny_call(b"setattrlist", Errno::Perm) }
unsafe extern "C" fn setgid(_: c_uint) -> c_int { deny_call(b"setgid", Errno::Perm) }
unsafe extern "C" fn setgroups(_: GroupCount, _: *const c_uint) -> c_int { deny_call(b"setgroups", Errno::Perm) }
unsafe extern "C" fn setpgid(_: c_int, _: c_int) -> c_int { deny_call(b"setpgid", Errno::Perm) }
unsafe extern "C" fn setsid() -> c_int { deny_call(b"setsid", Errno::Perm) }
unsafe extern "C" fn setuid(_: c_uint) -> c_int { deny_call(b"setuid", Errno::Perm) }
unsafe extern "C" fn symlink(_: *const c_char, _: *const c_char) -> c_int { deny_call(b"symlink", Errno::Perm) }
unsafe extern "C" fn utimensat(_: c_int, _: *const c_char, _: *const c_void, _: c_int) -> c_int { deny_call(b"utimensat", Errno::Perm) }

// SAFETY: child ABI only. Only the descriptor is inspected. No pointer is followed.
unsafe extern "C" fn accept(fd: c_int, _: *mut c_void, _: *mut c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn accept4(fd: c_int, _: *mut c_void, _: *mut c_uint, _: c_int) -> c_int { sock_fd(fd) }
unsafe extern "C" fn bind(fd: c_int, _: *const c_void, _: c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn connect(fd: c_int, _: *const c_void, _: c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn getpeereid(fd: c_int, _: *mut c_uint, _: *mut c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn getpeername(fd: c_int, _: *mut c_void, _: *mut c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn getsockname(fd: c_int, _: *mut c_void, _: *mut c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn getsockopt(fd: c_int, _: c_int, _: c_int, _: *mut c_void, _: *mut c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn listen(fd: c_int, _: c_int) -> c_int { sock_fd(fd) }
unsafe extern "C" fn setsockopt(fd: c_int, _: c_int, _: c_int, _: *const c_void, _: c_uint) -> c_int { sock_fd(fd) }
unsafe extern "C" fn shutdown(fd: c_int, _: c_int) -> c_int { sock_fd(fd) }

unsafe extern "C" fn recv(fd: c_int, _: *mut c_void, _: usize, _: c_int) -> isize { sock_fd(fd) }
unsafe extern "C" fn recvfrom(fd: c_int, _: *mut c_void, _: usize, _: c_int, _: *mut c_void, _: *mut c_uint) -> isize { sock_fd(fd) }
unsafe extern "C" fn recvmsg(fd: c_int, _: *mut c_void, _: c_int) -> isize { sock_fd(fd) }
unsafe extern "C" fn send(fd: c_int, _: *const c_void, _: usize, _: c_int) -> isize { sock_fd(fd) }
unsafe extern "C" fn sendmsg(fd: c_int, _: *const c_void, _: c_int) -> isize { sock_fd(fd) }
unsafe extern "C" fn sendto(fd: c_int, _: *const c_void, _: usize, _: c_int, _: *const c_void, _: c_uint) -> isize { sock_fd(fd) }

// SAFETY: no pointers are followed or retained. The child ignores spawn attributes.
unsafe extern "C" fn dl_iterate_phdr(_: *const c_void, _: *mut c_void) -> c_int { 0 }
unsafe extern "C" fn dlclose(_: *mut c_void) -> c_int { 0 }
unsafe extern "C" fn posix_spawnattr_destroy(_: *mut c_void) -> c_int { 0 }
unsafe extern "C" fn posix_spawnattr_setflags(_: *mut c_void, _: i16) -> c_int { 0 }
unsafe extern "C" fn posix_spawnattr_setpgroup(_: *mut c_void, _: c_int) -> c_int { 0 }
unsafe extern "C" fn posix_spawnattr_setsigdefault(_: *mut c_void, _: *const c_void) -> c_int { 0 }

/// # Safety
/// The caller supplies writable storage for one native posix_spawnattr_t.
unsafe extern "C" fn posix_spawnattr_init(attr: *mut c_void) -> c_int {
    // Darwin uses an opaque pointer. LP64 glibc and musl use 8 bytes for
    // flags/pgrp, two 128-byte signal sets, 8 scheduling bytes and 64 reserved
    // bytes (including musl's function pointer). Never guess a foreign size.
    let size = if cfg!(target_os = "macos") {
        core::mem::size_of::<*mut c_void>()
    } else if cfg!(all(
        target_os = "linux",
        target_pointer_width = "64",
        any(target_arch = "x86_64", target_arch = "aarch64"),
        any(target_env = "gnu", target_env = "musl")
    )) {
        8 + 2 * 128 + 8 + 64
    } else {
        return c(|layer| Errno::NoSys.code(os(layer)));
    };
    if !valid_range(attr.cast::<u8>(), size) {
        return c(|layer| Errno::Inval.code(os(layer)));
    }
    // SAFETY: initialize the entire caller-owned object before reporting success.
    // The child models default attributes without allocating a native handle.
    unsafe { core::ptr::write_bytes(attr.cast::<u8>(), 0, size) };
    0
}

// SAFETY: end of enumeration leaves the output pointer untouched.
unsafe extern "C" fn sysdir_get_next_search_path_enumeration(_: c_uint, _: *mut c_char) -> c_uint {
    0
}

// SAFETY: no handles are created and both arguments are scalars.
unsafe extern "C" fn sysdir_start_search_path_enumeration(_: c_uint, _: c_uint) -> c_uint {
    0
}

// SAFETY: returns a constant without reading loader state.
unsafe extern "C" fn image_count() -> c_uint {
    0
}

// SAFETY: child ABI only. The refusal path requires no writable result storage.
unsafe extern "C" fn socketpair(domain: c_int, kind: c_int, protocol: c_int, _: *mut c_int) -> c_int {
    // SAFETY: socket creation is refused without touching the output pair.
    unsafe { c_socket(domain, kind, protocol) }
}

// SAFETY: the child never allocates address records and ignores the pointer.
unsafe extern "C" fn freeaddrinfo(_: *mut c_void) {}

// SAFETY: a scalar query for the synthetic child process group.
unsafe extern "C" fn getpgid(_: c_int) -> c_int {
    // SAFETY: pid0 has no preconditions and returns the one synthetic pid.
    unsafe { pid0() }
}

// SAFETY: child ABI only. No thread handle is dereferenced.
unsafe extern "C" fn pthread_detach(_: usize) -> c_int {
    c(|layer| Errno::Srch.code(os(layer)))
}

// SAFETY: child ABI only. Failure leaves the return slot untouched.
unsafe extern "C" fn pthread_join(thread: usize, _: *mut *mut c_void) -> c_int {
    // SAFETY: no thread handle can be live in the single-threaded child.
    unsafe { pthread_detach(thread) }
}

#[cfg(test)]
#[test]
fn direct_bindings_preserve_native_prototypes() {
    let target: unsafe extern "C" fn(*const c_char, Mode) -> c_int = chmod;
    assert_eq!(function_ptr("chmod"), Some(target as *const ()));
    let target: unsafe extern "C" fn(*const c_char, *const *const c_char, *const *const c_char) -> c_int = execve;
    assert_eq!(function_ptr("execve"), Some(target as *const ()));
    let target: unsafe extern "C" fn(c_int, *mut c_void, *mut c_uint) -> c_int = accept;
    assert_eq!(function_ptr("accept"), Some(target as *const ()));
    let target: unsafe extern "C" fn(c_int, *const c_void, usize, c_int) -> isize = send;
    assert_eq!(function_ptr("send"), Some(target as *const ()));
    let target: unsafe extern "C" fn(c_int, c_int, c_int, *mut c_int) -> c_int = socketpair;
    assert_eq!(function_ptr("socketpair"), Some(target as *const ()));
    let target: unsafe extern "C" fn(c_int) -> c_int = getpgid;
    assert_eq!(function_ptr("getpgid"), Some(target as *const ()));
    let target: unsafe extern "C" fn(usize) -> c_int = pthread_detach;
    assert_eq!(function_ptr("pthread_detach"), Some(target as *const ()));
    let target: unsafe extern "C" fn(usize, *mut *mut c_void) -> c_int = pthread_join;
    assert_eq!(function_ptr("pthread_join"), Some(target as *const ()));
    let target: unsafe extern "C" fn(*mut c_void, i16) -> c_int = posix_spawnattr_setflags;
    assert_eq!(function_ptr("posix_spawnattr_setflags"), Some(target as *const ()));
    let target: unsafe extern "C" fn(c_uint, c_uint) -> c_uint = sysdir_start_search_path_enumeration;
    assert_eq!(function_ptr("sysdir_start_search_path_enumeration"), Some(target as *const ()));
    let target: unsafe extern "C" fn(*mut c_void) = freeaddrinfo;
    assert_eq!(function_ptr("freeaddrinfo"), Some(target as *const ()));
}

table_fns! {
    "CCRandomGenerateBytes" => cc_random, "_NSGetArgc" => ns_argc, "_NSGetArgv" => ns_argv,
    "_NSGetEnviron" => ns_environ, "_NSGetExecutablePath" => ns_exe,
    "_dyld_get_image_header" => null_ptr1, "_dyld_get_image_name" => null_ptr1,
    "_dyld_get_image_vmaddr_slide" => zero_l1, "_dyld_image_count" => image_count,
    "_exit" => c_exit, "abort" => c_abort, "exit" => c_exit,
    "accept" => accept, "accept4" => accept4, "bind" => bind, "connect" => connect, "listen" => listen,
    "getpeername" => getpeername, "getsockname" => getsockname, "getsockopt" => getsockopt, "setsockopt" => setsockopt,
    "shutdown" => shutdown, "recv" => recv, "recvfrom" => recvfrom, "recvmsg" => recvmsg,
    "send" => send, "sendto" => sendto, "sendmsg" => sendmsg, "getpeereid" => getpeereid,
    "arc4random_buf" => arc4random_buf, "chdir" => c_chdir,
    "chmod" => chmod, "chown" => chown, "chroot" => chroot, "execve" => execve, "execvp" => execvp,
    "fchmod" => fchmod, "fchmodat" => fchmodat, "fchown" => fchown, "fork" => fork,
    "fsetattrlist" => fsetattrlist, "futimens" => futimens, "lchown" => lchown, "link" => link,
    "linkat" => linkat, "mkfifo" => mkfifo, "pause" => pause, "setattrlist" => setattrlist,
    "setgid" => setgid, "setgroups" => setgroups, "setpgid" => setpgid, "setsid" => setsid,
    "setuid" => setuid, "symlink" => symlink, "utimensat" => utimensat,
    "clock_getres" => clock_getres, "clock_gettime" => clock_gettime, "clock_nanosleep" => clock_nanosleep,
    "close" => c_close, "closedir" => closedir, "confstr" => confstr, "copyfile_state_alloc" => copyfile_state_alloc,
    "copyfile_state_free" => copyfile_state_free, "copyfile_state_get" => copyfile_state_get, "dirfd" => dirfd,
    "dl_iterate_phdr" => dl_iterate_phdr, "dlclose" => dlclose, "dlerror" => dlerror, "dlopen" => dlopen, "dlsym" => c_dlsym,
    "dup" => c_dup, "dup2" => c_dup2, "fclonefileat" => fclonefileat, "fcntl" => fcntl, "fcopyfile" => fcopyfile,
    "fdatasync" => fsync, "fsync" => fsync, "fdopendir" => fdopendir, "flock" => flock, "freeaddrinfo" => freeaddrinfo,
    "fstat" => c_fstat, "fstat64" => c_fstat, "fstatat" => fstatat, "fstatat64" => fstatat,
    "ftruncate" => ftruncate, "ftruncate64" => ftruncate, "getaddrinfo" => getaddrinfo, "getauxval" => getauxval,
    "getcwd" => getcwd, "getentropy" => getentropy, "getenv" => c_getenv, "getgid" => uid0, "getuid" => uid0,
    "gethostname" => gethostname, "getpgid" => getpgid, "getpid" => pid0, "getppid" => ppid0, "gettid" => pid0,
    "getpwuid_r" => getpwuid_r, "getrandom" => getrandom, "gettimeofday" => gettimeofday,
    "gnu_get_libc_version" => libc_version, "ioctl" => ioctl, "isatty" => isatty, "kill" => kill, "killpg" => kill,
    "lseek" => c_lseek, "lseek64" => c_lseek, "lstat" => c_stat, "lstat64" => c_stat, "stat" => c_stat, "stat64" => c_stat,
    "mach_absolute_time" => mach_absolute_time, "mach_timebase_info" => mach_timebase_info,
    "mach_wait_until" => mach_wait_until, "mkdir" => c_mkdir, "mkdirat" => mkdirat,
    "mmap" => c_mmap, "mmap64" => c_mmap, "mprotect" => c_mprotect, "nanosleep" => nanosleep,
    "open" => c_open, "open64" => c_open, "openat" => openat, "openat64" => openat, "opendir" => c_opendir,
    "pipe" => c_pipe, "pipe2" => c_pipe2, "poll" => c_poll,
    "posix_spawn" => posix_spawn, "posix_spawnp" => posix_spawn,
    "posix_spawn_file_actions_addchdir_np" => fa_chdir, "posix_spawn_file_actions_adddup2" => fa_dup2,
    "posix_spawn_file_actions_destroy" => fa_destroy, "posix_spawn_file_actions_init" => fa_init,
    "posix_spawnattr_destroy" => posix_spawnattr_destroy, "posix_spawnattr_init" => posix_spawnattr_init, "posix_spawnattr_setflags" => posix_spawnattr_setflags,
    "posix_spawnattr_setpgroup" => posix_spawnattr_setpgroup, "posix_spawnattr_setsigdefault" => posix_spawnattr_setsigdefault,
    "prctl" => prctl, "pread" => c_pread, "pread64" => c_pread, "preadv" => c_preadv, "preadv64" => c_preadv,
    "pthread_create" => pthread_create, "pthread_detach" => pthread_detach, "pthread_join" => pthread_join,
    "pthread_threadid_np" => threadid, "pwrite" => c_pwrite, "pwrite64" => c_pwrite, "pwritev" => c_pwritev,
    "pwritev64" => c_pwritev, "read" => c_read, "readv" => c_readv, "readdir" => c_readdir, "readdir64" => c_readdir,
    "readdir_r" => readdir_r, "readlink" => c_readlink, "realpath" => c_realpath, "realpath$DARWIN_EXTSN" => c_realpath,
    "rename" => c_rename, "renameat" => renameat, "renamex_np" => renamex_np, "rewinddir" => rewinddir,
    "rmdir" => c_rmdir, "unlink" => c_unlink, "unlinkat" => unlinkat,
    "sched_getaffinity" => sched_getaffinity, "sched_yield" => zero0, "setenv" => c_setenv, "unsetenv" => c_unsetenv,
    "sigaction" => sigaction, "sigaltstack" => sigaltstack, "signal" => signal,
    "socket" => c_socket, "socketpair" => socketpair, "statx" => statx, "syscall" => syscall,
    "sysconf" => sysconf, "sysctlbyname" => sysctlbyname,
    "sysdir_get_next_search_path_enumeration" => sysdir_get_next_search_path_enumeration, "sysdir_start_search_path_enumeration" => sysdir_start_search_path_enumeration,
    "waitid" => waitid, "waitpid" => waitpid, "write" => c_write, "writev" => c_writev,
}

// ---- small fixed answers ------------------------------------------------------------------

// SAFETY: constant scheduler result with no arguments.
unsafe extern "C" fn zero0() -> c_int {
    0
}
// SAFETY: ignores the image index and touches no loader state.
unsafe extern "C" fn zero_l1(_: c_uint) -> isize {
    0
}
// SAFETY: returns no borrowed image pointer for any index.
unsafe extern "C" fn null_ptr1(_: c_uint) -> *const c_void {
    core::ptr::null()
}
/// One process with a fixed number: no host's pid is ever seen (rule 25).
// SAFETY: returns a constant without accessing process state.
unsafe extern "C" fn pid0() -> c_int {
    2
}
// SAFETY: returns a constant without accessing parent state.
unsafe extern "C" fn ppid0() -> c_int {
    1
}
// SAFETY: returns a constant without accessing credentials.
unsafe extern "C" fn uid0() -> c_uint {
    1000
}
// SAFETY: caller provides one writable u64. The thread handle is ignored.
unsafe extern "C" fn threadid(_: usize, id: *mut u64) -> c_int {
    if !valid_range(id, 1) {
        return 22;
    }
    {
        // SAFETY: the caller supplies an aligned, writable thread identifier.
        unsafe { *id = 1 };
    }
    0
}
// SAFETY: the returned string is static, NUL-terminated and read-only.
unsafe extern "C" fn dlerror() -> *const c_char {
    c"dlopen is refused in a compile-time run (blaze-comptime-sys table.rs)".as_ptr()
}
// SAFETY: child ABI only. Refusal neither dereferences path nor opens a library.
unsafe extern "C" fn dlopen(path: *const c_char, _: c_int) -> *mut c_void {
    c(|layer| {
        let _ = path;
        let _ = ask(layer, |sys| sys.denied(b"dlopen", Errno::NoEnt));
        core::ptr::null_mut()
    })
}
// SAFETY: a non-null name must remain a readable, immutable C string throughout lookup.
unsafe extern "C" fn c_dlsym(_: *mut c_void, name: *const c_char) -> *mut c_void {
    if name.is_null() {
        return core::ptr::null_mut();
    }
    let (os, real) = c(|layer| (os(layer), layer.real));
    // SAFETY: the non-null name is NUL-terminated by the caller's contract.
    let text = unsafe { bytes(name) };
    let Ok(text) = core::str::from_utf8(text) else { return core::ptr::null_mut() };
    match binding_ptr(text, os) {
        Ok(Some(ptr)) => ptr,
        // SAFETY: the real loader, for a name the table admitted as the process's own.
        Ok(None) => unsafe { (real.dlsym)(real.default_handle, name) },
        // Not in the table: absent, as a weak lookup of a missing symbol is.
        Err(_) => core::ptr::null_mut(),
    }
}
// SAFETY: the returned version is a static, read-only C string.
unsafe extern "C" fn libc_version() -> *const c_char {
    c"2.39".as_ptr()
}
// SAFETY: child ABI only. The layer checks the descriptor before use.
unsafe extern "C" fn isatty(fd: c_int) -> c_int {
    c(|layer| {
        set_errno(layer, if layer.sys.is_open(Fd(fd)) { Errno::NotTy } else { Errno::BadF });
        0
    })
}

// ---- ends -------------------------------------------------------------------------------------

// SAFETY: only called to terminate the installed child. The transport never returns.
unsafe extern "C" fn c_exit(code: c_int) -> ! {
    c(|layer| {
        if let Err(fault) = layer.sys.exit(code) {
            layer.transport.get().fault(ChildFault::Sys(fault));
        }
        // `pump` sends the `Exit` and, at `Ended`, calls `Transport::end`, which does not return.
        if let Err(fault) = pump(layer) {
            layer.transport.get().fault(fault);
        }
        layer.transport.get().end(code);
    });
    // `c` is generic over its value and `!` cannot be one on stable inference: the closure
    // above ends the process on every path.
    unreachable!("blaze-comptime-sys: Transport::end returned")
}
// SAFETY: child termination has the same preconditions as c_exit.
unsafe extern "C" fn c_abort() -> ! {
    // SAFETY: as c_exit.
    unsafe { c_exit(134) }
}

// ---- descriptors --------------------------------------------------------------------------

// SAFETY: a non-null path must remain a readable, immutable C string for this call.
unsafe extern "C" fn c_open(path: *const c_char, flags: c_int, _args: ...) -> c_int {
    // SAFETY: openat shares the path contract and never consumes a mode argument.
    unsafe { openat(c(|layer| consts(os(layer)).at_fdcwd), path, flags) }
}
/// The mode (a fourth, variadic argument) is not read: a file in the output root has none the
/// run can see, and on macOS arm64 it is on the stack, which a fixed signature does not reach.
///
/// # Safety
/// A non-null path must remain a readable, immutable C string for this call.
unsafe extern "C" fn openat(at: c_int, path: *const c_char, flags: c_int, _args: ...) -> c_int {
    if path.is_null() {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.open(at, path, flags));
        answer(as_int(layer, ret), layer)
    })
}
// SAFETY: child ABI only. The virtual descriptor table validates fd.
unsafe extern "C" fn c_close(fd: c_int) -> c_int {
    c(|layer| answer(layer.sys.close(Fd(fd)).map(|()| 0), layer))
}
#[repr(C)]
struct IoVec {
    base: *mut c_void,
    len: usize,
}

fn buffer_range(buf: *const c_void, len: usize) -> Result<(), Errno> {
    if len > isize::MAX.cast_unsigned() {
        return Err(Errno::Inval);
    }
    if len != 0 && !valid_range(buf.cast::<u8>(), len) {
        return Err(Errno::Inval);
    }
    Ok(())
}

/// Check every entry before any side effect, rejecting output into descriptor storage.
///
/// # Safety
/// If count and the array range pass the checks below, iov must designate count
/// initialized records in one allocation, readable and immutable for all of 'a.
/// The pointed-to buffers are checked numerically only and never accessed here.
unsafe fn vectors<'a>(iov: *const IoVec, count: c_int, output: bool) -> Result<(&'a [IoVec], usize), Errno> {
    if count == 0 {
        return Ok((&[], 0));
    }
    let Ok(count) = usize::try_from(count) else { return Err(Errno::Inval) };
    if count > 1024 || !valid_range(iov, count) {
        return Err(Errno::Inval);
    }
    // SAFETY: caller supplies count initialized records, range and alignment checked above.
    let entries = unsafe { core::slice::from_raw_parts(iov, count) };
    let end = iov.addr() + core::mem::size_of_val(entries);
    let mut total = 0usize;
    for one in entries {
        buffer_range(one.base, one.len)?;
        if one.len > isize::MAX.cast_unsigned() - total {
            return Err(Errno::Inval);
        }
        total += one.len;
        let start = one.base.addr();
        if output && one.len != 0 && start < end && start + one.len > iov.addr() {
            return Err(Errno::Inval);
        }
    }
    Ok((entries, total))
}

fn position(at: Option<i64>) -> Result<Option<u64>, Errno> {
    match at {
        Some(offset) if offset < 0 => Err(Errno::Inval),
        Some(offset) => Ok(Some(offset.cast_unsigned())),
        None => Ok(None),
    }
}

fn byte_count(n: usize) -> Result<i64, Errno> {
    match i64::try_from(n) {
        Ok(n) => Ok(n),
        Err(_) => Err(Errno::FBig),
    }
}

/// Copy the initialized prefix only, without forming a reference to uninitialized storage.
///
/// # Safety
/// The records must satisfy vectors for this call. Each nonempty destination must
/// be writable in one allocation, disjoint from sys and the descriptor records.
unsafe fn read_many(sys: &mut Sys<'_>, fd: Fd, iov: *const IoVec, count: c_int, at: Option<i64>) -> Result<i64, Errno> {
    let place = position(at)?;
    // SAFETY: the caller supplies the records, including a local record for scalar read.
    let (entries, len) = unsafe { vectors(iov, count, true)? };
    if len == 0 {
        return sys.read(fd, &mut [], place).and_then(byte_count);
    }
    let mut total = 0i64;
    for one in entries {
        if one.len == 0 {
            continue;
        }
        let offset = place.map(|start| start + total.cast_unsigned());
        let result = sys.read_into(fd, one.len, offset, |start, bytes| {
            // SAFETY: read_into emits only subranges of one.len. No &[u8] to the
            // destination survives a copy, so successive outputs may overlap.
            unsafe { core::ptr::copy(bytes.as_ptr(), one.base.cast::<u8>().add(start), bytes.len()) };
        });
        match result {
            Ok(n) => {
                total += byte_count(n)?;
                if n < one.len {
                    break;
                }
            }
            Err(errno) if total == 0 => return Err(errno),
            Err(_) => break,
        }
    }
    Ok(total)
}

// SAFETY: for nonzero len, provide len writable bytes in one allocation outside the layer.
unsafe extern "C" fn c_read(fd: c_int, buf: *mut c_void, len: usize) -> isize {
    // SAFETY: caller supplies writable output.
    c(|layer| answer(unsafe { read_many(&mut layer.sys, Fd(fd), &IoVec { base: buf, len }, 1, None) }, layer))
}
// SAFETY: same writable buffer contract as c_read. The offset never addresses memory.
unsafe extern "C" fn c_pread(fd: c_int, buf: *mut c_void, len: usize, at: i64) -> isize {
    // SAFETY: as c_read.
    c(|layer| answer(unsafe { read_many(&mut layer.sys, Fd(fd), &IoVec { base: buf, len }, 1, Some(at)) }, layer))
}
// SAFETY: provide count initialized, immutable records with writable ranges as in read_many.
unsafe extern "C" fn c_readv(fd: c_int, iov: *const IoVec, count: c_int) -> isize {
    // SAFETY: caller supplies count records with writable buffers.
    c(|layer| answer(unsafe { read_many(&mut layer.sys, Fd(fd), iov, count, None) }, layer))
}
// SAFETY: same record and buffer contract as c_readv, independent of file offset.
unsafe extern "C" fn c_preadv(fd: c_int, iov: *const IoVec, count: c_int, at: i64) -> isize {
    // SAFETY: as c_readv.
    c(|layer| answer(unsafe { read_many(&mut layer.sys, Fd(fd), iov, count, Some(at)) }, layer))
}

/// # Safety
/// The records must satisfy vectors for this call. Each nonempty input must be
/// initialized, readable and immutable in one allocation throughout the write,
/// disjoint from mutable layer storage (including the gather buffer).
unsafe fn write_many(layer: &mut Layer, fd: Fd, iov: *const IoVec, count: c_int, at: Option<i64>) -> Result<i64, Errno> {
    let place = position(at)?;
    // SAFETY: the caller supplies the records, including a local record for scalar write.
    let (entries, len) = unsafe { vectors(iov, count, false)? };
    let bytes = if len == 0 {
        &[][..]
    } else if let [one] = entries {
        // SAFETY: vectors validated the nonempty range and the caller supplies initialized bytes.
        unsafe { core::slice::from_raw_parts(one.base.cast::<u8>(), one.len) }
    } else {
        if byte_count(len)?.cast_unsigned() > layer.sys.limits().most_held {
            return Err(Errno::FBig);
        }
        layer.buffers.0.gather.clear();
        with alloc = layer.buffers.1 {
            for one in entries {
                if one.len != 0 {
                    // SAFETY: as for one record above.
                    let bytes = unsafe { core::slice::from_raw_parts(one.base.cast::<u8>(), one.len) };
                    layer.buffers.0.gather.extend_from_slice(bytes);
                }
            }
        }
        &layer.buffers.0.gather[..]
    };
    let start = layer.sys.write(fd, bytes, place);
    let ret = started(layer, start);
    as_int(layer, ret)
}

// SAFETY: nonempty input must meet write_many's initialized, immutable range contract.
unsafe extern "C" fn c_write(fd: c_int, buf: *const c_void, len: usize) -> isize {
    // SAFETY: caller supplies initialized input.
    c(|layer| answer(unsafe { write_many(layer, Fd(fd), &IoVec { base: buf.cast_mut(), len }, 1, None) }, layer))
}
// SAFETY: same initialized buffer contract as c_write, independent of file offset.
unsafe extern "C" fn c_pwrite(fd: c_int, buf: *const c_void, len: usize, at: i64) -> isize {
    // SAFETY: as c_write.
    c(|layer| answer(unsafe { write_many(layer, Fd(fd), &IoVec { base: buf.cast_mut(), len }, 1, Some(at)) }, layer))
}
// SAFETY: provide count initialized, immutable records with inputs as in write_many.
unsafe extern "C" fn c_writev(fd: c_int, iov: *const IoVec, count: c_int) -> isize {
    // SAFETY: caller supplies count records with initialized input.
    c(|layer| answer(unsafe { write_many(layer, Fd(fd), iov, count, None) }, layer))
}
// SAFETY: same record and buffer contract as c_writev, independent of file offset.
unsafe extern "C" fn c_pwritev(fd: c_int, iov: *const IoVec, count: c_int, at: i64) -> isize {
    // SAFETY: as c_writev.
    c(|layer| answer(unsafe { write_many(layer, Fd(fd), iov, count, Some(at)) }, layer))
}
#[cfg(test)]
mod descriptor_tests {
    use super::*;

    #[test]
    fn variadic_targets_and_iovec_match_c() {
        let _: unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int = c_open;
        let _: unsafe extern "C" fn(c_int, *const c_char, c_int, ...) -> c_int = openat;
        let _: unsafe extern "C" fn(c_int, u64, ...) -> c_int = ioctl;
        assert_eq!(core::mem::size_of::<IoVec>(), 16);
        assert_eq!(core::mem::offset_of!(IoVec, len), 8);
    }

    #[test]
    fn vectors_validate_every_range_before_copying() {
        let null = core::ptr::null_mut();
        let zero = IoVec { base: null, len: 0 };
        let bad = IoVec { base: null, len: 1 };
        let mut alias = IoVec { base: null, len: 1 };
        alias.base = core::ptr::addr_of_mut!(alias).cast();
        let huge = [IoVec { base: core::ptr::without_provenance_mut(1), len: isize::MAX.cast_unsigned() },
                    IoVec { base: core::ptr::without_provenance_mut(1), len: 1 }];
        // SAFETY: vectors only reads the supplied records. Invalid array ranges
        // are rejected before dereference and no data buffer is accessed.
        unsafe {
            assert!(vectors(core::ptr::null(), 0, true).is_ok());
            assert!(vectors(core::ptr::null(), 1, false).is_err());
            assert!(vectors(&zero, -1, true).is_err());
            assert!(vectors(&zero, 1025, true).is_err());
            assert!(vectors(&zero, 1, true).is_ok());
            assert!(vectors(&bad, 1, false).is_err());
            assert!(vectors(&alias, 1, true).is_err());
            assert!(vectors(huge.as_ptr(), 2, false).is_err());
        }
        assert!(buffer_range(null, 0).is_ok());
        assert!(buffer_range(null, 1).is_err());
        assert!(buffer_range(core::ptr::without_provenance(usize::MAX), 2).is_err());
    }

    #[test]
    fn positional_reads_reject_negative_offsets_and_initialize_only_the_prefix() {
        let (mut sys, fd) = crate::tests::open_for_child_read();
        let mut out = [core::mem::MaybeUninit::<u8>::uninit(); 12];
        out[11].write(99);
        let record = IoVec { base: out.as_mut_ptr().cast(), len: out.len() };
        // SAFETY: record points at writable storage and the successful read
        // initializes the first eleven bytes. The last byte was set above.
        unsafe {
            assert_eq!(read_many(&mut sys, fd, &record, 1, Some(-1)), Err(Errno::Inval));
            assert_eq!(read_many(&mut sys, fd, &record, 1, None), Ok(11));
            assert_eq!(&out.map(|byte| byte.assume_init()), b"alpha bytesc");
        }
    }
}

// SAFETY: child ABI only. The virtual file offset is never used as a pointer.
unsafe extern "C" fn c_lseek(fd: c_int, by: i64, whence: c_int) -> i64 {
    c(|layer| match layer.sys.lseek(Fd(fd), by, whence) {
        Ok(at) => at.cast_signed(),
        Err(errno) => {
            set_errno(layer, errno);
            -1
        }
    })
}
// SAFETY: child ABI only. The virtual descriptor table checks the source.
unsafe extern "C" fn c_dup(fd: c_int) -> c_int {
    c(|layer| answer(layer.sys.dup(Fd(fd), 0).map(|fd| i64::from(fd.0)), layer))
}
// SAFETY: child ABI only. Both descriptors are virtual table indices.
unsafe extern "C" fn c_dup2(fd: c_int, to: c_int) -> c_int {
    c(|layer| answer(layer.sys.dup2(Fd(fd), Fd(to)).map(|fd| i64::from(fd.0)), layer))
}
// SAFETY: child ABI only. Checks a virtual descriptor without taking a host lock.
unsafe extern "C" fn flock(fd: c_int, _: c_int) -> c_int {
    // One process: every lock is free.
    c(|layer| answer(if layer.sys.is_open(Fd(fd)) { Ok(0) } else { Err(Errno::BadF) }, layer))
}
// SAFETY: child ABI only. Checks a virtual descriptor without accessing host storage.
unsafe extern "C" fn fsync(fd: c_int) -> c_int {
    // Each write crossed when made: nothing is held back to sync.
    c(|layer| answer(if layer.sys.is_open(Fd(fd)) { Ok(0) } else { Err(Errno::BadF) }, layer))
}
// SAFETY: child ABI only. The length is a file size and describes no caller memory.
unsafe extern "C" fn ftruncate(fd: c_int, len: i64) -> c_int {
    c(|layer| {
        if len < 0 {
            return answer(Err(Errno::Inval), layer);
        }
        let ret = ask(layer, |sys| sys.ftruncate(Fd(fd), len.cast_unsigned()));
        answer(as_int(layer, ret), layer)
    })
}

/// `fcntl`: variadic, because its third argument is on the stack on macOS arm64.
///
/// # Safety
/// Supply a promoted int for F_DUPFD, F_DUPFD_CLOEXEC and F_SETFL, or a
/// writable MAXPATHLEN char pointer for Darwin F_GETPATH.
unsafe extern "C" fn fcntl(fd: c_int, cmd: c_int, mut args: ...) -> c_int {
    c(|layer| {
        let os = os(layer);
        let result = match cmd {
            _ if cmd == 0 || cmd == consts(os).f_dupfd_cloexec => {
                // SAFETY: F_DUPFD and F_DUPFD_CLOEXEC both require a promoted int.
                let minimum = unsafe { args.next_arg::<c_int>() };
                layer.sys.dup(Fd(fd), minimum).map(|fd| i64::from(fd.0))
            }
            // All descriptors are local to the child. F_SETFL changes the
            // open description, so aliases see the same append policy.
            1 => Ok(1),
            2 => Ok(0),
            3 => layer.sys.status_flags(Fd(fd)).map(i64::from),
            4 => {
                // SAFETY: F_SETFL requires a promoted int.
                let flags = unsafe { args.next_arg::<c_int>() };
                layer.sys.set_status_flags(Fd(fd), flags).map(|()| 0)
            }
            51 if os == Os::Mac => Ok(0),
            // F_GETPATH (50, macOS): the path the descriptor was opened by, into a
            // `MAXPATHLEN` (1024) buffer.
            50 if os == Os::Mac => {
                // SAFETY: Darwin F_GETPATH requires a char pointer as its third argument.
                let buf = unsafe { args.next_arg::<*mut c_char>() };
                match layer.sys.path_of(Fd(fd)) {
                    Ok(path) if path.len() < 1024 => {
                        if !valid_range(buf, path.len() + 1) {
                            return answer(Err(Errno::Inval), layer);
                        }
                        // SAFETY: a MAXPATHLEN buffer, as F_GETPATH's contract says.
                        unsafe {
                            core::ptr::copy(path.as_ptr(), buf.cast::<u8>(), path.len());
                            *buf.add(path.len()) = 0;
                        }
                        Ok(0)
                    }
                    Ok(_) => Err(Errno::NameTooLong),
                    Err(errno) => Err(errno),
                }
            }
            _ => Err(Errno::Inval),
        };
        answer(if layer.sys.is_open(Fd(fd)) { result } else { Err(Errno::BadF) }, layer)
    })
}

/// # Safety
/// Use the native ioctl ABI. No variadic argument is fetched, even for unknown requests.
unsafe extern "C" fn ioctl(fd: c_int, request: u64, _args: ...) -> c_int {
    c(|layer| {
        let fioclex = if os(layer) == Os::Mac { 0x2000_6601 } else { 0x5451 };
        let result = if !layer.sys.is_open(Fd(fd)) {
            Err(Errno::BadF)
        } else if request == fioclex {
            Ok(0)
        } else {
            // TIOCGWINSZ and the rest: nothing here is a terminal.
            Err(Errno::NotTy)
        };
        answer(result, layer)
    })
}

// ---- lookups -------------------------------------------------------------------------------

/// # Safety
/// `st` must point to an exclusively writable, aligned stat for `os` and this CPU.
unsafe fn write_stat(os: Os, st: *mut u8, out: StatOut) -> Result<(), Errno> {
    let words = match os {
        Os::Mac => 18,
        Os::Linux => if cfg!(target_arch = "x86_64") { 18 } else { 16 },
    };
    if !valid_range(st.cast::<u64>(), words) {
        return Err(Errno::Inval);
    }
    let Ok(size) = i64::try_from(out.len) else { return Err(Errno::FBig) };
    let mode: u16 = match out.kind {
        Kind::File => 0o100_444,
        Kind::Dir => 0o040_555,
        Kind::Char => 0o020_666,
        Kind::Fifo => 0o010_600,
    };
    let blocks = out.len.div_ceil(512).cast_signed();
    // SAFETY: the native stat has 144 bytes on Darwin and Linux x86-64, 128 on Linux
    // arm64. All field stores fit the zeroed extent (last end 116 and 72 respectively).
    unsafe {
        match os {
            Os::Mac => {
                core::ptr::write_bytes(st, 0, 144);
                st.add(4).cast::<u16>().write_unaligned(mode);
                st.add(6).cast::<u16>().write_unaligned(1);
                st.add(8).cast::<u64>().write_unaligned(out.ino);
                st.add(16).cast::<u32>().write_unaligned(1000);
                st.add(20).cast::<u32>().write_unaligned(1000);
                st.add(96).cast::<i64>().write_unaligned(size);
                st.add(104).cast::<i64>().write_unaligned(blocks);
                st.add(112).cast::<i32>().write_unaligned(4096);
            }
            Os::Linux => {
                core::ptr::write_bytes(st, 0, words * 8);
                st.add(8).cast::<u64>().write_unaligned(out.ino);
                if cfg!(target_arch = "x86_64") {
                    st.add(16).cast::<u64>().write_unaligned(1);
                    st.add(24).cast::<u32>().write_unaligned(u32::from(mode));
                    st.add(28).cast::<u32>().write_unaligned(1000);
                    st.add(32).cast::<u32>().write_unaligned(1000);
                    st.add(56).cast::<i64>().write_unaligned(4096);
                } else {
                    st.add(16).cast::<u32>().write_unaligned(u32::from(mode));
                    st.add(20).cast::<u32>().write_unaligned(1);
                    st.add(24).cast::<u32>().write_unaligned(1000);
                    st.add(28).cast::<u32>().write_unaligned(1000);
                    st.add(56).cast::<i32>().write_unaligned(4096);
                }
                st.add(48).cast::<i64>().write_unaligned(size);
                st.add(64).cast::<i64>().write_unaligned(blocks);
            }
        }
    }
    Ok(())
}

/// # Safety
/// Supply an exclusively writable native struct stat at `st`.
unsafe extern "C" fn c_fstat(fd: c_int, st: *mut c_void) -> c_int {
    c(|layer| {
        // SAFETY: fstat supplies the caller's writable struct stat.
        answer(layer.sys.fstat(Fd(fd)).and_then(|stat| unsafe {
            write_stat(os(layer), st.cast(), stat).map(|()| 0)
        }), layer)
    })
}
/// # Safety
/// Supply a live NUL-terminated path and a separate writable native stat.
unsafe extern "C" fn c_stat(path: *const c_char, st: *mut c_void) -> c_int {
    // SAFETY: stat and fstatat have identical path and output requirements.
    unsafe { fstatat(c(|layer| consts(os(layer)).at_fdcwd), path, st, 0) }
}
const LINUX_AT_EMPTY_PATH: c_int = 0x1000;

/// # Safety
/// A non-null path must remain a readable C string throughout lookup. Supply a
/// separate exclusively writable native struct stat.
unsafe extern "C" fn fstatat(at: c_int, path: *const c_char, st: *mut c_void, flags: c_int) -> c_int {
    c(|layer| {
        let os = os(layer);
        let allowed = match os {
            Os::Mac => 0x20 | 0x800, // AT_SYMLINK_NOFOLLOW, AT_SYMLINK_NOFOLLOW_ANY
            Os::Linux => 0x100 | 0x800 | LINUX_AT_EMPTY_PATH, // NOFOLLOW, NO_AUTOMOUNT
        };
        let empty = os == Os::Linux && flags & LINUX_AT_EMPTY_PATH != 0;
        if flags & !allowed != 0 || (path.is_null() && !empty) {
            return answer(Err(Errno::Inval), layer);
        }
        // SAFETY: only the non-null branch reads the caller's terminated path.
        let path = if path.is_null() { &[][..] } else { unsafe { bytes(path) } };
        let stat = if empty && path.is_empty() && at != consts(os).at_fdcwd {
            layer.sys.fstat(Fd(at))
        } else {
            let lookup = if empty && path.is_empty() { &b"."[..] } else { path };
            match ask(layer, |sys| sys.stat(at, lookup)) {
                Ok(Ret::Stat(stat)) => Ok(stat),
                Ok(Ret::Env(_) | Ret::Int(_) | Ret::Nanos(_) | Ret::Scratch | Ret::State) => Err(Errno::Io),
                Err(errno) => Err(errno),
            }
        };
        // SAFETY: fstatat supplies the caller's writable struct stat.
        answer(stat.and_then(|stat| unsafe { write_stat(os, st.cast(), stat).map(|()| 0) }), layer)
    })
}
/// `statx`: `ENOSYS`, as a kernel before 4.11 answers; std then calls `fstatat64`.
///
/// # Safety
/// Use the statx ABI. The unsupported call never touches either pointer.
unsafe extern "C" fn statx(_: c_int, _: *const c_char, _: c_int, _: c_uint, _: *mut c_void) -> c_int {
    c(|layer| answer(Err(Errno::NoSys), layer))
}
/// # Safety
/// Keep the NUL-terminated path readable and unchanged through the call.
unsafe extern "C" fn c_chdir(path: *const c_char) -> c_int {
    if path.is_null() {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: the caller keeps this non-null path readable through its NUL for the call.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.chdir(path));
        answer(as_int(layer, ret), layer)
    })
}
/// # Safety
/// A non-null buffer must grant exclusive writes to `size` bytes outside Sys storage.
unsafe extern "C" fn getcwd(buf: *mut c_char, size: usize) -> *mut c_char {
    c(|layer| {
        let cwd = layer.sys.cwd();
        if cwd.is_empty() {
            set_errno(layer, Errno::NoEnt);
            return core::ptr::null_mut();
        }
        if !valid_range(buf, size) || cwd.len() >= size {
            set_errno(layer, Errno::Range);
            return core::ptr::null_mut();
        }
        // SAFETY: cwd is separate Sys storage and the length check leaves room for NUL.
        unsafe {
            core::ptr::copy_nonoverlapping(cwd.as_ptr(), buf.cast::<u8>(), cwd.len());
            *buf.add(cwd.len()) = 0;
        }
        buf
    })
}
/// # Safety
/// Keep the path readable through its NUL. Sys has no links and never returns link bytes.
unsafe extern "C" fn c_readlink(path: *const c_char, _: *mut c_char, _: usize) -> isize {
    if path.is_null() {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: the caller keeps this non-null path readable through its NUL for the call.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let at = consts(os(layer)).at_fdcwd;
        let ret = ask(layer, |sys| sys.readlink(at, path));
        answer(as_int(layer, ret), layer)
    })
}
fn path_capacity(os: Os) -> usize {
    match os {
        Os::Mac => 1024,
        Os::Linux => 4096,
    }
}

/// # Safety
/// A non-null destination must be a writable PATH_MAX buffer disjoint from `path`.
/// With a null destination the caller owns the result and releases it with C `free`.
unsafe fn realpath_output(os: Os, path: &[u8], resolved: *mut c_char) -> Result<*mut c_char, Errno> {
    let capacity = path_capacity(os);
    if path.len() >= capacity {
        return Err(Errno::NameTooLong);
    }
    let out = if resolved.is_null() {
        // Both malloc and free are How::Own. The layer allocator cannot transfer
        // a buffer to the C caller because it need not be compatible with free.
        // SAFETY: C malloc takes size_t and returns a nullable void pointer.
        unsafe extern "C" {
            fn malloc(size: usize) -> *mut c_void;
        }
        // SAFETY: the PATH_MAX bound leaves room for the terminator.
        let ptr = unsafe { malloc(path.len() + 1) }.cast::<c_char>();
        if ptr.is_null() {
            return Err(Errno::NoMem);
        }
        ptr
    } else {
        if !valid_range(resolved, capacity) {
            return Err(Errno::Inval);
        }
        resolved
    };
    // SAFETY: either a fresh allocation or the caller's disjoint buffer, both
    // writable for the path and its trailing NUL.
    unsafe {
        core::ptr::copy_nonoverlapping(path.as_ptr(), out.cast::<u8>(), path.len());
        *out.add(path.len()) = 0;
    }
    Ok(out)
}

/// # Safety
/// Supply a readable C string and either NULL or a separate writable PATH_MAX buffer.
/// Release an allocated result with C free.
unsafe extern "C" fn c_realpath(path: *const c_char, resolved: *mut c_char) -> *mut c_char {
    if path.is_null() {
        return c(|layer| {
            set_errno(layer, Errno::Inval);
            core::ptr::null_mut()
        });
    }
    // SAFETY: the caller keeps this non-null path readable through its NUL for the call.
    let path = unsafe { bytes(path) };
    c(|layer| match ask(layer, |sys| sys.realpath(path)) {
        Ok(Ret::Int(_) | Ret::Stat(_) | Ret::Nanos(_) | Ret::Env(_) | Ret::State) => {
            layer.transport.get().fault(ChildFault::WrongAnswer { want: "Scratch" })
        }
        Ok(Ret::Scratch) => {
            // SAFETY: realpath accepts NULL or a caller buffer separate from Sys scratch.
            match unsafe { realpath_output(os(layer), layer.sys.scratch(), resolved) } {
                Ok(ptr) => ptr,
                Err(errno) => {
                    set_errno(layer, errno);
                    core::ptr::null_mut()
                }
            }
        }
        Err(errno) => {
            set_errno(layer, errno);
            core::ptr::null_mut()
        }
    })
}

#[cfg(test)]
#[test]
fn realpath_returns_c_owned_or_caller_storage() {
    // SAFETY: C free takes the pointer returned by malloc and returns void.
    unsafe extern "C" {
        fn free(ptr: *mut c_void);
    }
    for os in [Os::Mac, Os::Linux] {
        let mut path = *b"/pkg/file";
        // SAFETY: NULL requests fresh C storage.
        let owned = unsafe { realpath_output(os, &path, core::ptr::null_mut()) }.unwrap();
        path.fill(b'x');
        // SAFETY: the returned NUL-terminated allocation remains ours until free.
        unsafe {
            assert_eq!(CStr::from_ptr(owned).to_bytes(), b"/pkg/file");
            free(owned.cast());
        }

        let mut buf = [c_char::from_ne_bytes([1]); 4096];
        let capacity = path_capacity(os);
        let full = [b'x'; 4096];
        let ptr = buf.as_mut_ptr();
        // SAFETY: buf holds PATH_MAX bytes for either system and is disjoint from full.
        unsafe {
            assert_eq!(realpath_output(os, &full[..capacity - 1], ptr), Ok(ptr));
            assert_eq!(buf[capacity - 2], c_char::from_ne_bytes([b'x']));
            assert_eq!(buf[capacity - 1], 0);
            assert_eq!(realpath_output(os, &full[..capacity], ptr), Err(Errno::NameTooLong));
        }
    }
}

/// A `DIR *` is the descriptor plus one: never dereferenced by a caller (it is opaque).
fn dir_ptr(fd: i64) -> Result<*mut c_void, Errno> {
    let Ok(index) = usize::try_from(fd) else { return Err(Errno::BadF) };
    Ok(core::ptr::without_provenance_mut(index.checked_add(1).ok_or(Errno::BadF)?))
}
fn dir_fd(dir: *mut c_void) -> Fd {
    Fd(i32::try_from(dir.addr().wrapping_sub(1)).unwrap_or(-1))
}

/// # Safety
/// Supply a live NUL-terminated path. Treat the returned stream as an opaque child handle.
unsafe extern "C" fn c_opendir(path: *const c_char) -> *mut c_void {
    if path.is_null() {
        return c(|layer| {
            set_errno(layer, Errno::Inval);
            core::ptr::null_mut()
        });
    }
    // SAFETY: the caller keeps this non-null path readable through its NUL for the call.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.opendir(path));
        dir_answer(layer, ret)
    })
}
/// # Safety
/// Transfer the descriptor to the stream on success. Never dereference the returned token.
unsafe extern "C" fn fdopendir(fd: c_int) -> *mut c_void {
    c(|layer| {
        let ret = ask(layer, |sys| sys.fdopendir(Fd(fd)));
        dir_answer(layer, ret)
    })
}
/// A directory stream from an `opendir`/`fdopendir` answer, or NULL with `errno`.
fn dir_answer(layer: &mut Layer, ret: Result<Ret, Errno>) -> *mut c_void {
    match as_int(layer, ret).and_then(dir_ptr) {
        Ok(dir) => dir,
        Err(errno) => {
            set_errno(layer, errno);
            core::ptr::null_mut()
        }
    }
}
/// # Safety
/// Consume a live child stream and stop using its borrowed directory entries.
unsafe extern "C" fn closedir(dir: *mut c_void) -> c_int {
    c(|layer| answer(layer.sys.close(dir_fd(dir)).map(|()| 0), layer))
}
/// # Safety
/// Pass a live child stream. Its descriptor remains owned by the stream.
unsafe extern "C" fn dirfd(dir: *mut c_void) -> c_int {
    dir_fd(dir).0
}
/// # Safety
/// Pass a live child stream. Only its numeric descriptor is used.
unsafe extern "C" fn rewinddir(dir: *mut c_void) {
    c(|layer| {
        if let Err(errno) = layer.sys.rewinddir(dir_fd(dir)) {
            set_errno(layer, errno);
        }
    })
}

// readdir_r callers may provide only NAME_MAX + 1 bytes after the header
// on both systems, even though Darwin's full d_name field has 1024 bytes.
const READDIR_R_NAME_BYTES: usize = 255 + 1;

/// Lays `entry` out as this system's `struct dirent` at `to` (macOS: 1048 bytes, the name at
/// 21; Linux `dirent64`: 280 bytes, the name at 19); `d_type` is `DT_UNKNOWN`.
///
/// # Safety
/// Supply aligned, exclusively writable space for the header and `name_bytes` bytes
/// including NUL, disjoint from the borrowed name.
unsafe fn write_dirent(os: Os, to: *mut u8, name_bytes: usize, entry: DirEnt<'_>) -> Result<(), Errno> {
    let name = entry.name.strip_suffix(&[0]).ok_or(Errno::Io)?;
    let (offset, field_bytes): (usize, usize) = match os {
        Os::Mac => (21, 1024),
        Os::Linux => (19, 256),
    };
    if entry.name.len() > field_bytes {
        return Err(Errno::NameTooLong);
    }
    if entry.name.len() > name_bytes {
        return Err(Errno::Range);
    }
    if name.is_empty() || name.contains(&0) {
        return Err(Errno::Io);
    }
    let next = entry.at.checked_add(1).ok_or(Errno::FBig)?;
    let used = offset + entry.name.len();
    // A caller may copy exactly d_reclen bytes. Keep the usual alignment when
    // it fits, but readdir_r need not provide the trailing struct padding.
    let aligned = used.next_multiple_of(8);
    let record_len = if aligned - offset <= name_bytes { aligned } else { used };
    if !to.cast::<u64>().is_aligned() || !valid_range(to, record_len) {
        return Err(Errno::Inval);
    }
    let Ok(reclen) = u16::try_from(record_len) else { return Err(Errno::Range) };
    let Ok(namlen) = u16::try_from(name.len()) else { return Err(Errno::NameTooLong) };
    // SAFETY: every field store fits the aligned header. Both the terminated name
    // and any padding advertised by d_reclen fit in the caller's name_bytes.
    unsafe {
        to.cast::<u64>().write(entry.ino);
        to.add(8).cast::<u64>().write(next);
        to.add(16).cast::<u16>().write(reclen);
        match os {
            Os::Mac => {
                to.add(18).cast::<u16>().write(namlen);
                to.add(20).write(0);
            }
            Os::Linux => to.add(18).write(0),
        }
        core::ptr::copy_nonoverlapping(entry.name.as_ptr(), to.add(offset), entry.name.len());
        core::ptr::write_bytes(to.add(used), 0, record_len - used);
    }
    Ok(())
}

fn entry_buffer(dirents: &mut Vec<Vec<u64>>, fd: usize) -> *mut u8 using alloc: Alloc<'_> {
    while dirents.len() <= fd {
        dirents.push(Vec::new());
    }
    let slot = &mut dirents[fd];
    slot.resize(131, 0);
    slot.as_mut_ptr().cast()
}

/// # Safety
/// Pass a live child stream. The result is read-only and expires on the next
/// read or close of that stream, or when the child layer is released.
unsafe extern "C" fn c_readdir(dir: *mut c_void) -> *mut c_void {
    c(|layer| {
        let os = os(layer);
        let fd = dir_fd(dir);
        let Ok(index) = usize::try_from(fd.0) else {
            set_errno(layer, Errno::BadF);
            return core::ptr::null_mut();
        };
        let result = match layer.sys.readdir(fd) {
            Ok(Some(entry)) => {
                let to = with alloc = layer.buffers.1 {
                    entry_buffer(&mut layer.buffers.0.dirents, index)
                };
                // SAFETY: entry_buffer holds 1048 aligned bytes for this descriptor.
                unsafe { write_dirent(os, to, 1048 - 21, entry) }.map(|()| to.cast())
            }
            Ok(None) => return core::ptr::null_mut(),
            Err(errno) => Err(errno),
        };
        match result {
            Ok(entry) => entry,
            Err(errno) => {
                set_errno(layer, errno);
                core::ptr::null_mut()
            }
        }
    })
}
/// # Safety
/// Supply a live stream and disjoint writable outputs for one pointer and an
/// aligned native dirent header followed by NAME_MAX + 1 bytes.
unsafe extern "C" fn readdir_r(dir: *mut c_void, entry: *mut c_void, result: *mut *mut c_void) -> c_int {
    c(|layer| {
        let os = os(layer);
        if !valid_range(result, 1) || !valid_range(entry.cast::<u64>(), 1) {
            return Errno::Inval.code(os);
        }
        // SAFETY: result is the caller's writable output, NULL at EOF and on error.
        unsafe { result.write(core::ptr::null_mut()) };
        match layer.sys.readdir(dir_fd(dir)) {
            Ok(Some(found)) => {
                // SAFETY: readdir_r supplies the header and NAME_MAX + 1 bytes.
                if let Err(errno) = unsafe { write_dirent(os, entry.cast(), READDIR_R_NAME_BYTES, found) } {
                    return errno.code(os);
                }
                // SAFETY: result is still exclusive and entry now holds a complete record.
                unsafe { result.write(entry) };
                0
            }
            Ok(None) => 0,
            Err(errno) => errno.code(os),
        }
    })
}

#[cfg(target_os = "macos")]
pub(crate) type Mode = u16;
#[cfg(not(target_os = "macos"))]
pub(crate) type Mode = c_uint;

#[cfg(test)]
mod layout_tests {
    use super::*;

    #[test]
    fn stat_extent_and_signed_size() {
        for (os, words, size, blocks) in [(Os::Linux, if cfg!(target_arch = "x86_64") { 18 } else { 16 }, 6, 8), (Os::Mac, 18, 12, 13)] {
            let mut data = [u64::MAX; 19];
            let stat = StatOut { kind: Kind::File, len: 513, ino: 17 };
            // SAFETY: data holds either stat plus a sentinel.
            unsafe { write_stat(os, data.as_mut_ptr().cast(), stat) }.unwrap();
            assert_eq!((data[1], data[size], data[blocks], data[words]), (17, 513, 2, u64::MAX));
            let huge = StatOut { len: u64::MAX, ..stat };
            // SAFETY: the same aligned data array still holds either complete stat.
            assert_eq!(unsafe { write_stat(os, data.as_mut_ptr().cast(), huge) }, Err(Errno::FBig));
            assert_eq!(data[size], 513);
        }
        assert_eq!(path_capacity(Os::Mac), 1024);
        assert_eq!(path_capacity(Os::Linux), 4096);
    }

    #[test]
    fn dirent_names_are_terminated_and_never_truncated() {
        let mut data = [u64::MAX; 132];
        let mut name = [b'a'; 257];
        name[256] = 0;
        let entry = DirEnt { name: &name, ino: 23, at: 4 };
        let to = data.as_mut_ptr().cast::<u8>();
        // SAFETY: data holds the larger platform's struct dirent and a sentinel.
        unsafe {
            assert_eq!(write_dirent(Os::Linux, to, 1024, entry), Err(Errno::NameTooLong));
            assert_eq!(write_dirent(Os::Mac, to, 1024, entry), Ok(()));
            assert_eq!(to.add(18).cast::<u16>().read(), 256);
            assert_eq!(to.add(21 + 256).read(), 0);
            assert_eq!(write_dirent(Os::Linux, to, 1024, DirEnt { name: b"abc\0", ..entry }), Ok(()));
            assert_eq!(to.add(19).read(), b'a');
            assert_eq!(to.add(22).read(), 0);
            assert_eq!(to.add(16).cast::<u16>().read(), 24);
            assert_eq!(to.add(23).read(), 0);
            assert_eq!(to.add(24).read(), b'a');
        }
        assert_eq!((data[0], data[1], data[131]), (23, 5, u64::MAX));
    }

    #[test]
    fn readdir_r_respects_the_caller_name_limit() {
        for (os, offset, errno) in [(Os::Mac, 21, Errno::Range), (Os::Linux, 19, Errno::NameTooLong)] {
            let mut data = [u64::MAX; 35];
            let mut name = [b'a'; 257];
            name[256] = 0;
            let entry = DirEnt { name: &name, ino: 23, at: 4 };
            let to = data.as_mut_ptr().cast::<u8>();
            // SAFETY: 280 aligned bytes cover either header, NAME_MAX + 1 and a sentinel.
            unsafe {
                assert_eq!(write_dirent(os, to, READDIR_R_NAME_BYTES, entry), Err(errno));
                assert_eq!(data, [u64::MAX; 35]);
                let fits = DirEnt { name: &name[1..], ..entry };
                assert_eq!(write_dirent(os, to, READDIR_R_NAME_BYTES, fits), Ok(()));
                assert_eq!(usize::from(to.add(16).cast::<u16>().read()), offset + 256);
                assert_eq!(to.add(offset + 255).read(), 0);
                assert_eq!(to.add(offset + 256).read(), 0xff);
            }
        }
    }

    #[test]
    fn directory_answers_survive_reads_on_other_streams() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut slots = Vec::new();
        with alloc = alloc {
            let first = entry_buffer(&mut slots, 1);
            // SAFETY: independent inner allocations remain live as the outer vector grows.
            unsafe {
                first.write(7);
                entry_buffer(&mut slots, 32).write(8);
                assert_eq!(first.read(), 7);
            }
        }
        slots.drop_with_alloc_elems(alloc);
    }

    #[test]
    fn remove_requires_the_requested_kind() {
        assert_eq!(remove_kind(Kind::File, true), Err(Errno::NotDir));
        assert_eq!(remove_kind(Kind::Dir, false), Err(Errno::IsDir));
        assert_eq!(remove_kind(Kind::File, false), Ok(()));
        assert_eq!(remove_kind(Kind::Dir, true), Ok(()));
    }

    #[test]
    fn copy_state_checks_selector_and_handle_before_storing() {
        let slots = [Some(43), None, Some(12)];
        let mut result = 0u64;
        let to = core::ptr::addr_of_mut!(result).cast();
        // SAFETY: to is a writable off_t. Handles are opaque integers.
        unsafe {
            assert_eq!(copy_count(&slots, core::ptr::without_provenance_mut(1), 1, to), Err(Errno::Inval));
            assert_eq!(copy_count(&slots, core::ptr::without_provenance_mut(2), 8, to), Err(Errno::Inval));
            assert_eq!(result, 0);
            assert_eq!(copy_count(&slots, core::ptr::without_provenance_mut(3), 8, to), Ok(0));
            assert_eq!(result, 12);
        }
    }
}

/// # Safety
/// Keep the path readable and NUL-terminated for the call.
unsafe extern "C" fn c_mkdir(path: *const c_char, mode: Mode) -> c_int {
    // SAFETY: mkdirat borrows exactly the same input path.
    unsafe { mkdirat(c(|layer| consts(os(layer)).at_fdcwd), path, mode) }
}
/// # Safety
/// Keep the path readable and NUL-terminated for the call.
unsafe extern "C" fn mkdirat(at: c_int, path: *const c_char, _: Mode) -> c_int {
    if path.is_null() {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: the caller keeps this non-null path readable through its NUL for the call.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.create_dir(at, path));
        answer(as_int(layer, ret), layer)
    })
}
/// # Safety
/// Supply a readable, NUL-terminated file path for the call.
unsafe extern "C" fn c_unlink(path: *const c_char) -> c_int {
    // SAFETY: unlinkat borrows the same C string without retaining it.
    unsafe { unlinkat(c(|layer| consts(os(layer)).at_fdcwd), path, 0) }
}
/// # Safety
/// Supply a readable, NUL-terminated directory path for the call.
unsafe extern "C" fn c_rmdir(path: *const c_char) -> c_int {
    // SAFETY: the directory flag does not change the path requirements.
    unsafe { unlinkat(c(|layer| consts(os(layer)).at_fdcwd), path, c(|layer| consts(os(layer)).at_removedir)) }
}
fn remove_kind(kind: Kind, directory: bool) -> Result<(), Errno> {
    match (kind, directory) {
        (Kind::Dir, false) => Err(Errno::IsDir),
        (Kind::File | Kind::Fifo | Kind::Char, true) => Err(Errno::NotDir),
        (Kind::Dir, true) | (Kind::File | Kind::Fifo | Kind::Char, false) => Ok(()),
    }
}

/// The wire has only one Remove operation. Check the kind before mutating
/// the child's single-writer output tree.
///
/// # Safety
/// Keep the NUL-terminated path readable and unchanged across both operations.
unsafe extern "C" fn unlinkat(at: c_int, path: *const c_char, flags: c_int) -> c_int {
    if path.is_null() {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: the caller keeps this non-null path readable through its NUL for the call.
    let path = unsafe { bytes(path) };
    c(|layer| {
        if flags & !consts(os(layer)).at_removedir != 0 {
            return answer(Err(Errno::Inval), layer);
        }
        match ask(layer, |sys| sys.stat(at, path)) {
            Ok(Ret::Stat(stat)) => {
                if let Err(errno) = remove_kind(stat.kind, flags != 0) {
                    return answer(Err(errno), layer);
                }
            }
            Ok(Ret::Env(_) | Ret::Int(_) | Ret::Nanos(_) | Ret::Scratch | Ret::State) => {
                return answer(Err(Errno::Io), layer);
            }
            Err(errno) => return answer(Err(errno), layer),
        }
        let ret = ask(layer, |sys| sys.remove(at, path));
        answer(as_int(layer, ret), layer)
    })
}
/// # Safety
/// Both paths must remain readable C strings throughout the call.
unsafe extern "C" fn c_rename(from: *const c_char, to: *const c_char) -> c_int {
    let at = c(|layer| consts(os(layer)).at_fdcwd);
    // SAFETY: renameat borrows the two caller-provided paths for this call only.
    unsafe { renameat(at, from, at, to) }
}
/// # Safety
/// Both paths must remain readable C strings throughout the call.
unsafe extern "C" fn renamex_np(from: *const c_char, to: *const c_char, flags: c_uint) -> c_int {
    // The wire has no atomic exclusive/swap rename. Never silently overwrite.
    if flags != 0 {
        return c(|layer| answer(Err(Errno::NotSup), layer));
    }
    // SAFETY: the plain rename case forwards both live paths unchanged.
    unsafe { c_rename(from, to) }
}
/// # Safety
/// Both paths must remain readable C strings throughout the call.
unsafe extern "C" fn renameat(from_at: c_int, from: *const c_char, to_at: c_int, to: *const c_char) -> c_int {
    if from.is_null() || to.is_null() {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: both C strings stay live and immutable through the rename request.
    let (from, to) = unsafe { (bytes(from), bytes(to)) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.rename(from_at, from, to_at, to));
        answer(as_int(layer, ret), layer)
    })
}

/// `fclonefileat`: `ENOTSUP`, as on a volume that cannot clone; std then calls `fcopyfile`.
///
/// # Safety
/// Use the native fclonefileat ABI. The refusal never reads the path.
unsafe extern "C" fn fclonefileat(_: c_int, _: c_int, _: *const c_char, _: c_uint) -> c_int {
    c(|layer| answer(Err(Errno::NotSup), layer))
}
/// Handles are one-based slot numbers, never dereferenced.
fn copy_slot(copies: &[Option<u64>], state: *mut c_void) -> Result<usize, Errno> {
    let index = state.addr().checked_sub(1).ok_or(Errno::Inval)?;
    match copies.get(index) {
        Some(Some(_)) => Ok(index),
        Some(None) | None => Err(Errno::Inval),
    }
}

/// # Safety
/// Treat the returned token as opaque and release it only with copyfile_state_free.
unsafe extern "C" fn copyfile_state_alloc() -> *mut c_void {
    c(|layer| {
        let alloc = layer.buffers.1;
        let buffers = &mut layer.buffers.0;
        let index = match buffers.free_copies.pop() {
            Some(index) => {
                buffers.copies[index] = Some(0);
                index
            }
            None => {
                let index = buffers.copies.len();
                with alloc = alloc { buffers.copies.push(Some(0)); }
                index
            }
        };
        core::ptr::without_provenance_mut(index + 1)
    })
}

/// # Safety
/// Consume one live child copy-state token. Its slot may immediately be reused.
unsafe extern "C" fn copyfile_state_free(state: *mut c_void) -> c_int {
    c(|layer| {
        let alloc = layer.buffers.1;
        let buffers = &mut layer.buffers.0;
        let result = copy_slot(&buffers.copies, state).map(|index| {
            buffers.copies[index] = None;
            with alloc = alloc { buffers.free_copies.push(index); }
            0
        });
        answer(result, layer)
    })
}

/// Only COPYFILE_STATE_COPIED has an off_t destination. Other selectors can
/// supply smaller buffers and cannot be treated as an eight-byte output.
///
/// # Safety
/// For COPYFILE_STATE_COPIED, supply an exclusively writable native off_t at `to`.
unsafe fn copy_count(copies: &[Option<u64>], state: *mut c_void, flag: c_uint, to: *mut c_void) -> Result<i64, Errno> {
    if flag != 8 || !valid_range(to.cast::<u64>(), 1) {
        return Err(Errno::Inval);
    }
    let index = copy_slot(copies, state)?;
    let count = copies[index].ok_or(Errno::Inval)?;
    // SAFETY: the selector specifies a writable off_t.
    unsafe { to.cast::<u64>().write(count) };
    Ok(0)
}

/// # Safety
/// Supply a live child token and writable storage for the selected field (off_t for COPIED).
unsafe extern "C" fn copyfile_state_get(state: *mut c_void, flag: c_uint, to: *mut c_void) -> c_int {
    // SAFETY: the C caller supplies the output for this selector.
    c(|layer| answer(unsafe { copy_count(&layer.buffers.0.copies, state, flag, to) }, layer))
}
/// `fcopyfile(from, to, state, flags)`: the source's held bytes written to the target, one
/// `WriteFile`.
///
/// # Safety
/// Pass NULL or a live child copy-state token. Only its checked slot index is used.
unsafe extern "C" fn fcopyfile(from: c_int, to: c_int, state: *mut c_void, _: c_uint) -> c_int {
    c(|layer| {
        let slot = if state.is_null() {
            None
        } else {
            match copy_slot(&layer.buffers.0.copies, state) {
                Ok(index) => Some(index),
                Err(errno) => return answer(Err(errno), layer),
            }
        };
        let len = match layer.sys.fstat(Fd(from)) {
            Ok(stat) => match isize::try_from(stat.len) {
                Ok(len) => len.cast_unsigned(),
                Err(_) => return answer(Err(Errno::FBig), layer),
            },
            Err(errno) => return answer(Err(errno), layer),
        };
        layer.buffers.0.gather.clear();
        with alloc = layer.buffers.1 { layer.buffers.0.gather.resize(len, 0); }
        let read = layer.sys.read(Fd(from), &mut layer.buffers.0.gather, Some(0));
        let ret = match read {
            Ok(n) => {
                layer.buffers.0.gather.truncate(n);
                let started_write = layer.sys.write(Fd(to), &layer.buffers.0.gather, Some(0));
                let ret = started(layer, started_write);
                as_int(layer, ret)
            }
            Err(errno) => Err(errno),
        };
        if let (Ok(n), Some(index)) = (ret, slot) {
            layer.buffers.0.copies[index] = Some(n.cast_unsigned());
        }
        answer(ret.map(|_| 0), layer)
    })
}

// ---- the environment, arguments, the program's own path ---------------------------------

/// # Safety
/// Supply a readable NUL-terminated name. The borrowed result must not be
/// modified or used after environment mutation or layer teardown.
unsafe extern "C" fn c_getenv(name: *const c_char) -> *const c_char {
    if name.is_null() {
        return core::ptr::null();
    }
    // SAFETY: a C string.
    let name = unsafe { bytes(name) };
    // NULL means "unset" and nothing else: a host that does not answer, an answer of another
    // kind or an index with no variable ends the run (as `Fault::EnvFull` does).
    c(|layer| match ask(layer, |sys| sys.getenv(name)) {
        Ok(Ret::Env(Some(at))) => match layer.sys.env_value(at) {
            Some(value) => value.as_ptr().cast(),
            None => layer.transport.get().fault(ChildFault::AnswerMissing { what: "getenv variable at its index" }),
        },
        Ok(Ret::Env(None)) => core::ptr::null(),
        Ok(_) => layer.transport.get().fault(ChildFault::WrongAnswer { want: "Env" }),
        Err(_) => layer.transport.get().fault(ChildFault::Unanswerable { name: "getenv" }),
    })
}
/// # Safety
/// Both non-null inputs must be readable through their first NUL until copied.
unsafe extern "C" fn c_setenv(name: *const c_char, value: *const c_char, overwrite: c_int) -> c_int {
    if value.is_null() {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: the caller supplies NUL-terminated strings.
    unsafe { change_env(name, Some(value), overwrite != 0) }
}
/// # Safety
/// A non-null name must be readable through its first NUL until copied.
unsafe extern "C" fn c_unsetenv(name: *const c_char) -> c_int {
    // SAFETY: the caller supplies a NUL-terminated name.
    unsafe { change_env(name, None, true) }
}

/// # Safety
/// Non-null inputs must satisfy `bytes` through the initial copies. They
/// may alias the old entry, whose storage the update can release.
unsafe fn change_env(name: *const c_char, value: Option<*const c_char>, overwrite: bool) -> c_int {
    c(|layer| {
        if name.is_null() {
            return answer(Err(Errno::Inval), layer);
        }
        // Both inputs may point into the very entry being replaced. Copy before
        // touching the overlay or invalidating an already published environ.
        let alloc = layer.buffers.1;
        let buffers = &mut layer.buffers.0;
        buffers.words.clear();
        buffers.envp.clear();
        with alloc = alloc {
            // SAFETY: C string inputs remain valid until the mutation below.
            buffers.words.extend_from_slice(unsafe { bytes(name) });
            if let Some(p) = value {
                // SAFETY: the old environment is still live and unmodified.
                buffers.envp.extend_from_slice(unsafe { bytes(p) });
            }
        }
        if !overwrite && layer.sys.env_needs_host_check(&buffers.words) {
            let start = layer.sys.getenv(&buffers.words);
            if let Err(errno) = started(layer, start) {
                return answer(Err(errno), layer);
            }
        }
        let buffers = &layer.buffers.0;
        let result = layer.sys.setenv(&buffers.words, value.map(|_| &buffers.envp[..]), overwrite);
        if result.is_ok() && !buffers.environ.is_empty() {
            build_environ(layer);
        }
        answer(result.map(|()| 0), layer)
    })
}
// SAFETY: owner-thread access only. Keep the count initialized between calls.
unsafe extern "C" fn ns_argc() -> *mut c_int {
    c(|_| LAYER.argc.get())
}
// SAFETY: owner-thread access only. The pointer array expires at teardown.
unsafe extern "C" fn ns_argv() -> *mut *const *const c_char {
    // The cell holding `argv`, which lives as long as the layer.
    c(|_| LAYER.argv.get())
}
// SAFETY: owner-thread access only. Reload after mutation and never retain
// the array or its strings across an environment update or teardown.
unsafe extern "C" fn ns_environ() -> *mut *const *const c_char {
    c(|layer| {
        build_environ(layer);
        LAYER.environ.get()
    })
}
/// The program's path as the run sees it: one fixed spelling, never the host's.
///
/// # Safety
/// Supply a writable size word. For a non-null buffer it must hold the available
/// capacity in bytes, and the buffer must be writable up to that capacity.
unsafe extern "C" fn ns_exe(buf: *mut c_char, size: *mut u32) -> c_int {
    const EXE: &[u8] = b"/comptime/program\0";
    if !valid_range(size, 1) {
        return -1;
    }
    let Ok(required) = u32::try_from(EXE.len()) else { return -1 };
    // SAFETY: the checked size word is output-only for a null probe. Otherwise
    // the caller supplies the capacity, and the copy includes the trailing NUL.
    unsafe {
        if !valid_range(buf, EXE.len()) || *size < required {
            *size = required;
            return -1;
        }
        core::ptr::copy_nonoverlapping(EXE.as_ptr(), buf.cast::<u8>(), EXE.len());
    }
    0
}
/// # Safety
/// Supply a writable buffer of `len` bytes, separate from child state.
unsafe extern "C" fn gethostname(buf: *mut c_char, len: usize) -> c_int {
    const NAME: &[u8] = b"blaze\0";
    c(|layer| {
        if !valid_range(buf, len) {
            return answer(Err(Errno::Inval), layer);
        }
        if len < NAME.len() {
            return answer(Err(Errno::NameTooLong), layer);
        }
        // SAFETY: the caller's writable range fits NAME including its NUL
        // and cannot overlap the read-only literal.
        unsafe { core::ptr::copy_nonoverlapping(NAME.as_ptr(), buf.cast::<u8>(), NAME.len()) };
        0
    })
}
/// No account database: found nothing (std's `home_dir` then reads `HOME`, a recorded
/// variable).
///
/// # Safety
/// Supply a writable result pointer slot. The record and string buffer are ignored.
unsafe extern "C" fn getpwuid_r(_: c_uint, _: *mut c_void, _: *mut c_char, _: usize, result: *mut *mut c_void) -> c_int {
    if !valid_range(result, 1) {
        return 22; // EINVAL on both targets.
    }
    // SAFETY: the caller's out pointer.
    unsafe { *result = core::ptr::null_mut() };
    0
}
/// # Safety
/// Call with the child layer installed. No buffer is accessed on this error path.
unsafe extern "C" fn confstr(_: c_int, _: *mut c_char, _: usize) -> usize {
    // `_CS_DARWIN_USER_TEMP_DIR` and the rest: none; std's `temp_dir` then reads `TMPDIR`.
    c(|layer| {
        set_errno(layer, Errno::Inval);
        0
    })
}

// ---- time and chance ------------------------------------------------------------------------

#[repr(C)]
struct Timespec {
    sec: i64,
    nsec: i64,
}

fn nanos(layer: &mut Layer, id: c_int) -> Result<u64, Errno> {
    match ask(layer, |sys| sys.clock(id))? {
        Ret::Nanos(ns) => Ok(ns),
        Ret::Int(_) | Ret::Stat(_) | Ret::Env(_) | Ret::Scratch | Ret::State => {
            layer.transport.get().fault(ChildFault::WrongAnswer { want: "Nanos" })
        },
    }
}

/// # Safety
/// Supply writable storage for one target timespec (two 64-bit words).
unsafe extern "C" fn clock_gettime(id: c_int, ts: *mut Timespec) -> c_int {
    if !valid_range(ts, 1) {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    c(|layer| match nanos(layer, id) {
        Ok(ns) => {
            // SAFETY: the caller's timespec.
            unsafe { ts.write(Timespec { sec: (ns / 1_000_000_000).cast_signed(), nsec: (ns % 1_000_000_000).cast_signed() }) };
            0
        }
        Err(errno) => answer(Err(errno), layer),
    })
}
/// # Safety
/// A non-null `ts` must be writable for one target timespec.
unsafe extern "C" fn clock_getres(id: c_int, ts: *mut Timespec) -> c_int {
    let system = c(|layer| os(layer));
    let k = consts(system);
    let valid_id = id == k.clock_realtime || (system == Os::Linux && id == 5) || k.clocks_monotonic.contains(&id);
    if !valid_id || (!ts.is_null() && !valid_range(ts, 1)) {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    if !ts.is_null() {
        // SAFETY: the caller's timespec.
        unsafe { ts.write(Timespec { sec: 0, nsec: 1 }) };
    }
    0
}
/// # Safety
/// Non-null outputs must be independent writable objects of the target ABI:
/// a 16-byte timeval and a timezone of two C ints.
unsafe extern "C" fn gettimeofday(tv: *mut c_void, tz: *mut c_void) -> c_int {
    if !tz.is_null() {
        if !valid_range(tz.cast::<i32>(), 2) {
            return c(|layer| answer(Err(Errno::Inval), layer));
        }
        // SAFETY: caller provided timezone (minutes west and DST), report UTC.
        unsafe { tz.cast::<i32>().write_bytes(0, 2) };
    }
    if tv.is_null() {
        return 0;
    }
    if !valid_range(tv.cast::<u8>(), 16) {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    c(|layer| {
        let realtime = consts(os(layer)).clock_realtime;
        match nanos(layer, realtime) {
            Ok(ns) => {
                let elapsed = core::time::Duration::from_nanos(ns);
                let sec = elapsed.as_secs().cast_signed();
                let usec = elapsed.subsec_micros().cast_signed();
                // SAFETY: the caller's timeval: `tv_usec` is an i32 on macOS, an i64 on Linux.
                unsafe {
                    tv.cast::<i64>().write_unaligned(sec);
                    match os(layer) {
                        Os::Mac => tv.cast::<u8>().add(8).cast::<i32>().write_unaligned(usec),
                        Os::Linux => tv.cast::<u8>().add(8).cast::<i64>().write_unaligned(i64::from(usec)),
                    }
                }
                0
            }
            Err(errno) => answer(Err(errno), layer),
        }
    })
}
/// # Safety
/// Call in the installed child outside any active layer call. No pointer arguments.
unsafe extern "C" fn mach_absolute_time() -> u64 {
    // `mach_absolute_time` has no failure value (0 would be a time): an unanswered clock ends
    // the run, as `arc4random_buf` does.
    c(|layer| match nanos(layer, 6) {
        Ok(ns) => ns,
        Err(_) => layer.transport.get().fault(ChildFault::Unanswerable { name: "mach_absolute_time" }),
    })
}
/// # Safety
/// A non-null output must hold two consecutive writable u32 fields.
unsafe extern "C" fn mach_timebase_info(info: *mut u32) -> c_int {
    if !valid_range(info, 2) {
        return 4; // KERN_INVALID_ARGUMENT
    }
    // SAFETY: the caller's `mach_timebase_info_data_t` (numer, denom).
    unsafe {
        info.write(1);
        info.add(1).write(1);
    }
    0
}
/// # Safety
/// Call in the installed child outside any active layer call. The deadline is scalar.
unsafe extern "C" fn mach_wait_until(deadline: u64) -> c_int {
    // KERN_SUCCESS 0; a wait the host did not perform is KERN_FAILURE (5), never success.
    c(|layer| match ask(layer, |sys| sys.wait_until(deadline)) {
        Ok(_) => 0,
        Err(_) => 5,
    })
}
impl Timespec {
    fn nanos(self) -> Result<u64, Errno> {
        if self.sec < 0 || !(0..1_000_000_000).contains(&self.nsec) {
            return Err(Errno::Inval);
        }
        self.sec.cast_unsigned().checked_mul(1_000_000_000)
            .and_then(|ns| ns.checked_add(self.nsec.cast_unsigned()))
            .ok_or(Errno::Inval)
    }
}

/// # Safety
/// Supply a readable, initialized timespec. The remainder pointer is ignored.
unsafe extern "C" fn nanosleep(req: *const Timespec, _: *mut Timespec) -> c_int {
    c(|layer| {
        if !valid_range(req, 1) {
            return answer(Err(Errno::Inval), layer);
        }
        // SAFETY: caller supplies a timespec. This layer never interrupts a sleep,
        // so the optional remaining-time output is never written.
        let ns = match unsafe { req.read() }.nanos() {
            Ok(ns) => ns,
            Err(errno) => return answer(Err(errno), layer),
        };
        let ret = ask(layer, |sys| sys.sleep(ns));
        answer(as_int(layer, ret), layer)
    })
}

fn sleep_on(layer: &mut Layer, id: c_int, absolute: bool, ts: Timespec) -> Result<(), Errno> {
    let ns = ts.nanos()?;
    let k = consts(os(layer));
    if id != k.clock_realtime && !k.clocks_monotonic.contains(&id) {
        return Err(Errno::Inval);
    }
    let delay = if absolute { ns.saturating_sub(nanos(layer, id)?) } else { ns };
    if delay != 0 {
        ask(layer, |sys| sys.sleep(delay))?;
    }
    Ok(())
}

/// # Safety
/// Supply a readable, initialized timespec. The remainder pointer is ignored.
unsafe extern "C" fn clock_nanosleep(id: c_int, flags: c_int, req: *const Timespec, _: *mut Timespec) -> c_int {
    c(|layer| {
        if !valid_range(req, 1) || !matches!(flags, 0 | 1) {
            return Errno::Inval.code(os(layer));
        }
        // SAFETY: caller supplies a timespec. TIMER_ABSTIME uses the requested clock.
        match sleep_on(layer, id, flags == 1, unsafe { req.read() }) {
            Ok(()) => 0,
            Err(errno) => errno.code(os(layer)),
        }
    })
}

/// The wire limit applies to each reply. A single C buffer can span many replies.
/// Errors include the initialized prefix so getrandom can return a short count.
fn random_chunks(len: usize, most: u32, mut fill: impl FnMut(usize, u32) -> Result<(), Errno>) -> Result<(), (usize, Errno)> {
    if most == 0 && len != 0 {
        return Err((0, Errno::FBig));
    }
    let Ok(limit) = usize::try_from(most) else { return Err((0, Errno::FBig)) };
    let mut offset = 0;
    while offset < len {
        let size = (len - offset).min(limit);
        let Ok(chunk) = u32::try_from(size) else { return Err((offset, Errno::FBig)) };
        fill(offset, chunk).map_err(|errno| (offset, errno))?;
        offset += size;
    }
    Ok(())
}

/// # Safety
/// A nonempty output must remain writable for `len` bytes in one allocation,
/// disjoint from the layer and its scratch storage across all host callbacks.
unsafe fn random_into(layer: &mut Layer, buf: *mut c_void, len: usize) -> Result<(), (usize, Errno)> {
    buffer_range(buf, len).map_err(|errno| (0usize, errno))?;
    random_chunks(len, layer.sys.most_random(), |offset, size| {
        ask(layer, |sys| sys.random(size))?;
        let got = layer.sys.scratch();
        if u32::try_from(got.len()) != Ok(size) {
            return Err(Errno::Io);
        }
        // SAFETY: offset + size <= len, scratch contains exactly size bytes,
        // and the caller keeps the destination separate from that shared slice.
        unsafe { core::ptr::copy(got.as_ptr(), buf.cast::<u8>().add(offset), got.len()) };
        Ok(())
    })
}

#[cfg(test)]
#[test]
fn random_chunks_cover_the_buffer_and_stop_on_failure() {
    let mut calls = [(0, 0); 3];
    let mut count = 0;
    let result = random_chunks(7, 3, |offset, size| {
        calls[count] = (offset, size);
        count += 1;
        Ok(())
    });
    assert_eq!(result, Ok(()));
    assert_eq!(calls, [(0, 3), (3, 3), (6, 1)]);
    assert_eq!(random_chunks(0, 0, |_, _| panic!()), Ok(()));
    assert_eq!(random_chunks(1, 0, |_, _| panic!()), Err((0, Errno::FBig)));
    assert_eq!(random_chunks(7, 3, |offset, _| {
        assert!(offset <= 3);
        if offset == 3 { Err(Errno::Inval) } else { Ok(()) }
    }), Err((3, Errno::Inval)));
}

/// # Safety
/// Keep `len` output bytes writable in one allocation separate from child state.
unsafe extern "C" fn getentropy(buf: *mut c_void, len: usize) -> c_int {
    c(|layer| answer(if len > 256 {
        Err(Errno::Io)
    } else {
        // SAFETY: forward the caller's writable range unchanged for all chunks.
        unsafe { random_into(layer, buf, len) }.map(|()| 0).map_err(|(_, errno)| errno)
    }, layer))
}
/// # Safety
/// Keep `len` output bytes writable in one allocation separate from child state.
unsafe extern "C" fn getrandom(buf: *mut c_void, len: usize, flags: c_uint) -> isize {
    // Linux permits NONBLOCK (1), RANDOM (2) and INSECURE (4), but not
    // RANDOM and INSECURE together.
    if flags & !7 != 0 || flags & 6 == 6 {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: getrandom supplies the output buffer.
    c(|layer| answer(match unsafe { random_into(layer, buf, len) } {
        Ok(()) => byte_count(len),
        Err((0, errno)) => Err(errno),
        Err((written, _)) => byte_count(written),
    }, layer))
}
/// # Safety
/// Keep `len` output bytes writable in one allocation separate from child state.
unsafe extern "C" fn arc4random_buf(buf: *mut c_void, len: usize) {
    c(|layer| {
        // SAFETY: arc4random_buf supplies the output buffer.
        if unsafe { random_into(layer, buf, len) }.is_err() {
            // `arc4random_buf` cannot fail: a host that will not answer ends the run.
            layer.transport.get().fault(ChildFault::Unanswerable { name: "arc4random_buf" });
        }
    })
}
/// # Safety
/// Keep `len` output bytes writable in one allocation separate from child state.
unsafe extern "C" fn cc_random(buf: *mut c_void, len: usize) -> c_int {
    // kCCSuccess 0; kCCRNGFailure -4307.
    // SAFETY: CCRandomGenerateBytes supplies the output buffer.
    c(|layer| if unsafe { random_into(layer, buf, len) }.is_ok() { 0 } else { -4307 })
}

// ---- spawned commands ---------------------------------------------------------------------

/// # Safety
/// Supply one writable array of two C ints, separate from child state.
unsafe extern "C" fn c_pipe(fds: *mut c_int) -> c_int {
    if !valid_range(fds, 2) {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    c(|layer| match layer.sys.pipe() {
        Ok((read, write)) => {
            // SAFETY: the caller's two ints.
            unsafe {
                fds.write(read.0);
                fds.add(1).write(write.0);
            }
            0
        }
        Err(errno) => answer(Err(errno), layer),
    })
}
/// # Safety
/// Supply one writable array of two C ints as for `c_pipe`.
unsafe extern "C" fn c_pipe2(fds: *mut c_int, flags: c_int) -> c_int {
    // Linux O_CLOEXEC and O_NONBLOCK. No packet or notification pipes.
    if flags & !(0x80000 | 0x800) != 0 {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    // SAFETY: as c_pipe.
    unsafe { c_pipe(fds) }
}

#[repr(C)]
struct PollFd {
    fd: c_int,
    events: i16,
    revents: i16,
}

#[cfg(target_os = "linux")]
pub(crate) type Nfds = usize;
#[cfg(not(target_os = "linux"))]
pub(crate) type Nfds = u32;

fn poll_count(fds: *mut PollFd, count: Nfds) -> Result<usize, Errno> {
    #[cfg(target_os = "linux")]
    let len = count;
    #[cfg(not(target_os = "linux"))]
    let Ok(len) = usize::try_from(count) else { return Err(Errno::Inval) };
    if c_int::try_from(len).is_err() || (len != 0 && !valid_range(fds, len)) {
        return Err(Errno::Inval);
    }
    Ok(len)
}

/// # Safety
/// For nonzero count supply a single array of that many pollfds, separate
/// from child state, with readable initialized descriptors, readable events
/// for nonnegative descriptors and writable (possibly uninitialized) revents.
unsafe extern "C" fn c_poll(fds: *mut PollFd, count: Nfds, timeout: c_int) -> c_int {
    c(|layer| {
        let len = match poll_count(fds, count) {
            Ok(len) => len,
            Err(errno) => return answer(Err(errno), layer),
        };
        let mut ready = 0;
        for i in 0..len {
            // SAFETY: poll_count checked alignment and extent for the caller's
            // array. Read events only for active descriptors and write revents
            // without ever loading or borrowing the partially initialized record.
            unsafe {
                let one = fds.add(i);
                let fd = (*one).fd;
                let events = if fd < 0 { 0 } else { layer.sys.poll_one(Fd(fd), (*one).events) };
                (*one).revents = events;
                ready += c_int::from(events != 0);
            }
        }
        if ready > 0 || timeout == 0 {
            return ready;
        }
        if timeout < 0 {
            // Nothing will ever be ready: one thread, no outside writer.
            layer.transport.get().fault(ChildFault::Sys(Fault::Deadlock));
        }
        // A timeout that elapsed is `0`; a sleep the host did not perform is the call's error.
        match ask(layer, |sys| sys.sleep(u64::from(timeout.cast_unsigned()).saturating_mul(1_000_000))) {
            Ok(_) => 0,
            Err(errno) => answer(Err(errno), layer),
        }
    })
}

/// A file actions object holds the layer's handle plus one in its first word.
///
/// # Safety
/// A non-null destination must be exclusive storage for the installed ABI's
/// complete posix_spawn_file_actions_t, with no outstanding live handle.
unsafe extern "C" fn fa_init(actions: *mut u64) -> c_int {
    c(|layer| {
        // Darwin uses an opaque pointer. LP64 glibc and musl have two
        // ints, a pointer, and sixteen reserved ints.
        let words = match os(layer) {
            Os::Mac => 1,
            Os::Linux => 10,
        };
        if !valid_range(actions, words) {
            return Errno::Inval.code(os(layer));
        }
        let handle = layer.sys.actions_new();
        if handle == u32::MAX {
            return Errno::NoMem.code(os(layer));
        }
        // SAFETY: the caller supplies the full object. Initialize every field
        // before reporting success so Rust callers may assume initialization.
        unsafe {
            actions.write_bytes(0, words);
            actions.write(u64::from(handle) + 1);
        }
        0
    })
}
/// # Safety
/// Non-null actions must have a readable, initialized first word. Any
/// integer value is accepted for decoding, including malformed handles.
unsafe fn handle(actions: *const u64) -> Option<u32> {
    if !valid_range(actions, 1) {
        return None;
    }
    // SAFETY: the first word is initialized per the caller contract.
    let word = unsafe { actions.read_unaligned() };
    let h = word.checked_sub(1)?;
    match u32::try_from(h) {
        Ok(handle) => Some(handle),
        Err(_) => None,
    }
}
/// # Safety
/// Pass null or a live file actions object initialized by fa_init.
unsafe extern "C" fn fa_dup2(actions: *mut u64, fd: c_int, to: c_int) -> c_int {
    // SAFETY: caller passes a file actions object or null.
    c(|layer| match unsafe { handle(actions) } {
        Some(h) => match layer.sys.actions_dup2(h, fd, to) {
            Ok(()) => 0,
            Err(errno) => errno.code(os(layer)),
        },
        None => Errno::Inval.code(os(layer)),
    })
}
/// # Safety
/// Non-null actions must be live and initialized by fa_init. A non-null path
/// must be a readable, immutable C string until this call returns.
unsafe extern "C" fn fa_chdir(actions: *mut u64, path: *const c_char) -> c_int {
    if path.is_null() {
        return 22; // EINVAL
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    // SAFETY: caller passes a file actions object or null.
    c(|layer| match unsafe { handle(actions) } {
        Some(h) => match layer.sys.actions_chdir(h, path) {
            Ok(()) => 0,
            Err(errno) => errno.code(os(layer)),
        },
        None => Errno::Inval.code(os(layer)),
    })
}
/// # Safety
/// Pass null or exclusive access to a file actions object initialized by fa_init.
unsafe extern "C" fn fa_destroy(actions: *mut u64) -> c_int {
    // SAFETY: caller passes a file actions object or null.
    c(|layer| match unsafe { handle(actions) } {
        Some(h) => {
            // SAFETY: the caller's `posix_spawn_file_actions_t`, cleared so double-destroy fails.
            unsafe { actions.write_unaligned(0) };
            match layer.sys.actions_destroy(h) {
                Ok(()) => 0,
                Err(errno) => errno.code(os(layer)),
            }
        }
        None => Errno::Inval.code(os(layer)),
    })
}

/// Joins a NULL-ended array of C strings (from `skip`) as NUL-ended words into `into`.
///
/// # Safety
/// A non-null list is an aligned, readable, null-terminated array in one
/// allocation. It and its NUL-terminated strings must remain readable and
/// immutable through the copy, disjoint from the destination storage.
unsafe fn join(list: *const *const c_char, skip: usize, into: &mut Vec<u8>) using alloc: Alloc<'_> {
    into.clear();
    if list.is_null() {
        return;
    }
    let mut at = 0;
    loop {
        // SAFETY: at starts at zero and advances only past non-null elements,
        // so even the final read is within the supplied array.
        let one = unsafe { *list.add(at) };
        if one.is_null() {
            break;
        }
        if at >= skip {
            // SAFETY: a C string.
            into.extend_from_slice(unsafe { bytes(one) });
            into.push(0);
        }
        at += 1;
    }
}

/// `posix_spawn` and `posix_spawnp`: one `Spawn`; the error is returned, not set.
///
/// # Safety
/// Non-null inputs must be a readable program C string, an initialized file
/// actions object, and arrays satisfying join's contract for the call. A
/// non-null pid must be a separate writable pid_t. Attributes are ignored.
unsafe extern "C" fn posix_spawn(
    pid: *mut c_int,
    program: *const c_char,
    actions: *const u64,
    _: *const c_void,
    argv: *const *const c_char,
    envp: *const *const c_char,
) -> c_int {
    if program.is_null() || !valid_range(argv, 1) || (!envp.is_null() && !valid_range(envp, 1))
        || (!pid.is_null() && !valid_range(pid, 1))
    {
        return 22; // EINVAL
    }
    // SAFETY: caller passes a file actions object or null. A malformed
    // non-null object must never be taken as a request for default actions.
    let h = unsafe { handle(actions) };
    if !actions.is_null() && h.is_none() {
        return 22;
    }
    // SAFETY: a C string.
    let program = unsafe { bytes(program) };
    c(|layer| {
        with alloc = layer.buffers.1 {
            // SAFETY: NULL-ended arrays, as posix_spawn's contract says.
            unsafe {
                join(argv, 1, &mut layer.buffers.0.words);
                join(envp, 0, &mut layer.buffers.0.envp);
            }
        }
        let started_spawn = layer.sys.spawn(program, &layer.buffers.0.words, &layer.buffers.0.envp, h);
        let ret = started(layer, started_spawn);
        let ret = as_int(layer, ret);
        match ret {
            Ok(child) => {
                if !pid.is_null() {
                    let Ok(child) = c_int::try_from(child) else { return Errno::Range.code(os(layer)) };
                    // SAFETY: the caller's out pointer.
                    unsafe { pid.write(child) };
                }
                0
            }
            Err(errno) => errno.code(os(layer)),
        }
    })
}
/// # Safety
/// A non-null status must be writable for one int for the duration of the call.
unsafe extern "C" fn waitpid(pid: c_int, status: *mut c_int, _: c_int) -> c_int {
    if !status.is_null() && !valid_range(status, 1) {
        return c(|layer| answer(Err(Errno::Inval), layer));
    }
    c(|layer| match layer.sys.waitpid(pid) {
        Ok((child, encoded)) => {
            if !status.is_null() {
                // SAFETY: the caller's out pointer.
                unsafe { status.write(encoded) };
            }
            child
        }
        Err(errno) => answer(Err(errno), layer),
    })
}
/// `waitid`: std uses it with pidfds only, which this layer has none of.
///
/// # Safety
/// Call on the installed child thread. The siginfo pointer is never accessed.
unsafe extern "C" fn waitid(_: c_int, _: c_uint, _: *mut c_void, _: c_int) -> c_int {
    c(|layer| answer(Err(Errno::Inval), layer))
}
/// `kill`: signal 0 to the run itself exists; every command already ended (`ESRCH`).
///
/// # Safety
/// Call on the installed child thread. No host signal is raised.
unsafe extern "C" fn kill(pid: c_int, signal: c_int) -> c_int {
    c(|layer| answer(if pid == 2 && signal == 0 { Ok(0) } else { Err(Errno::Srch) }, layer))
}

// ---- threads, signals, sockets ------------------------------------------------------------

/// # Safety
/// Call on the installed child thread. Creation always fails without invoking
/// the supplied routine or touching any pointer.
unsafe extern "C" fn pthread_create(_: *mut c_void, _: *const c_void, _: *const c_void, _: *mut c_void) -> c_int {
    c(|layer| match ask(layer, |sys| sys.thread()) {
        Ok(_) => Errno::Again.code(os(layer)),
        Err(errno) => errno.code(os(layer)),
    })
}
/// The launcher keeps its own handlers (its watchdog, its fault report): a handler the code
/// installs is accepted and never called; the old action read back is the default.
///
/// # Safety
/// Non-null old must be writable for a full struct sigaction of the installed
/// ABI. The input action is never accessed.
unsafe extern "C" fn sigaction(_: c_int, _: *const c_void, old: *mut u8) -> c_int {
    c(|layer| {
        if !old.is_null() {
            let size = if os(layer) == Os::Mac { 16 } else { 152 };
            if !valid_range(old, size) {
                return answer(Err(Errno::Inval), layer);
            }
            // SAFETY: the caller's `struct sigaction` of this system.
            unsafe { core::ptr::write_bytes(old, 0, size) };
        }
        0
    })
}
/// # Safety
/// Use the native signal ABI. The opaque handler word is never called or retained.
unsafe extern "C" fn signal(_: c_int, _: usize) -> usize {
    0
}
/// Writes `SS_DISABLE` into a `stack_t` (24 bytes on both macOS arm64 and Linux arm64):
/// - macOS arm64: `{ ss_sp: 0..8, ss_size: 8..16, ss_flags: 16..20 }` (`SS_DISABLE = 4`)
/// - Linux arm64: `{ ss_sp: 0..8, ss_flags: 8..12, ss_size: 16..24 }` (`SS_DISABLE = 2`)
///
/// # Safety
/// `old` points to 24 writable bytes of the caller's `stack_t`.
unsafe fn write_sigaltstack_old(os: Os, old: *mut u8) {
    // SAFETY: caller guarantees 24 writable bytes at `old`.
    unsafe {
        core::ptr::write_bytes(old, 0, 24);
        let (offset, disable) = match os {
            Os::Mac => (16, 4),
            Os::Linux => (8, 2),
        };
        old.add(offset).cast::<c_int>().write_unaligned(disable);
    }
}

/// # Safety
/// A non-null old must be writable for the installed ABI's entire stack_t.
/// No input stack is accessed or registered.
unsafe extern "C" fn sigaltstack(_: *const c_void, old: *mut u8) -> c_int {
    c(|layer| {
        if !old.is_null() {
            if !valid_range(old, 24) {
                return answer(Err(Errno::Inval), layer);
            }
            // SAFETY: the caller's `stack_t` (24 bytes on both).
            unsafe { write_sigaltstack_old(os(layer), old) };
        }
        0
    })
}
/// # Safety
/// Call on the installed child thread. Only the simulated socket request runs.
unsafe extern "C" fn c_socket(_: c_int, _: c_int, _: c_int) -> c_int {
    c(|layer| {
        let ret = ask(layer, |sys| sys.socket());
        answer(ret.and(Err(Errno::Perm)), layer)
    })
}
/// # Safety
/// Non-null res must be writable for one pointer. Inputs are never accessed.
unsafe extern "C" fn getaddrinfo(_: *const c_char, _: *const c_char, _: *const c_void, res: *mut *mut c_void) -> c_int {
    c(|layer| {
        let _ = ask(layer, |sys| sys.socket());
        if valid_range(res, 1) {
            // SAFETY: the caller's out pointer.
            unsafe { *res = core::ptr::null_mut() };
        }
        // EAI_FAIL.
        if os(layer) == Os::Mac { 4 } else { -4 }
    })
}
// None of the run's descriptors is a socket.
fn sock_fd<T: TryFrom<i64> + From<i8>>(fd: c_int) -> T {
    c(|layer| {
        let errno = if layer.sys.is_open(Fd(fd)) { Errno::NotSock } else { Errno::BadF };
        answer(Err(errno), layer)
    })
}

// ---- memory -------------------------------------------------------------------------------

/// # Safety
/// Call on the installed child thread with its native mmap ABI and real
/// mapping hook. The address is only a hint. Check for MAP_FAILED before
/// using a result and respect the mapping's protection and lifetime.
unsafe extern "C" fn c_mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, off: i64) -> *mut c_void {
    c(|layer| match mmap_allowed(os(layer), prot, flags, fd).and_then(|()| {
        // The Darwin backend allocates anonymous VM directly and cannot
        // delegate invalid lengths or file offsets to libc.
        if len == 0 || len > isize::MAX.cast_unsigned() || off != 0 { Err(Errno::Inval) } else { Ok(()) }
    }) {
        // SAFETY: the real `mmap`, with arguments the check admitted (anonymous, private, no
        // fixed address, no execution).
        Ok(()) => unsafe { (layer.real.mmap)(addr, len, prot, flags, fd, off) },
        Err(errno) => {
            if errno == Errno::Perm { let _ = ask(layer, |sys| sys.denied(b"mmap", errno)); }
            set_errno(layer, errno);
            core::ptr::without_provenance_mut(usize::MAX)
        }
    })
}
/// # Safety
/// The caller controls every page touched, including the last partial
/// page. Changing protections must not invalidate live Rust accesses or
/// affect the layer, its stack, or the installed protection hook.
unsafe extern "C" fn c_mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int {
    c(|layer| match mprotect_allowed(prot).and_then(|()| {
        let Ok(page) = usize::try_from(layer_page(layer)) else { return Err(Errno::Inval) };
        if !page.is_power_of_two() || addr.addr() % page != 0 {
            return Err(Errno::Inval);
        }
        let rounded = len.checked_add(page - 1).ok_or(Errno::Inval)? & !(page - 1);
        if !valid_range(addr.cast::<u8>(), rounded) {
            Err(Errno::Inval)
        } else {
            Ok(())
        }
    }) {
        // SAFETY: the checked page span is caller-controlled by contract,
        // and the installed hook receives only non-executable protections.
        Ok(()) => unsafe { (layer.real.mprotect)(addr, len, prot) },
        Err(errno) => {
            if errno == Errno::Perm { let _ = ask(layer, |sys| sys.denied(b"mprotect", errno)); }
            answer(Err(errno), layer)
        }
    })
}

// ---- the machine's own facts ---------------------------------------------------------------

/// One processor, the real page size (`Limits::page`), no other limit known.
///
/// # Safety
/// Call on the installed child thread using its native sysconf name values.
unsafe extern "C" fn sysconf(name: c_int) -> c_long {
    c(|layer| {
        let k = consts(os(layer));
        if name == k.sc_pagesize {
            answer(Ok(layer_page(layer).cast_signed()), layer)
        } else if name == k.sc_nprocessors_conf || name == k.sc_nprocessors_onln {
            1
        } else {
            set_errno(layer, Errno::Inval);
            -1
        }
    })
}
fn layer_page(layer: &Layer) -> u64 {
    layer.sys.limits().page
}
/// One processor: CPU 0 set in the caller's mask.
///
/// # Safety
/// A non-null mask must be exclusively writable for size bytes.
unsafe extern "C" fn sched_getaffinity(_: c_int, size: usize, mask: *mut u8) -> c_int {
    c(|layer| {
        if size == 0 || !valid_range(mask, size) {
            return answer(Err(Errno::Inval), layer);
        }
        // SAFETY: the caller's `size`-byte mask.
        unsafe {
            core::ptr::write_bytes(mask, 0, size);
            *mask = 1;
        }
        0
    })
}
/// `sysctlbyname`: nothing is known (std_detect's `hw.optional.*` then reads as absent, so
/// every run of one system takes the baseline branch).
///
/// # Safety
/// Call on the installed child thread. No input or output pointer is accessed.
unsafe extern "C" fn sysctlbyname(_: *const c_char, _: *mut c_void, _: *mut usize, _: *mut c_void, _: usize) -> c_int {
    c(|layer| answer(Err(Errno::NoEnt), layer))
}
/// `getauxval`: the page size; the hardware capabilities 0 (the baseline, as above).
///
/// # Safety
/// Call on the installed child thread with the Linux unsigned long ABI.
unsafe extern "C" fn getauxval(kind: u64) -> u64 {
    c(|layer| match kind {
        6 => layer_page(layer),
        16 | 26 => 0,
        _ => {
            set_errno(layer, Errno::NoEnt);
            0
        }
    })
}
use linux_calls::{prctl, syscall};

// The address binder and Linux exports use the same variadic entry points.
// Reading every argument unconditionally would overrun short calls such as gettid.
pub(crate) mod linux_calls {
    use super::*;
    use core::sync::atomic::AtomicU32;

    #[cfg(target_arch = "x86_64")]
    pub(super) const NUMBERS: (c_long, c_long, c_long) = (202, 318, 186);
    #[cfg(not(target_arch = "x86_64"))]
    pub(super) const NUMBERS: (c_long, c_long, c_long) = (98, 278, 178);
    const FUTEX: c_long = NUMBERS.0;
    const GETRANDOM: c_long = NUMBERS.1;
    const GETTID: c_long = NUMBERS.2;

    /// # Safety
    /// Caller follows the Linux prctl ABI.
    #[cfg_attr(all(feature = "export-c-abi", target_os = "linux", not(test)), unsafe(no_mangle))]
    pub unsafe extern "C" fn prctl(option: c_int, _args: ...) -> c_int {
        c(|layer| answer(if option == 15 { Ok(0) } else { Err(Errno::Inval) }, layer))
    }

    /// # Safety
    /// On the installed child thread, pass the selected Linux syscall's C
    /// arguments. getrandom needs (void *, size_t, unsigned int) and writable
    /// output. Futex needs (u32 *, int), with (u32, const timespec *) for waits.
    /// Waiting requires an initialized, aligned word valid for atomic reads
    /// and writes, no conflicting non-atomic accesses, and a null or readable
    /// immutable timeout. gettid requires neither arguments nor a layer.
    #[cfg_attr(all(feature = "export-c-abi", target_os = "linux", not(test)), unsafe(no_mangle))]
    pub unsafe extern "C" fn syscall(number: c_long, mut args: ...) -> c_long {
        match number {
            GETTID => 2,
            GETRANDOM => {
                // SAFETY: Linux getrandom(buf, size, flags).
                let count = unsafe {
                    getrandom(args.next_arg::<*mut c_void>(), args.next_arg::<usize>(), args.next_arg::<c_uint>())
                };
                match c_long::try_from(count) {
                    Ok(n) => n,
                    Err(_) => c(|layer| answer(Err(Errno::Range), layer)),
                }
            }
            FUTEX => {
                // SAFETY: Linux futex(uaddr, op, ...). Wake does not pass a timeout.
                let (word, op) = unsafe { (args.next_arg::<*const u32>(), args.next_arg::<c_int>()) };
                match op & !128 {
                    1 | 10 => 0,
                    0 | 9 | 265 => {
                        // SAFETY: WAIT and WAIT_BITSET supply val and timeout.
                        let (expected, timeout) = unsafe { (args.next_arg::<u32>(), args.next_arg::<*const Timespec>()) };
                        c(|layer| {
                            if !valid_range(word.cast::<AtomicU32>(), 1) {
                                return answer(Err(Errno::Inval), layer);
                            }
                            // SAFETY: alignment checked above. The caller supplies
                            // a live atomic word through this single comparison.
                            let observed = unsafe { AtomicU32::from_ptr(word.cast_mut()) }.load(Ordering::Relaxed);
                            if observed != expected {
                                return answer(Err(Errno::Again), layer);
                            }
                            if timeout.is_null() {
                                layer.transport.get().fault(ChildFault::Sys(Fault::Deadlock));
                            }
                            if !valid_range(timeout, 1) {
                                return answer(Err(Errno::Inval), layer);
                            }
                            // WAIT is relative. WAIT_BITSET is absolute, with
                            // FUTEX_CLOCK_REALTIME (256) selecting the wall clock.
                            let id = if op & 256 != 0 { 0 } else { 1 };
                            // SAFETY: the caller supplies a readable timespec.
                            let ts = unsafe { timeout.read() };
                            if let Err(errno) = sleep_on(layer, id, op & !128 != 0, ts) {
                                return answer(Err(errno), layer);
                            }
                            set_errno_code(layer, 110); // Linux ETIMEDOUT
                            -1
                        })
                    }
                    _ => c(|layer| answer(Err(Errno::NoSys), layer)),
                }
            }
            _ => c(|layer| answer(Err(Errno::NoSys), layer)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Errno, Timespec, write_sigaltstack_old};
    use crate::errno::Os;

    /// Every row the table binds to a function here has one, and no function is bound to a
    /// name the table lacks.
    #[test]
    fn every_row_that_needs_a_function_has_one() {
        for row in crate::NAMES {
            let needs = !matches!(row.how, crate::How::Own | crate::How::Data);
            assert_eq!(needs, super::function(row.c).is_some(), "{}: {:?}", row.c, row.how);
        }
    }

    #[test]
    fn sigaltstack_ss_flags_offset_matches_os_abi() {
        let mut mac = [0xffu8; 24];
        // SAFETY: `mac` is a 24-byte writable buffer.
        unsafe { write_sigaltstack_old(Os::Mac, mac.as_mut_ptr()) };
        assert_eq!(&mac[0..16], &[0u8; 16], "macOS ss_sp and ss_size must be zeroed");
        assert_eq!(i32::from_ne_bytes(mac[16..20].try_into().unwrap()), 4, "macOS ss_flags at offset 16 must be SS_DISABLE (4)");
        assert_eq!(&mac[20..24], &[0u8; 4]);

        let mut linux = [0xffu8; 24];
        // SAFETY: `linux` is a 24-byte writable buffer.
        unsafe { write_sigaltstack_old(Os::Linux, linux.as_mut_ptr()) };
        assert_eq!(&linux[0..8], &[0u8; 8], "Linux ss_sp must be zeroed");
        assert_eq!(i32::from_ne_bytes(linux[8..12].try_into().unwrap()), 2, "Linux ss_flags at offset 8 must be SS_DISABLE (2)");
        assert_eq!(&linux[12..24], &[0u8; 12]);
    }

    #[test]
    fn sleep_and_futex_reject_invalid_timespecs() {
        assert_eq!(core::mem::size_of::<Timespec>(), 16);
        assert_eq!(Timespec { sec: i64::MAX, nsec: 999_999_999 }.nanos(), Err(Errno::Inval));
        assert_eq!(Timespec { sec: -5, nsec: 0 }.nanos(), Err(Errno::Inval));
        assert_eq!(Timespec { sec: 0, nsec: 1_000_000_000 }.nanos(), Err(Errno::Inval));
        assert_eq!(Timespec { sec: 2, nsec: 500 }.nanos(), Ok(2_000_000_500));
    }

    #[test]
    fn poll_allows_null_only_for_empty_and_checks_return_width() {
        assert_eq!(core::mem::size_of::<super::PollFd>(), 8);
        let null = core::ptr::null_mut();
        assert_eq!(super::poll_count(null, 0), Ok(0));
        assert_eq!(super::poll_count(null, 1), Err(Errno::Inval));
        let mut fd = super::PollFd { fd: -1, events: 0, revents: 0 };
        assert_eq!(super::poll_count(&mut fd, super::Nfds::MAX), Err(Errno::Inval));
    }

    #[test]
    fn no_truncation_of_actions_or_reads_past_short_variadic_calls() {
        let malformed = u64::from(u32::MAX) + 2;
        // SAFETY: initialized handle word and valid Linux gettid (no arguments).
        unsafe {
            assert_eq!(super::handle(&malformed), None);
            assert_eq!(super::syscall(super::linux_calls::NUMBERS.2), 2);
        }
    }

    #[test]
    fn executable_path_probe_and_null_outputs_are_bounded() {
        let mut len = u32::MAX;
        // SAFETY: length word is writable. Null destinations are rejected before writes.
        unsafe {
            assert_eq!(super::ns_exe(core::ptr::null_mut(), &mut len), -1);
            assert_eq!(usize::try_from(len), Ok(b"/comptime/program\0".len()));
            assert_eq!(super::mach_timebase_info(core::ptr::null_mut()), 4);
        }
    }
}
