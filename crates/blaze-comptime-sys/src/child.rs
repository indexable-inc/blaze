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
    /// `into`, cleared first.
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
    #[cfg(feature = "export-c-abi")]
    Pipe(crate::c_export::Pipe),
    #[cfg(feature = "export-c-abi")]
    Inproc(crate::c_export::InprocTransport),
}

impl TransportSlot {
    fn get(&mut self) -> &mut dyn Transport {
        match self {
            Self::Launcher(transport) => &mut **transport,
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
    fn release((buffers, alloc): (Self, Alloc<'static>)) {
        let Self { frame, argv, environ, words, envp, gather, dirents, copies, free_copies } = buffers;
        frame.drop_with(alloc);
        argv.drop_with(alloc);
        environ.drop_with(alloc);
        words.drop_with(alloc);
        envp.drop_with(alloc);
        gather.drop_with(alloc);
        dirents.drop_with_alloc_elems(alloc);
        copies.drop_with(alloc);
        free_copies.drop_with(alloc);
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

// SAFETY: the child ABI confines the transport and escaped C pointers to the
// installing thread. All Rust access acquires the gate before borrowing any field.
unsafe impl Sync for Cell {}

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
        flag.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .map(|_| Self(flag)).map_err(|_| ChildFault::Reentered)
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
    !p.is_null() && p.is_aligned() && bytes <= isize::MAX as usize && (p as usize).checked_add(bytes).is_some()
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
    assert!(!valid_range(1 as *const u64, 1));
    assert!(!valid_range(8 as *const u64, usize::MAX));
    assert!(!valid_range(usize::MAX as *const u8, 1));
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
    let _access = Access::acquire(&LAYER.busy).map_err(InstallError::Fault)?;
    // SAFETY: no outstanding borrow, including during a transport callback.
    let cell = unsafe { &mut *LAYER.layer.get() };
    #[cfg(feature = "export-c-abi")]
    if matches!((&*cell, &transport), (Some(Layer { transport: TransportSlot::Inproc(_), .. }), TransportSlot::Inproc(_))) {
        *cell = None;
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
    let mut layer = Layer {
        sys: Sys::new(SysOpts { os, limits, alloc, .. }),
        transport,
        real,
        buffers: LinearGuard::new((buffers, alloc), LayerBuffers::release as fn(_)),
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
    // SAFETY: the guard is held across the entire borrow, including callbacks.
    let layer = unsafe { (*LAYER.layer.get()).as_mut() }.ok_or(ChildFault::NotInstalled)?;
    body(layer)
}

#[cfg(feature = "export-c-abi")]
pub(crate) fn clear_inproc() -> Result<(), ChildFault> {
    with(|layer| {
        if let TransportSlot::Inproc(transport) = &mut layer.transport {
            transport.clear();
        }
        Ok(())
    })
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
    // SAFETY: `Real::errno` is the C library's own thread errno accessor.
    unsafe { *(layer.real.errno)() = errno.code(os(layer)) };
}

/// `-1` with `errno`, or the value.
/// `int!(layer, result)`: the result is computed first (it may borrow the layer mutably),
/// then the layer is read to set `errno`; a plain call would borrow it twice at once.
macro_rules! int {
    ($layer:expr, $result:expr) => {{
        let result: Result<i64, Errno> = $result;
        int($layer, result)
    }};
}

/// `long!(layer, result)`: as `int!`, for an `ssize_t` answer.
macro_rules! long {
    ($layer:expr, $result:expr) => {{
        let result: Result<i64, Errno> = $result;
        long($layer, result)
    }};
}

fn int(layer: &Layer, result: Result<i64, Errno>) -> c_int {
    match result {
        Ok(value) => value as c_int,
        Err(errno) => {
            set_errno(layer, errno);
            -1
        }
    }
}

fn long(layer: &Layer, result: Result<i64, Errno>) -> isize {
    match result {
        Ok(value) => value as isize,
        Err(errno) => {
            set_errno(layer, errno);
            -1
        }
    }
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
/// SAFETY: `p` is a NUL-ended string the caller passed, as the C function's contract says.
unsafe fn bytes<'p>(p: *const c_char) -> &'p [u8] {
    if p.is_null() { &[] } else { unsafe { CStr::from_ptr(p) }.to_bytes() }
}


fn build_argv(layer: &mut Layer) -> Result<(), ChildFault> using alloc: Alloc<'_> {
    layer.buffers.0.argv.clear();
    // `Args` was answered (the caller drove it to `Ok`): no words is a bug, not an empty argv.
    // C main may modify the argument strings. Preserve write permission even
    // though the launcher's public argv accessor returns const pointers.
    let words = layer.sys.args_words_mut().ok_or(ChildFault::AnswerMissing { what: "args words after Args" })?;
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
        if let Some(words) = layer.sys.environ_words() {
            for word in words.split_inclusive(|b| *b == 0) {
                layer.buffers.0.environ.push(word.as_ptr().cast());
            }
        }
        layer.buffers.0.environ.push(core::ptr::null());
    }
    // SAFETY: published under the gate after rebuilding every pointer.
    unsafe { *LAYER.environ.get() = layer.buffers.0.environ.as_ptr() };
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
    let row = find(name, os)?;
    match row.how {
        How::Own => Ok(Binding::Own),
        How::Data => data(name).map(Binding::Here).ok_or(BindRefused { name, why: crate::table::Unbound::NotInTable }),
        How::Local | How::Asks(_) | How::Refused(_) | How::OwnChecked => function(name).map(Binding::Here).ok_or(BindRefused { name, why: crate::table::Unbound::NotInTable }),
    }
}

fn data(name: &str) -> Option<usize> {
    match name {
        "environ" => c(|layer| {
            build_environ(layer);
            Some(LAYER.environ.get() as usize)
        }),
        _ => None,
    }
}

macro_rules! table_fns {
    ($($c:literal => $f:ident),* $(,)?) => {
        /// The function bound for each `Local`, `Asks`, `Refused` and `OwnChecked` row.
        pub fn function(name: &str) -> Option<usize> {
            match name {
                $($c => Some($f as usize),)*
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

macro_rules! refused {
    ($($name:ident($($ty:ty),*) => $errno:ident;)*) => {
        $(
            unsafe extern "C" fn $name($(_: $ty),*) -> c_int {
                c(|layer| {
                    let ret = ask(layer, |sys| sys.denied(stringify!($name).as_bytes(), Errno::$errno));
                    int!(layer, as_int(layer, ret))
                })
            }
        )*
    };
}

refused! {
    chmod(*const c_char, Mode) => Perm;
    chown(*const c_char, c_uint, c_uint) => Perm;
    chroot(*const c_char) => Perm;
    execve(*const c_char, *const *const c_char, *const *const c_char) => NoSys;
    execvp(*const c_char, *const *const c_char) => NoSys;
    fchmod(c_int, Mode) => Perm;
    fchmodat(c_int, *const c_char, Mode, c_int) => Perm;
    fchown(c_int, c_uint, c_uint) => Perm;
    fork() => NoSys;
    fsetattrlist(c_int, *mut c_void, *mut c_void, usize, c_uint) => Perm;
    futimens(c_int, *const c_void) => Perm;
    lchown(*const c_char, c_uint, c_uint) => Perm;
    link(*const c_char, *const c_char) => Perm;
    linkat(c_int, *const c_char, c_int, *const c_char, c_int) => Perm;
    mkfifo(*const c_char, Mode) => Perm;
    pause() => Intr;
    setattrlist(*const c_char, *mut c_void, *mut c_void, usize, c_uint) => Perm;
    setgid(c_uint) => Perm;
    setgroups(GroupCount, *const c_uint) => Perm;
    setpgid(c_int, c_int) => Perm;
    setsid() => Perm;
    setuid(c_uint) => Perm;
    symlink(*const c_char, *const c_char) => Perm;
    utimensat(c_int, *const c_char, *const c_void, c_int) => Perm;
}

macro_rules! socket_calls {
    ($handler:ident -> $ret:ty; $($name:ident($($ty:ty),*);)*) => {
        $(
            unsafe extern "C" fn $name(fd: c_int, $(_: $ty),*) -> $ret {
                // SAFETY: the handler only examines the descriptor.
                unsafe { $handler(fd) }
            }
        )*
    };
}

socket_calls! {
    sock_fd -> c_int;
    accept(*mut c_void, *mut c_uint);
    accept4(*mut c_void, *mut c_uint, c_int);
    bind(*const c_void, c_uint);
    connect(*const c_void, c_uint);
    getpeereid(*mut c_uint, *mut c_uint);
    getpeername(*mut c_void, *mut c_uint);
    getsockname(*mut c_void, *mut c_uint);
    getsockopt(c_int, c_int, *mut c_void, *mut c_uint);
    listen(c_int);
    setsockopt(c_int, c_int, *const c_void, c_uint);
    shutdown(c_int);
}

socket_calls! {
    sock_fd_l -> isize;
    recv(*mut c_void, usize, c_int);
    recvfrom(*mut c_void, usize, c_int, *mut c_void, *mut c_uint);
    recvmsg(*mut c_void, c_int);
    send(*const c_void, usize, c_int);
    sendmsg(*const c_void, c_int);
    sendto(*const c_void, usize, c_int, *const c_void, c_uint);
}

macro_rules! fixed_zero {
    ($($name:ident($($ty:ty),*);)*) => {
        $(unsafe extern "C" fn $name($(_: $ty),*) -> c_int { 0 })*
    };
}

fixed_zero! {
    dl_iterate_phdr(*const c_void, *mut c_void);
    dlclose(*mut c_void);
    posix_spawnattr_destroy(*mut c_void);
    posix_spawnattr_init(*mut c_void);
    posix_spawnattr_setflags(*mut c_void, i16);
    posix_spawnattr_setpgroup(*mut c_void, c_int);
    posix_spawnattr_setsigdefault(*mut c_void, *const c_void);
}

unsafe extern "C" fn sysdir_get_next_search_path_enumeration(_: c_uint, _: *mut c_char) -> c_uint {
    0
}

unsafe extern "C" fn sysdir_start_search_path_enumeration(_: c_uint, _: c_uint) -> c_uint {
    0
}

unsafe extern "C" fn image_count() -> c_uint {
    0
}

unsafe extern "C" fn socketpair(domain: c_int, kind: c_int, protocol: c_int, _: *mut c_int) -> c_int {
    // SAFETY: socket creation is refused without touching the output pair.
    unsafe { c_socket(domain, kind, protocol) }
}

unsafe extern "C" fn freeaddrinfo(_: *mut c_void) {}

unsafe extern "C" fn getpgid(_: c_int) -> c_int {
    // SAFETY: pid0 has no preconditions and returns the one synthetic pid.
    unsafe { pid0() }
}

unsafe extern "C" fn pthread_detach(_: usize) -> c_int {
    c(|layer| Errno::Srch.code(os(layer)))
}

unsafe extern "C" fn pthread_join(thread: usize, _: *mut *mut c_void) -> c_int {
    // SAFETY: no thread handle can be live in the single-threaded child.
    unsafe { pthread_detach(thread) }
}

#[cfg(test)]
#[test]
fn direct_bindings_preserve_native_prototypes() {
    macro_rules! prototype {
        ($name:ident: $ty:ty) => {{
            let target: $ty = $name;
            assert_eq!(function(stringify!($name)), Some(target as usize));
        }};
    }
    prototype!(chmod: unsafe extern "C" fn(*const c_char, Mode) -> c_int);
    prototype!(execve: unsafe extern "C" fn(*const c_char, *const *const c_char, *const *const c_char) -> c_int);
    prototype!(accept: unsafe extern "C" fn(c_int, *mut c_void, *mut c_uint) -> c_int);
    prototype!(send: unsafe extern "C" fn(c_int, *const c_void, usize, c_int) -> isize);
    prototype!(socketpair: unsafe extern "C" fn(c_int, c_int, c_int, *mut c_int) -> c_int);
    prototype!(getpgid: unsafe extern "C" fn(c_int) -> c_int);
    prototype!(pthread_detach: unsafe extern "C" fn(usize) -> c_int);
    prototype!(pthread_join: unsafe extern "C" fn(usize, *mut *mut c_void) -> c_int);
    prototype!(posix_spawnattr_setflags: unsafe extern "C" fn(*mut c_void, i16) -> c_int);
    prototype!(sysdir_start_search_path_enumeration: unsafe extern "C" fn(c_uint, c_uint) -> c_uint);
    prototype!(freeaddrinfo: unsafe extern "C" fn(*mut c_void));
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

unsafe extern "C" fn zero0() -> c_int {
    0
}
unsafe extern "C" fn zero_l1(_: c_uint) -> isize {
    0
}
unsafe extern "C" fn null_ptr1(_: c_uint) -> *const c_void {
    core::ptr::null()
}
/// One process with a fixed number: no host's pid is ever seen (rule 25).
unsafe extern "C" fn pid0() -> c_int {
    2
}
unsafe extern "C" fn ppid0() -> c_int {
    1
}
unsafe extern "C" fn uid0() -> c_uint {
    1000
}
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
unsafe extern "C" fn dlerror() -> *const c_char {
    c"dlopen is refused in a compile-time run (blaze-comptime-sys table.rs)".as_ptr()
}
unsafe extern "C" fn dlopen(path: *const c_char, _: c_int) -> *mut c_void {
    c(|layer| {
        let _ = path;
        let _ = ask(layer, |sys| sys.denied(b"dlopen", Errno::NoEnt));
        core::ptr::null_mut()
    })
}
unsafe extern "C" fn c_dlsym(_: *mut c_void, name: *const c_char) -> *mut c_void {
    let (os, real) = c(|layer| (os(layer), layer.real));
    // SAFETY: a C string.
    let text = unsafe { bytes(name) };
    let Ok(text) = core::str::from_utf8(text) else { return core::ptr::null_mut() };
    match binding(text, os) {
        Ok(Binding::Here(at)) => at as *mut c_void,
        // SAFETY: the real loader, for a name the table admitted as the process's own.
        Ok(Binding::Own) => unsafe { (real.dlsym)(real.default_handle, name) },
        // Not in the table: absent, as a weak lookup of a missing symbol is.
        Err(_) => core::ptr::null_mut(),
    }
}
unsafe extern "C" fn libc_version() -> *const c_char {
    c"2.39".as_ptr()
}
unsafe extern "C" fn isatty(fd: c_int) -> c_int {
    c(|layer| {
        set_errno(layer, if layer.sys.is_open(Fd(fd)) { Errno::NotTy } else { Errno::BadF });
        0
    })
}

// ---- ends -------------------------------------------------------------------------------------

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
unsafe extern "C" fn c_abort() -> ! {
    // SAFETY: as c_exit.
    unsafe { c_exit(134) }
}

// ---- descriptors --------------------------------------------------------------------------

unsafe extern "C" fn c_open(path: *const c_char, flags: c_int, _args: ...) -> c_int {
    // SAFETY: as `openat`.
    unsafe { openat(c(|layer| consts(os(layer)).at_fdcwd), path, flags) }
}
/// The mode (a third, variadic argument) is not read: a file in the output root has none the
/// run can see, and on macOS arm64 it is on the stack, which a fixed signature does not reach.
unsafe extern "C" fn openat(at: c_int, path: *const c_char, flags: c_int, _args: ...) -> c_int {
    if path.is_null() {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.open(at, path, flags));
        int!(layer, as_int(layer, ret))
    })
}
unsafe extern "C" fn c_close(fd: c_int) -> c_int {
    c(|layer| int!(layer,layer.sys.close(Fd(fd)).map(|()| 0)))
}
#[repr(C)]
struct IoVec {
    base: *mut c_void,
    len: usize,
}

fn buffer_range(buf: *const c_void, len: usize) -> Result<(), Errno> {
    if len > isize::MAX as usize {
        return Err(Errno::Inval);
    }
    if len != 0 && !valid_range(buf.cast::<u8>(), len) {
        return Err(Errno::Inval);
    }
    Ok(())
}

/// SAFETY: nonempty arrays are initialized and readable for the duration of the call.
/// Check every entry before any side effect. Output must not mutate this borrowed array.
unsafe fn vectors<'a>(iov: *const IoVec, count: c_int, output: bool) -> Result<(&'a [IoVec], usize), Errno> {
    if count == 0 {
        return Ok((&[], 0));
    }
    if !(1..=1024).contains(&count) || !valid_range(iov, count as usize) {
        return Err(Errno::Inval);
    }
    // SAFETY: caller supplies count initialized records, range and alignment checked above.
    let entries = unsafe { core::slice::from_raw_parts(iov, count as usize) };
    let end = iov as usize + core::mem::size_of_val(entries);
    let mut total = 0usize;
    for one in entries {
        buffer_range(one.base, one.len)?;
        if one.len > isize::MAX as usize - total {
            return Err(Errno::Inval);
        }
        total += one.len;
        let start = one.base as usize;
        if output && one.len != 0 && start < end && start + one.len > iov as usize {
            return Err(Errno::Inval);
        }
    }
    Ok((entries, total))
}

fn position(at: Option<i64>) -> Result<Option<u64>, Errno> {
    at.map(u64::try_from).transpose().map_err(|_| Errno::Inval)
}

/// SAFETY: the caller provides writable ranges disjoint from the descriptor records.
/// Copy the initialized prefix only, without forming a reference to uninitialized storage.
unsafe fn read_many(sys: &mut Sys<'_>, fd: Fd, iov: *const IoVec, count: c_int, at: Option<i64>) -> Result<i64, Errno> {
    let place = position(at)?;
    // SAFETY: the caller supplies the records, including a local record for scalar read.
    let (entries, len) = unsafe { vectors(iov, count, true)? };
    if len == 0 {
        return sys.read(fd, &mut [], place).map(|n| n as i64);
    }
    let mut total = 0i64;
    for one in entries {
        if one.len == 0 {
            continue;
        }
        let offset = place.map(|start| start + total as u64);
        let result = sys.read_into(fd, one.len, offset, |start, bytes| {
            // SAFETY: read_into emits only subranges of one.len. No &[u8] to the
            // destination survives a copy, so successive outputs may overlap.
            unsafe { core::ptr::copy(bytes.as_ptr(), one.base.cast::<u8>().add(start), bytes.len()) };
        });
        match result {
            Ok(n) => {
                total += n as i64;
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

unsafe extern "C" fn c_read(fd: c_int, buf: *mut c_void, len: usize) -> isize {
    // SAFETY: caller supplies writable output.
    c(|layer| long!(layer, unsafe { read_many(&mut layer.sys, Fd(fd), &IoVec { base: buf, len }, 1, None) }))
}
unsafe extern "C" fn c_pread(fd: c_int, buf: *mut c_void, len: usize, at: i64) -> isize {
    // SAFETY: as c_read.
    c(|layer| long!(layer, unsafe { read_many(&mut layer.sys, Fd(fd), &IoVec { base: buf, len }, 1, Some(at)) }))
}
unsafe extern "C" fn c_readv(fd: c_int, iov: *const IoVec, count: c_int) -> isize {
    // SAFETY: caller supplies count records with writable buffers.
    c(|layer| long!(layer, unsafe { read_many(&mut layer.sys, Fd(fd), iov, count, None) }))
}
unsafe extern "C" fn c_preadv(fd: c_int, iov: *const IoVec, count: c_int, at: i64) -> isize {
    // SAFETY: as c_readv.
    c(|layer| long!(layer, unsafe { read_many(&mut layer.sys, Fd(fd), iov, count, Some(at)) }))
}

/// SAFETY: the caller supplies records with readable buffers for the duration of the write.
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
        if len as u64 > layer.sys.limits().most_held {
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

unsafe extern "C" fn c_write(fd: c_int, buf: *const c_void, len: usize) -> isize {
    // SAFETY: caller supplies initialized input.
    c(|layer| long!(layer, unsafe { write_many(layer, Fd(fd), &IoVec { base: buf.cast_mut(), len }, 1, None) }))
}
unsafe extern "C" fn c_pwrite(fd: c_int, buf: *const c_void, len: usize, at: i64) -> isize {
    // SAFETY: as c_write.
    c(|layer| long!(layer, unsafe { write_many(layer, Fd(fd), &IoVec { base: buf.cast_mut(), len }, 1, Some(at)) }))
}
unsafe extern "C" fn c_writev(fd: c_int, iov: *const IoVec, count: c_int) -> isize {
    // SAFETY: caller supplies count records with initialized input.
    c(|layer| long!(layer, unsafe { write_many(layer, Fd(fd), iov, count, None) }))
}
unsafe extern "C" fn c_pwritev(fd: c_int, iov: *const IoVec, count: c_int, at: i64) -> isize {
    // SAFETY: as c_writev.
    c(|layer| long!(layer, unsafe { write_many(layer, Fd(fd), iov, count, Some(at)) }))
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
        let huge = [IoVec { base: 1usize as *mut c_void, len: isize::MAX as usize },
                    IoVec { base: 1usize as *mut c_void, len: 1 }];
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
        assert!(buffer_range(usize::MAX as *const c_void, 2).is_err());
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

unsafe extern "C" fn c_lseek(fd: c_int, by: i64, whence: c_int) -> i64 {
    c(|layer| match layer.sys.lseek(Fd(fd), by, whence) {
        Ok(at) => at as i64,
        Err(errno) => {
            set_errno(layer, errno);
            -1
        }
    })
}
unsafe extern "C" fn c_dup(fd: c_int) -> c_int {
    c(|layer| int!(layer,layer.sys.dup(Fd(fd), 0).map(|fd| fd.0 as i64)))
}
unsafe extern "C" fn c_dup2(fd: c_int, to: c_int) -> c_int {
    c(|layer| int!(layer,layer.sys.dup2(Fd(fd), Fd(to)).map(|fd| fd.0 as i64)))
}
unsafe extern "C" fn flock(fd: c_int, _: c_int) -> c_int {
    // One process: every lock is free.
    c(|layer| int!(layer,if layer.sys.is_open(Fd(fd)) { Ok(0) } else { Err(Errno::BadF) }))
}
unsafe extern "C" fn fsync(fd: c_int) -> c_int {
    // Each write crossed when made: nothing is held back to sync.
    c(|layer| int!(layer,if layer.sys.is_open(Fd(fd)) { Ok(0) } else { Err(Errno::BadF) }))
}
unsafe extern "C" fn ftruncate(fd: c_int, len: i64) -> c_int {
    c(|layer| {
        if len < 0 {
            return int!(layer,Err(Errno::Inval));
        }
        let ret = ask(layer, |sys| sys.ftruncate(Fd(fd), len as u64));
        int!(layer, as_int(layer, ret))
    })
}

/// `fcntl`: variadic, because its third argument is on the stack on macOS arm64.
unsafe extern "C" fn fcntl(fd: c_int, cmd: c_int, mut args: ...) -> c_int {
    c(|layer| {
        let os = os(layer);
        let result = match cmd {
            // F_DUPFD, F_DUPFD_CLOEXEC.
            0 => layer.sys.dup(Fd(fd), unsafe { args.next_arg::<c_int>() }).map(|fd| fd.0 as i64),
            _ if cmd == consts(os).f_dupfd_cloexec => layer.sys.dup(Fd(fd), unsafe { args.next_arg::<c_int>() }).map(|fd| fd.0 as i64),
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
                let buf = unsafe { args.next_arg::<*mut c_char>() };
                match layer.sys.path_of(Fd(fd)) {
                    Ok(path) if path.len() < 1024 => {
                        if !valid_range(buf, path.len() + 1) {
                            return int!(layer, Err(Errno::Inval));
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
        int!(layer,if layer.sys.is_open(Fd(fd)) { result } else { Err(Errno::BadF) })
    })
}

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
        int!(layer,result)
    })
}

// ---- lookups -------------------------------------------------------------------------------

/// SAFETY: the caller supplies writable space for this platform's stat.
unsafe fn write_stat(os: Os, st: *mut u8, out: StatOut) -> Result<(), Errno> {
    let words = match os {
        Os::Mac => 18,
        Os::Linux => if cfg!(target_arch = "x86_64") { 18 } else { 16 },
    };
    if !valid_range(st.cast::<u64>(), words) {
        return Err(Errno::Inval);
    }
    let size = i64::try_from(out.len).map_err(|_| Errno::FBig)?;
    let mode: u32 = match out.kind {
        Kind::File => 0o100_444,
        Kind::Dir => 0o040_555,
        Kind::Char => 0o020_666,
        Kind::Fifo => 0o010_600,
    };
    let blocks = out.len.div_ceil(512) as i64;
    // SAFETY: `st` is the caller's `struct stat` of this system (144 bytes on macOS arm64,
    // 128 on Linux arm64), zeroed first so every time is 0 (rule 25: no host time).
    unsafe {
        match os {
            Os::Mac => {
                core::ptr::write_bytes(st, 0, 144);
                st.add(4).cast::<u16>().write_unaligned(mode as u16);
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
                    st.add(24).cast::<u32>().write_unaligned(mode);
                    st.add(28).cast::<u32>().write_unaligned(1000);
                    st.add(32).cast::<u32>().write_unaligned(1000);
                } else {
                    st.add(16).cast::<u32>().write_unaligned(mode);
                    st.add(20).cast::<u32>().write_unaligned(1);
                    st.add(24).cast::<u32>().write_unaligned(1000);
                    st.add(28).cast::<u32>().write_unaligned(1000);
                }
                st.add(48).cast::<i64>().write_unaligned(size);
                st.add(56).cast::<i32>().write_unaligned(4096);
                st.add(64).cast::<i64>().write_unaligned(blocks);
            }
        }
    }
    Ok(())
}

unsafe extern "C" fn c_fstat(fd: c_int, st: *mut c_void) -> c_int {
    c(|layer| {
        // SAFETY: fstat supplies the caller's writable struct stat.
        int!(layer, layer.sys.fstat(Fd(fd)).and_then(|stat| unsafe {
            write_stat(os(layer), st.cast(), stat).map(|()| 0)
        }))
    })
}
unsafe extern "C" fn c_stat(path: *const c_char, st: *mut c_void) -> c_int {
    // SAFETY: as fstatat.
    unsafe { fstatat(c(|layer| consts(os(layer)).at_fdcwd), path, st, 0) }
}
const LINUX_AT_EMPTY_PATH: c_int = 0x1000;

unsafe extern "C" fn fstatat(at: c_int, path: *const c_char, st: *mut c_void, flags: c_int) -> c_int {
    c(|layer| {
        let os = os(layer);
        let allowed = match os {
            Os::Mac => 0x20 | 0x800, // AT_SYMLINK_NOFOLLOW, AT_SYMLINK_NOFOLLOW_ANY
            Os::Linux => 0x100 | 0x800 | LINUX_AT_EMPTY_PATH, // NOFOLLOW, NO_AUTOMOUNT
        };
        let empty = os == Os::Linux && flags & LINUX_AT_EMPTY_PATH != 0;
        if flags & !allowed != 0 || (path.is_null() && !empty) {
            return int!(layer, Err(Errno::Inval));
        }
        // SAFETY: Linux AT_EMPTY_PATH also permits NULL.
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
        int!(layer, stat.and_then(|stat| unsafe { write_stat(os, st.cast(), stat).map(|()| 0) }))
    })
}
/// `statx`: `ENOSYS`, as a kernel before 4.11 answers; std then calls `fstatat64`.
unsafe extern "C" fn statx(_: c_int, _: *const c_char, _: c_int, _: c_uint, _: *mut c_void) -> c_int {
    c(|layer| int!(layer,Err(Errno::NoSys)))
}
unsafe extern "C" fn c_chdir(path: *const c_char) -> c_int {
    if path.is_null() {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.chdir(path));
        int!(layer, as_int(layer, ret))
    })
}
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
        // SAFETY: `size` writable bytes.
        unsafe {
            core::ptr::copy_nonoverlapping(cwd.as_ptr(), buf.cast::<u8>(), cwd.len());
            *buf.add(cwd.len()) = 0;
        }
        buf
    })
}
unsafe extern "C" fn c_readlink(path: *const c_char, _: *mut c_char, _: usize) -> isize {
    if path.is_null() {
        return c(|layer| long!(layer, Err(Errno::Inval)));
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let at = consts(os(layer)).at_fdcwd;
        let ret = ask(layer, |sys| sys.readlink(at, path));
        long!(layer, as_int(layer, ret))
    })
}
fn path_capacity(os: Os) -> usize {
    match os {
        Os::Mac => 1024,
        Os::Linux => 4096,
    }
}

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

unsafe extern "C" fn c_realpath(path: *const c_char, resolved: *mut c_char) -> *mut c_char {
    if path.is_null() {
        return c(|layer| {
            set_errno(layer, Errno::Inval);
            core::ptr::null_mut()
        });
    }
    // SAFETY: a C string.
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

        let mut buf = [1 as c_char; 4096];
        let capacity = path_capacity(os);
        let full = [b'x'; 4096];
        let ptr = buf.as_mut_ptr();
        // SAFETY: buf holds PATH_MAX bytes for either system and is disjoint from full.
        unsafe {
            assert_eq!(realpath_output(os, &full[..capacity - 1], ptr), Ok(ptr));
            assert_eq!(buf[capacity - 2], b'x' as c_char);
            assert_eq!(buf[capacity - 1], 0);
            assert_eq!(realpath_output(os, &full[..capacity], ptr), Err(Errno::NameTooLong));
        }
    }
}

/// A `DIR *` is the descriptor plus one: never dereferenced by a caller (it is opaque).
fn dir_ptr(fd: i64) -> *mut c_void {
    (fd as usize + 1) as *mut c_void
}
fn dir_fd(dir: *mut c_void) -> Fd {
    Fd(i32::try_from((dir as usize).wrapping_sub(1)).unwrap_or(-1))
}

unsafe extern "C" fn c_opendir(path: *const c_char) -> *mut c_void {
    if path.is_null() {
        return c(|layer| {
            set_errno(layer, Errno::Inval);
            core::ptr::null_mut()
        });
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.opendir(path));
        dir_answer(layer, ret)
    })
}
unsafe extern "C" fn fdopendir(fd: c_int) -> *mut c_void {
    c(|layer| {
        let ret = ask(layer, |sys| sys.fdopendir(Fd(fd)));
        dir_answer(layer, ret)
    })
}
/// A directory stream from an `opendir`/`fdopendir` answer, or NULL with `errno`.
fn dir_answer(layer: &mut Layer, ret: Result<Ret, Errno>) -> *mut c_void {
    match as_int(layer, ret) {
        Ok(fd) => dir_ptr(fd),
        Err(errno) => {
            set_errno(layer, errno);
            core::ptr::null_mut()
        }
    }
}
unsafe extern "C" fn closedir(dir: *mut c_void) -> c_int {
    c(|layer| int!(layer,layer.sys.close(dir_fd(dir)).map(|()| 0)))
}
unsafe extern "C" fn dirfd(dir: *mut c_void) -> c_int {
    dir_fd(dir).0
}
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
/// SAFETY: the caller supplies space for the header and `name_bytes` bytes including NUL.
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
    if !to.cast::<u64>().is_aligned() || !valid_range(to, used) {
        return Err(Errno::Inval);
    }
    // SAFETY: the name limit proves the header and terminator fit. readdir_r may
    // supply only offsetof(d_name) + NAME_MAX + 1, so leave tail padding alone.
    unsafe {
        to.cast::<u64>().write(entry.ino);
        to.add(8).cast::<u64>().write(next);
        to.add(16).cast::<u16>().write(used.next_multiple_of(8) as u16);
        match os {
            Os::Mac => {
                to.add(18).cast::<u16>().write(name.len() as u16);
                to.add(20).write(0);
            }
            Os::Linux => to.add(18).write(0),
        }
        core::ptr::copy(entry.name.as_ptr(), to.add(offset), entry.name.len());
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

unsafe extern "C" fn c_readdir(dir: *mut c_void) -> *mut c_void {
    c(|layer| {
        let os = os(layer);
        let fd = dir_fd(dir);
        let result = match layer.sys.readdir(fd) {
            Ok(Some(entry)) => {
                let to = with alloc = layer.buffers.1 {
                    entry_buffer(&mut layer.buffers.0.dirents, fd.0 as usize)
                };
                // SAFETY: entry_buffer holds 1048 aligned bytes for this descriptor.
                unsafe { write_dirent(os, to, 1024, entry) }.map(|()| to.cast())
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
                // SAFETY: as above.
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
            // SAFETY: as above.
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
            assert_eq!(to.add(23).read(), b'a');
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
            assert_eq!(copy_count(&slots, 1 as *mut c_void, 1, to), Err(Errno::Inval));
            assert_eq!(copy_count(&slots, 2 as *mut c_void, 8, to), Err(Errno::Inval));
            assert_eq!(result, 0);
            assert_eq!(copy_count(&slots, 3 as *mut c_void, 8, to), Ok(0));
            assert_eq!(result, 12);
        }
    }
}

unsafe extern "C" fn c_mkdir(path: *const c_char, mode: Mode) -> c_int {
    // SAFETY: as mkdirat.
    unsafe { mkdirat(c(|layer| consts(os(layer)).at_fdcwd), path, mode) }
}
unsafe extern "C" fn mkdirat(at: c_int, path: *const c_char, _: Mode) -> c_int {
    if path.is_null() {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.create_dir(at, path));
        int!(layer, as_int(layer, ret))
    })
}
unsafe extern "C" fn c_unlink(path: *const c_char) -> c_int {
    // SAFETY: as unlinkat.
    unsafe { unlinkat(c(|layer| consts(os(layer)).at_fdcwd), path, 0) }
}
unsafe extern "C" fn c_rmdir(path: *const c_char) -> c_int {
    // SAFETY: as unlinkat.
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
unsafe extern "C" fn unlinkat(at: c_int, path: *const c_char, flags: c_int) -> c_int {
    if path.is_null() {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    // SAFETY: a C string.
    let path = unsafe { bytes(path) };
    c(|layer| {
        if flags & !consts(os(layer)).at_removedir != 0 {
            return int!(layer, Err(Errno::Inval));
        }
        match ask(layer, |sys| sys.stat(at, path)) {
            Ok(Ret::Stat(stat)) => {
                if let Err(errno) = remove_kind(stat.kind, flags != 0) {
                    return int!(layer, Err(errno));
                }
            }
            Ok(Ret::Env(_) | Ret::Int(_) | Ret::Nanos(_) | Ret::Scratch | Ret::State) => {
                return int!(layer, Err(Errno::Io));
            }
            Err(errno) => return int!(layer, Err(errno)),
        }
        let ret = ask(layer, |sys| sys.remove(at, path));
        int!(layer, as_int(layer, ret))
    })
}
unsafe extern "C" fn c_rename(from: *const c_char, to: *const c_char) -> c_int {
    // SAFETY: as renameat.
    let at = c(|layer| consts(os(layer)).at_fdcwd);
    unsafe { renameat(at, from, at, to) }
}
unsafe extern "C" fn renamex_np(from: *const c_char, to: *const c_char, flags: c_uint) -> c_int {
    // The wire has no atomic exclusive/swap rename. Never silently overwrite.
    if flags != 0 {
        return c(|layer| int!(layer, Err(Errno::NotSup)));
    }
    // SAFETY: as c_rename.
    unsafe { c_rename(from, to) }
}
unsafe extern "C" fn renameat(from_at: c_int, from: *const c_char, to_at: c_int, to: *const c_char) -> c_int {
    if from.is_null() || to.is_null() {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    // SAFETY: C strings.
    let (from, to) = unsafe { (bytes(from), bytes(to)) };
    c(|layer| {
        let ret = ask(layer, |sys| sys.rename(from_at, from, to_at, to));
        int!(layer, as_int(layer, ret))
    })
}

/// `fclonefileat`: `ENOTSUP`, as on a volume that cannot clone; std then calls `fcopyfile`.
unsafe extern "C" fn fclonefileat(_: c_int, _: c_int, _: *const c_char, _: c_uint) -> c_int {
    c(|layer| int!(layer,Err(Errno::NotSup)))
}
/// Handles are one-based slot numbers, never dereferenced.
fn copy_slot(copies: &[Option<u64>], state: *mut c_void) -> Result<usize, Errno> {
    let index = (state as usize).checked_sub(1).ok_or(Errno::Inval)?;
    match copies.get(index) {
        Some(Some(_)) => Ok(index),
        Some(None) | None => Err(Errno::Inval),
    }
}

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
        (index + 1) as *mut c_void
    })
}

unsafe extern "C" fn copyfile_state_free(state: *mut c_void) -> c_int {
    c(|layer| {
        let alloc = layer.buffers.1;
        let buffers = &mut layer.buffers.0;
        let result = copy_slot(&buffers.copies, state).map(|index| {
            buffers.copies[index] = None;
            with alloc = alloc { buffers.free_copies.push(index); }
            0
        });
        int!(layer, result)
    })
}

/// Only COPYFILE_STATE_COPIED has an off_t destination. Other selectors can
/// supply smaller buffers and cannot be treated as an eight-byte output.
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

unsafe extern "C" fn copyfile_state_get(state: *mut c_void, flag: c_uint, to: *mut c_void) -> c_int {
    // SAFETY: the C caller supplies the output for this selector.
    c(|layer| int!(layer, unsafe { copy_count(&layer.buffers.0.copies, state, flag, to) }))
}
/// `fcopyfile(from, to, state, flags)`: the source's held bytes written to the target, one
/// `WriteFile`.
unsafe extern "C" fn fcopyfile(from: c_int, to: c_int, state: *mut c_void, _: c_uint) -> c_int {
    c(|layer| {
        let slot = if state.is_null() {
            None
        } else {
            match copy_slot(&layer.buffers.0.copies, state) {
                Ok(index) => Some(index),
                Err(errno) => return int!(layer, Err(errno)),
            }
        };
        let len = match layer.sys.fstat(Fd(from)) {
            Ok(stat) if stat.len <= isize::MAX as u64 => stat.len as usize,
            Ok(_) => return int!(layer, Err(Errno::FBig)),
            Err(errno) => return int!(layer,Err(errno)),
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
            layer.buffers.0.copies[index] = Some(n as u64);
        }
        int!(layer,ret.map(|_| 0))
    })
}

// ---- the environment, arguments, the program's own path ---------------------------------

unsafe extern "C" fn c_getenv(name: *const c_char) -> *const c_char {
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
unsafe extern "C" fn c_setenv(name: *const c_char, value: *const c_char, overwrite: c_int) -> c_int {
    if value.is_null() {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    // SAFETY: the caller supplies NUL-terminated strings.
    unsafe { change_env(name, Some(value), overwrite != 0) }
}
unsafe extern "C" fn c_unsetenv(name: *const c_char) -> c_int {
    // SAFETY: the caller supplies a NUL-terminated name.
    unsafe { change_env(name, None, true) }
}

unsafe fn change_env(name: *const c_char, value: Option<*const c_char>, overwrite: bool) -> c_int {
    c(|layer| {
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
                buffers.envp.extend_from_slice(unsafe { bytes(p) });
            }
        }
        if !overwrite && layer.sys.env_needs_host_check(&buffers.words) {
            let start = layer.sys.getenv(&buffers.words);
            if let Err(errno) = started(layer, start) {
                return int!(layer, Err(errno));
            }
        }
        let buffers = &layer.buffers.0;
        let result = layer.sys.setenv(&buffers.words, value.map(|_| &buffers.envp[..]), overwrite);
        if result.is_ok() && !buffers.environ.is_empty() {
            build_environ(layer);
        }
        int!(layer, result.map(|()| 0))
    })
}
unsafe extern "C" fn ns_argc() -> *mut c_int {
    c(|_| LAYER.argc.get())
}
unsafe extern "C" fn ns_argv() -> *mut *const *const c_char {
    // The cell holding `argv`, which lives as long as the layer.
    c(|_| LAYER.argv.get())
}
unsafe extern "C" fn ns_environ() -> *mut *const *const c_char {
    c(|layer| {
        build_environ(layer);
        LAYER.environ.get()
    })
}
/// The program's path as the run sees it: one fixed spelling, never the host's.
unsafe extern "C" fn ns_exe(buf: *mut c_char, size: *mut u32) -> c_int {
    const EXE: &[u8] = b"/comptime/program\0";
    if !valid_range(size, 1) {
        return -1;
    }
    // SAFETY: the caller's buffer of `*size` bytes.
    unsafe {
        if (*size as usize) < EXE.len() || !valid_range(buf, EXE.len()) {
            *size = EXE.len() as u32;
            return -1;
        }
        core::ptr::copy_nonoverlapping(EXE.as_ptr(), buf.cast::<u8>(), EXE.len());
    }
    0
}
unsafe extern "C" fn gethostname(buf: *mut c_char, len: usize) -> c_int {
    const NAME: &[u8] = b"blaze\0";
    c(|layer| {
        if !valid_range(buf, len) {
            return int!(layer, Err(Errno::Inval));
        }
        if len < NAME.len() {
            return int!(layer,Err(Errno::NameTooLong));
        }
        // SAFETY: `len` writable bytes.
        unsafe { core::ptr::copy_nonoverlapping(NAME.as_ptr(), buf.cast::<u8>(), NAME.len()) };
        0
    })
}
/// No account database: found nothing (std's `home_dir` then reads `HOME`, a recorded
/// variable).
unsafe extern "C" fn getpwuid_r(_: c_uint, _: *mut c_void, _: *mut c_char, _: usize, result: *mut *mut c_void) -> c_int {
    if !valid_range(result, 1) {
        return 22; // EINVAL on both targets.
    }
    // SAFETY: the caller's out pointer.
    unsafe { *result = core::ptr::null_mut() };
    0
}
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

unsafe extern "C" fn clock_gettime(id: c_int, ts: *mut Timespec) -> c_int {
    if !valid_range(ts, 1) {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    c(|layer| match nanos(layer, id) {
        Ok(ns) => {
            // SAFETY: the caller's timespec.
            unsafe { ts.write(Timespec { sec: (ns / 1_000_000_000) as i64, nsec: (ns % 1_000_000_000) as i64 }) };
            0
        }
        Err(errno) => int!(layer,Err(errno)),
    })
}
unsafe extern "C" fn clock_getres(id: c_int, ts: *mut Timespec) -> c_int {
    let system = c(|layer| os(layer));
    let k = consts(system);
    let valid_id = id == k.clock_realtime || (system == Os::Linux && id == 5) || k.clocks_monotonic.contains(&id);
    if !valid_id || (!ts.is_null() && !valid_range(ts, 1)) {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    if !ts.is_null() {
        // SAFETY: the caller's timespec.
        unsafe { ts.write(Timespec { sec: 0, nsec: 1 }) };
    }
    0
}
unsafe extern "C" fn gettimeofday(tv: *mut c_void, tz: *mut c_void) -> c_int {
    if !tz.is_null() {
        if !valid_range(tz.cast::<i32>(), 2) {
            return c(|layer| int!(layer, Err(Errno::Inval)));
        }
        // SAFETY: caller provided timezone (minutes west and DST), report UTC.
        unsafe { tz.cast::<i32>().write_bytes(0, 2) };
    }
    if tv.is_null() {
        return 0;
    }
    if !valid_range(tv.cast::<u8>(), 16) {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    c(|layer| {
        let realtime = consts(os(layer)).clock_realtime;
        match nanos(layer, realtime) {
            Ok(ns) => {
                let (sec, usec) = ((ns / 1_000_000_000) as i64, ((ns % 1_000_000_000) / 1000) as i64);
                // SAFETY: the caller's timeval: `tv_usec` is an i32 on macOS, an i64 on Linux.
                unsafe {
                    tv.cast::<i64>().write_unaligned(sec);
                    match os(layer) {
                        Os::Mac => tv.cast::<u8>().add(8).cast::<i32>().write_unaligned(usec as i32),
                        Os::Linux => tv.cast::<u8>().add(8).cast::<i64>().write_unaligned(usec),
                    }
                }
                0
            }
            Err(errno) => int!(layer,Err(errno)),
        }
    })
}
unsafe extern "C" fn mach_absolute_time() -> u64 {
    // `mach_absolute_time` has no failure value (0 would be a time): an unanswered clock ends
    // the run, as `arc4random_buf` does.
    c(|layer| match nanos(layer, 6) {
        Ok(ns) => ns,
        Err(_) => layer.transport.get().fault(ChildFault::Unanswerable { name: "mach_absolute_time" }),
    })
}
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
        (self.sec as u64).checked_mul(1_000_000_000)
            .and_then(|ns| ns.checked_add(self.nsec as u64))
            .ok_or(Errno::Inval)
    }
}

unsafe extern "C" fn nanosleep(req: *const Timespec, _: *mut Timespec) -> c_int {
    c(|layer| {
        if !valid_range(req, 1) {
            return int!(layer, Err(Errno::Inval));
        }
        // SAFETY: caller supplies a timespec. This layer never interrupts a sleep,
        // so the optional remaining-time output is never written.
        let ns = match unsafe { req.read() }.nanos() {
            Ok(ns) => ns,
            Err(errno) => return int!(layer, Err(errno)),
        };
        let ret = ask(layer, |sys| sys.sleep(ns));
        int!(layer, as_int(layer, ret))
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
    let mut offset = 0;
    while offset < len {
        let size = (len - offset).min(most as usize);
        fill(offset, size as u32).map_err(|errno| (offset, errno))?;
        offset += size;
    }
    Ok(())
}

/// SAFETY: a nonempty output must point to len writable bytes for the whole call.
unsafe fn random_into(layer: &mut Layer, buf: *mut c_void, len: usize) -> Result<(), (usize, Errno)> {
    buffer_range(buf, len).map_err(|errno| (0usize, errno))?;
    random_chunks(len, layer.sys.most_random(), |offset, size| {
        ask(layer, |sys| sys.random(size))?;
        let got = layer.sys.scratch();
        if got.len() != size as usize {
            return Err(Errno::Io);
        }
        // SAFETY: offset + size <= len, and scratch contains exactly size bytes.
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

unsafe extern "C" fn getentropy(buf: *mut c_void, len: usize) -> c_int {
    // SAFETY: getentropy supplies the output buffer.
    c(|layer| int!(layer, if len > 256 {
        Err(Errno::Io)
    } else {
        unsafe { random_into(layer, buf, len) }.map(|()| 0).map_err(|(_, errno)| errno)
    }))
}
unsafe extern "C" fn getrandom(buf: *mut c_void, len: usize, flags: c_uint) -> isize {
    // Linux permits NONBLOCK (1), RANDOM (2) and INSECURE (4), but not
    // RANDOM and INSECURE together.
    if flags & !7 != 0 || flags & 6 == 6 {
        return c(|layer| long!(layer, Err(Errno::Inval)));
    }
    // SAFETY: getrandom supplies the output buffer.
    c(|layer| long!(layer, match unsafe { random_into(layer, buf, len) } {
        Ok(()) => Ok(len as i64),
        Err((0, errno)) => Err(errno),
        Err((written, _)) => Ok(written as i64),
    }))
}
unsafe extern "C" fn arc4random_buf(buf: *mut c_void, len: usize) {
    c(|layer| {
        // SAFETY: arc4random_buf supplies the output buffer.
        if unsafe { random_into(layer, buf, len) }.is_err() {
            // `arc4random_buf` cannot fail: a host that will not answer ends the run.
            layer.transport.get().fault(ChildFault::Unanswerable { name: "arc4random_buf" });
        }
    })
}
unsafe extern "C" fn cc_random(buf: *mut c_void, len: usize) -> c_int {
    // kCCSuccess 0; kCCRNGFailure -4307.
    // SAFETY: CCRandomGenerateBytes supplies the output buffer.
    c(|layer| if unsafe { random_into(layer, buf, len) }.is_ok() { 0 } else { -4307 })
}

// ---- spawned commands ---------------------------------------------------------------------

unsafe extern "C" fn c_pipe(fds: *mut c_int) -> c_int {
    if !valid_range(fds, 2) {
        return c(|layer| int!(layer, Err(Errno::Inval)));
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
        Err(errno) => int!(layer,Err(errno)),
    })
}
unsafe extern "C" fn c_pipe2(fds: *mut c_int, flags: c_int) -> c_int {
    // Linux O_CLOEXEC and O_NONBLOCK. No packet or notification pipes.
    if flags & !(0x80000 | 0x800) != 0 {
        return c(|layer| int!(layer, Err(Errno::Inval)));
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
    let len = count as usize;
    if len > c_int::MAX as usize || (len != 0 && !valid_range(fds, len)) {
        return Err(Errno::Inval);
    }
    Ok(len)
}

unsafe extern "C" fn c_poll(fds: *mut PollFd, count: Nfds, timeout: c_int) -> c_int {
    c(|layer| {
        let len = match poll_count(fds, count) {
            Ok(len) => len,
            Err(errno) => return int!(layer, Err(errno)),
        };
        let mut ready = 0;
        for i in 0..len {
            // SAFETY: the caller supplies len pollfds. Only fd and events are
            // initialized on entry. Never borrow or read the output field.
            unsafe {
                let one = fds.add(i);
                let fd = (*one).fd;
                let events = if fd < 0 { 0 } else { layer.sys.poll_one(Fd(fd), (*one).events) };
                (*one).revents = events;
                ready += (events != 0) as c_int;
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
        match ask(layer, |sys| sys.sleep((timeout as u64).saturating_mul(1_000_000))) {
            Ok(_) => 0,
            Err(errno) => int!(layer, Err(errno)),
        }
    })
}

/// A file actions object holds the layer's handle plus one in its first word.
unsafe extern "C" fn fa_init(actions: *mut u64) -> c_int {
    c(|layer| {
        if !valid_range(actions, 1) {
            return Errno::Inval.code(os(layer));
        }
        let handle = layer.sys.actions_new();
        // SAFETY: the caller's `posix_spawn_file_actions_t` (a pointer on macOS, 80 bytes on
        // Linux): its first word is ours.
        unsafe { actions.write_unaligned(handle as u64 + 1) };
        0
    })
}
unsafe fn handle(actions: *const u64) -> Option<u32> {
    if !valid_range(actions, 1) {
        return None;
    }
    // SAFETY: an object fa_init filled.
    let word = unsafe { actions.read_unaligned() };
    let h = word.checked_sub(1)?;
    if h > u32::MAX as u64 { None } else { Some(h as u32) }
}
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
/// SAFETY: `list` is NULL or a NULL-ended array of C strings.
unsafe fn join(list: *const *const c_char, skip: usize, into: &mut Vec<u8>) using alloc: Alloc<'_> {
    into.clear();
    if list.is_null() {
        return;
    }
    let mut at = 0;
    loop {
        // SAFETY: as the function says.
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
                    // SAFETY: the caller's out pointer.
                    unsafe { pid.write(child as c_int) };
                }
                0
            }
            Err(errno) => errno.code(os(layer)),
        }
    })
}
unsafe extern "C" fn waitpid(pid: c_int, status: *mut c_int, _: c_int) -> c_int {
    if !status.is_null() && !valid_range(status, 1) {
        return c(|layer| int!(layer, Err(Errno::Inval)));
    }
    c(|layer| match layer.sys.waitpid(pid) {
        Ok((child, encoded)) => {
            if !status.is_null() {
                // SAFETY: the caller's out pointer.
                unsafe { status.write(encoded) };
            }
            child
        }
        Err(errno) => int!(layer,Err(errno)),
    })
}
/// `waitid`: std uses it with pidfds only, which this layer has none of.
unsafe extern "C" fn waitid(_: c_int, _: c_uint, _: *mut c_void, _: c_int) -> c_int {
    c(|layer| int!(layer,Err(Errno::Inval)))
}
/// `kill`: signal 0 to the run itself exists; every command already ended (`ESRCH`).
unsafe extern "C" fn kill(pid: c_int, signal: c_int) -> c_int {
    c(|layer| int!(layer,if pid == 2 && signal == 0 { Ok(0) } else { Err(Errno::Srch) }))
}

// ---- threads, signals, sockets ------------------------------------------------------------

unsafe extern "C" fn pthread_create(_: *mut c_void, _: *const c_void, _: *const c_void, _: *mut c_void) -> c_int {
    c(|layer| match ask(layer, |sys| sys.thread()) {
        Ok(_) => Errno::Again.code(os(layer)),
        Err(errno) => errno.code(os(layer)),
    })
}
/// The launcher keeps its own handlers (its watchdog, its fault report): a handler the code
/// installs is accepted and never called; the old action read back is the default.
unsafe extern "C" fn sigaction(_: c_int, _: *const c_void, old: *mut u8) -> c_int {
    c(|layer| {
        if !old.is_null() {
            let size = if os(layer) == Os::Mac { 16 } else { 152 };
            if !valid_range(old, size) {
                return int!(layer, Err(Errno::Inval));
            }
            // SAFETY: the caller's `struct sigaction` of this system.
            unsafe { core::ptr::write_bytes(old, 0, size) };
        }
        0
    })
}
unsafe extern "C" fn signal(_: c_int, _: usize) -> usize {
    0
}
/// Writes `SS_DISABLE` into a `stack_t` (24 bytes on both macOS arm64 and Linux arm64):
/// - macOS arm64: `{ ss_sp: 0..8, ss_size: 8..16, ss_flags: 16..20 }` (`SS_DISABLE = 4`)
/// - Linux arm64: `{ ss_sp: 0..8, ss_flags: 8..12, ss_size: 16..24 }` (`SS_DISABLE = 2`)
///
/// SAFETY: `old` points to 24 writable bytes of the caller's `stack_t`.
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

unsafe extern "C" fn sigaltstack(_: *const c_void, old: *mut u8) -> c_int {
    c(|layer| {
        if !old.is_null() {
            if !valid_range(old, 24) {
                return int!(layer, Err(Errno::Inval));
            }
            // SAFETY: the caller's `stack_t` (24 bytes on both).
            unsafe { write_sigaltstack_old(os(layer), old) };
        }
        0
    })
}
unsafe extern "C" fn c_socket(_: c_int, _: c_int, _: c_int) -> c_int {
    c(|layer| {
        let ret = ask(layer, |sys| sys.socket());
        int!(layer,ret.and(Err(Errno::Perm)))
    })
}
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
/// A socket call on a descriptor: none of the run's is a socket.
unsafe extern "C" fn sock_fd(fd: c_int) -> c_int {
    c(|layer| int!(layer,Err(if layer.sys.is_open(Fd(fd)) { Errno::NotSock } else { Errno::BadF })))
}
unsafe extern "C" fn sock_fd_l(fd: c_int) -> isize {
    c(|layer| long!(layer,Err(if layer.sys.is_open(Fd(fd)) { Errno::NotSock } else { Errno::BadF })))
}

// ---- memory -------------------------------------------------------------------------------

unsafe extern "C" fn c_mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, off: i64) -> *mut c_void {
    c(|layer| match mmap_allowed(os(layer), prot, flags, fd).and_then(|()| {
        // The Darwin backend allocates anonymous VM directly and cannot
        // delegate invalid lengths or file offsets to libc.
        if len == 0 || len > isize::MAX as usize || off != 0 { Err(Errno::Inval) } else { Ok(()) }
    }) {
        // SAFETY: the real `mmap`, with arguments the check admitted (anonymous, private, no
        // fixed address, no execution).
        Ok(()) => unsafe { (layer.real.mmap)(addr, len, prot, flags, fd, off) },
        Err(errno) => {
            if errno == Errno::Perm { let _ = ask(layer, |sys| sys.denied(b"mmap", errno)); }
            set_errno(layer, errno);
            usize::MAX as *mut c_void
        }
    })
}
unsafe extern "C" fn c_mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int {
    c(|layer| match mprotect_allowed(prot).and_then(|()| {
        let page = layer_page(layer) as usize;
        if page == 0 || addr as usize % page != 0 || !valid_range(addr.cast::<u8>(), len) {
            Err(Errno::Inval)
        } else {
            Ok(())
        }
    }) {
        // SAFETY: the real `mprotect`, without PROT_EXEC.
        Ok(()) => unsafe { (layer.real.mprotect)(addr, len, prot) },
        Err(errno) => {
            if errno == Errno::Perm { let _ = ask(layer, |sys| sys.denied(b"mprotect", errno)); }
            int!(layer,Err(errno))
        }
    })
}

// ---- the machine's own facts ---------------------------------------------------------------

/// One processor, the real page size (`Limits::page`), no other limit known.
unsafe extern "C" fn sysconf(name: c_int) -> c_long {
    c(|layer| {
        let k = consts(os(layer));
        if name == k.sc_pagesize {
            layer_page(layer) as c_long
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
unsafe extern "C" fn sched_getaffinity(_: c_int, size: usize, mask: *mut u8) -> c_int {
    c(|layer| {
        if size == 0 || !valid_range(mask, size) {
            return int!(layer,Err(Errno::Inval));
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
unsafe extern "C" fn sysctlbyname(_: *const c_char, _: *mut c_void, _: *mut usize, _: *mut c_void, _: usize) -> c_int {
    c(|layer| int!(layer,Err(Errno::NoEnt)))
}
/// `getauxval`: the page size; the hardware capabilities 0 (the baseline, as above).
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
        c(|layer| int!(layer, if option == 15 { Ok(0) } else { Err(Errno::Inval) }))
    }

    /// # Safety
    /// Caller provides the arguments required by the selected Linux syscall,
    /// including readable futex words/timeouts and writable random buffers.
    #[cfg_attr(all(feature = "export-c-abi", target_os = "linux", not(test)), unsafe(no_mangle))]
    pub unsafe extern "C" fn syscall(number: c_long, mut args: ...) -> c_long {
        match number {
            GETTID => 2,
            GETRANDOM => {
                // SAFETY: Linux getrandom(buf, size, flags).
                unsafe {
                    getrandom(args.next_arg::<*mut c_void>(), args.next_arg::<usize>(), args.next_arg::<c_uint>()) as c_long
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
                            if !valid_range(word, 1) {
                                return long!(layer, Err(Errno::Inval)) as c_long;
                            }
                            // SAFETY: the caller supplies an aligned, initialized futex word.
                            if unsafe { word.read_volatile() } != expected {
                                return long!(layer, Err(Errno::Again)) as c_long;
                            }
                            if timeout.is_null() {
                                layer.transport.get().fault(ChildFault::Sys(Fault::Deadlock));
                            }
                            if !valid_range(timeout, 1) {
                                return long!(layer, Err(Errno::Inval)) as c_long;
                            }
                            // WAIT is relative. WAIT_BITSET is absolute, with
                            // FUTEX_CLOCK_REALTIME (256) selecting the wall clock.
                            let id = if op & 256 != 0 { 0 } else { 1 };
                            // SAFETY: the caller supplies a readable timespec.
                            let ts = unsafe { timeout.read() };
                            if let Err(errno) = sleep_on(layer, id, op & !128 != 0, ts) {
                                return long!(layer, Err(errno)) as c_long;
                            }
                            // SAFETY: Real::errno returns the writable Linux errno slot.
                            unsafe { *(layer.real.errno)() = 110 }; // ETIMEDOUT
                            -1
                        })
                    }
                    _ => c(|layer| long!(layer, Err(Errno::NoSys)) as c_long),
                }
            }
            _ => c(|layer| long!(layer, Err(Errno::NoSys)) as c_long),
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
        let malformed = u32::MAX as u64 + 2;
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
            assert_eq!(len as usize, b"/comptime/program\0".len());
            assert_eq!(super::mach_timebase_info(core::ptr::null_mut()), 4);
        }
    }
}
