//! Mach messages between the harness browser host (crates/harness/harness-browser) and the app (harness-native): the
//! one channel that can carry an IOSurface from one process to another (a Unix socket cannot carry a Mach port).
//!
//! - The host checks in a bootstrap service ([`RecvPort::check_in`], name from `harness_proto::browser::service_name`);
//!   the app looks it up ([`SendRight::look_up`]), makes a receive port of its own ([`RecvPort::new`]) and sends the host
//!   a send right to it in its first message. From then on each side sends to the other's port.
//! - A message is bytes (one CBOR value; the caller's) and up to [`MAX_PORTS`] send rights ([`SendRight::send`]). The
//!   layout is [`codec`]'s, a sans-IO encoder and decoder of the buffer, so the framing is tested without a kernel.
//! - [`iosurface`] turns an IOSurface into a send right and back (`IOSurfaceCreateMachPort`,
//!   `IOSurfaceLookupFromMachPort`).
//! - [`Source`] drains a receive port on the main dispatch queue (a `DISPATCH_SOURCE_TYPE_MACH_RECV` source), so the
//!   app's and the host's messages are handled on their main threads, where AppKit, Metal's textures and CEF's UI
//!   thread are, with no thread of ours blocking in the kernel.
//!
//! Driver over Mach, bootstrap, libdispatch and IOSurface: every call here is an FFI call into libsystem or a
//! framework, and the one piece of logic, the message layout, is the sans-IO [`codec`]. Memory comes from the caller:
//! A standalone receive copies its body. A dispatch source lends each handler the bytes in its receive buffer.
//!
//! Private interfaces (rule macos-private-apis): `bootstrap_check_in` for a name no launchd plist declares is
//! undocumented, and wins over the alternatives: XPC's mach services need a launchd job, global IOSurfaces
//! (`kIOSurfaceIsGlobal`, deprecated) are readable by any process of any user, and passing ports to a spawned child
//! (`posix_spawnattr_setspecialport_np`) only reaches a child, while the app is no child of the host. Chromium's own
//! `MachPortRendezvousServer` checks in a dynamic name the same way. `tests::symbols_resolve` fails naming any symbol an
//! OS update removed.
//!
//! Sends never block: they carry `MACH_SEND_TIMEOUT` 0, so a receiver that stopped draining makes a send fail
//! [`SendError::Full`] (the host drops that frame) instead of stalling the sender's main thread. Each receive port's queue
//! is [`QUEUE_LIMIT`] deep.
#![cfg(target_vendor = "apple")]
#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

use core::ffi::{CStr, c_char, c_int, c_void};

use blaze_own::{ABox, Alloc, AllocFailure, Box, DropWith, FixedVec, LinearGuard, OsStr, cap::Vec, take_option};
use blaze_text::{Put, Show, Writes};

pub mod codec;
pub mod iosurface;

/// A static C string for Apple framework names and loader symbols.
/// Reject interior NULs at compile time.
#[macro_export]
macro_rules! c_str {
    ($text:literal) => {{
        const NAME: &::core::ffi::CStr = match ::core::ffi::CStr::from_bytes_with_nul(
            concat!($text, "\0").as_bytes(),
        ) {
            Ok(name) => name,
            Err(_) => c"",
        };
        // An interior NUL can only occur in a nonempty literal. Reject that
        // case during type checking, before the empty name could escape.
        const _: [(); concat!($text).len()] = [(); NAME.to_bytes().len()];
        NAME
    }};
}

type MachPort = u32;
type KernReturn = c_int;

/// The most port rights one message carries (a ring's slots, with room).
pub const MAX_PORTS: usize = 8;
/// The most bytes one message carries.
pub const MAX_BODY: usize = 256 << 10;
/// Messages a receive port queues before a send to it fails [`SendError::Full`] (`MACH_PORT_QLIMIT_MAX`).
pub const QUEUE_LIMIT: u32 = 1024;
/// The most messages one [`Source`] callback drains before it returns to the queue (dispatch calls it again while more
/// wait), so one busy sender cannot starve the main thread.
const DRAIN_MAX: usize = 256;
/// bootstrap's `name_t`: a service name and its NUL (`BOOTSTRAP_MAX_NAME_LEN`, servers/bootstrap_defs.h).
const BOOTSTRAP_MAX_NAME_LEN: usize = 128;

const KERN_SUCCESS: KernReturn = 0;
const MACH_PORT_NULL: MachPort = 0;
const MACH_PORT_RIGHT_RECEIVE: c_int = 1;
const MACH_MSG_TYPE_MAKE_SEND: u32 = 20;
const MACH_PORT_LIMITS_INFO: c_int = 1;
const MACH_SEND_MSG: c_int = 0x1;
const MACH_RCV_MSG: c_int = 0x2;
const MACH_SEND_TIMEOUT: c_int = 0x10;
const MACH_RCV_TIMEOUT: c_int = 0x100;
const MACH_SEND_TIMED_OUT: KernReturn = 0x1000_0004;
const MACH_SEND_INVALID_DEST: KernReturn = 0x1000_0003;
const MACH_RCV_TIMED_OUT: KernReturn = 0x1000_4003;
const MACH_RCV_BODY_ERROR: KernReturn = 0x1000_400c;
const MACH_MSG_MASK: KernReturn = 0x0000_3e00;
const BOOTSTRAP_NOT_PRIVILEGED: KernReturn = 1100;
const BOOTSTRAP_UNKNOWN_SERVICE: KernReturn = 1102;
const BOOTSTRAP_SERVICE_ACTIVE: KernReturn = 1103;

// SAFETY: Darwin Mach and bootstrap declarations use 32-bit port names and return codes.
unsafe extern "C" {
    #[link_name = "mach_task_self_"]
    static MACH_TASK_SELF: MachPort;
    #[link_name = "bootstrap_port"]
    static BOOTSTRAP_PORT: MachPort;
    fn mach_port_allocate(task: MachPort, right: c_int, name: *mut MachPort) -> KernReturn;
    fn mach_port_insert_right(task: MachPort, name: MachPort, poly: MachPort, poly_type: u32) -> KernReturn;
    fn mach_port_deallocate(task: MachPort, name: MachPort) -> KernReturn;
    fn mach_port_mod_refs(task: MachPort, name: MachPort, right: c_int, delta: c_int) -> KernReturn;
    fn mach_port_set_attributes(task: MachPort, name: MachPort, flavor: c_int, info: *mut c_int, count: u32) -> KernReturn;
    fn mach_msg(msg: *mut c_void, option: c_int, send_size: u32, rcv_size: u32, rcv_name: MachPort, timeout: u32, notify: MachPort) -> KernReturn;
    fn mach_msg_destroy(msg: *mut c_void);
    fn pthread_main_np() -> c_int;
    // servers/bootstrap.h: undocumented for names launchd does not know (see the module doc).
    fn bootstrap_check_in(bp: MachPort, service_name: *const c_char, sp: *mut MachPort) -> KernReturn;
    fn bootstrap_look_up(bp: MachPort, service_name: *const c_char, sp: *mut MachPort) -> KernReturn;
    fn mach_error_string(kr: KernReturn) -> *const c_char;
}

fn task() -> MachPort {
    // SAFETY: a process-lifetime constant libsystem sets before main.
    unsafe { MACH_TASK_SELF }
}

/// A `kern_return_t` a Mach call gave; its text is the kernel's words (`mach_error_string`) and the code in hex.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Kern(pub i32);

impl Show for Kern {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        // SAFETY: mach_error_string accepts any kernel return code.
        let ptr = unsafe { mach_error_string(self.0) };
        if ptr.is_null() {
            out.str("unknown Mach error");
        } else {
            // SAFETY: a non-null result points to a static NUL-terminated string.
            let words = unsafe { CStr::from_ptr(ptr) };
            out.show(OsStr::from_bytes(words.to_bytes()));
        }
        out.str(" (0x").hex(u32::from_ne_bytes(self.0.to_ne_bytes())).str(")");
    }
}

/// Why a Mach call failed, naming the call and the port, with the kernel's words. A bootstrap error does not repeat
/// the service's name: the caller passed it and names it in its own context.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// The bootstrap service name holds a NUL at byte `at`.
    NameNul { at: usize },
    /// The bootstrap service name is `len` bytes, past `name_t`'s 127 and its NUL.
    NameTooLong { len: usize },
    /// `mach_port_allocate(receive)` refused.
    Allocate { kr: Kern },
    /// `mach_port_set_attributes(qlimit QUEUE_LIMIT)` on `port` refused.
    QueueLimit { port: u32, kr: Kern },
    /// `bootstrap_check_in`: another process already serves the name.
    CheckInActive,
    /// `bootstrap_check_in`: this process is in another bootstrap namespace than its launchd session.
    CheckInNotPrivileged,
    /// `bootstrap_check_in` refused for another reason.
    CheckIn { kr: Kern },
    /// `bootstrap_look_up`: no process serves the name.
    LookUpUnknown,
    /// `bootstrap_look_up` refused for another reason.
    LookUp { kr: Kern },
    /// Bootstrap reported success without transferring a usable port name.
    InvalidBootstrapPort { name: u32 },
    /// `mach_port_insert_right(make send)` on `port` refused.
    MakeSend { port: u32, kr: Kern },
    /// `mach_msg(receive)` on `port` refused.
    Receive { port: u32, kr: Kern },
    /// A message on `port` is not one of harness's.
    Message { port: u32, why: codec::DecodeError },
    /// A receive on `port` had no memory for its buffer or the message's body.
    NoMemory { port: u32, why: AllocFailure },
    /// `dispatch_source_create(mach recv)` for `port` returned NULL.
    DispatchSource { port: u32 },
    /// The dispatch context holds thread-local resources.
    OffMainThread { port: u32 },
    /// `IOSurfaceCreateMachPort` returned an invalid port name.
    SurfacePort,
    /// `IOSurfaceLookupFromMachPort(port)` found no surface with representable dimensions.
    SurfaceLookup { port: u32 },
}

impl Show for Error {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Self::NameNul { at } => _ = out.str("the bootstrap service name has a NUL at byte ").int(at),
            Self::InvalidBootstrapPort { name } => _ = out.str("bootstrap returned invalid port name ").int(name),
            Self::NameTooLong { len } => {
                out.str("the bootstrap service name is ").int(len).str(" bytes, past bootstrap's ").int(BOOTSTRAP_MAX_NAME_LEN - 1);
            }
            Self::Allocate { kr } => _ = out.str("mach_port_allocate(receive): ").show(&kr),
            Self::QueueLimit { port, kr } => {
                out.str("mach_port_set_attributes(qlimit ").int(QUEUE_LIMIT).str(") on port ").int(port).str(": ").show(&kr);
            }
            Self::CheckInActive => {
                out.str("the bootstrap service is already served by another process (another harness browser host for this HARNESS_HOME is running)");
            }
            Self::CheckInNotPrivileged => {
                out.str("bootstrap_check_in: not privileged (this process is in another bootstrap namespace than its launchd session; start the daemon from the logged-in session, not over ssh)");
            }
            Self::CheckIn { kr } => _ = out.str("bootstrap_check_in: ").show(&kr),
            Self::LookUpUnknown => {
                out.str("the bootstrap service is not served (the harness browser host is not running, or runs in another bootstrap namespace)");
            }
            Self::LookUp { kr } => _ = out.str("bootstrap_look_up: ").show(&kr),
            Self::MakeSend { port, kr } => _ = out.str("mach_port_insert_right(make send) on port ").int(port).str(": ").show(&kr),
            Self::Receive { port, kr } => _ = out.str("mach_msg(receive) on port ").int(port).str(": ").show(&kr),
            Self::Message { port, why } => _ = out.str("a message on port ").int(port).str(": ").show(&why),
            Self::NoMemory { port, why } => {
                out.str("a receive on port ").int(port).str(" had no memory: ").str(why.what()).str(" refused");
            }
            Self::DispatchSource { port } => _ = out.str("dispatch_source_create(mach recv) for port ").int(port).str(" returned NULL"),
            Self::OffMainThread { port } => _ = out.str("a dispatch source for port ").int(port).str(" must be created on the main thread"),
            Self::SurfacePort => _ = out.str("IOSurfaceCreateMachPort returned an invalid port name"),
            Self::SurfaceLookup { port } => _ = out.str("IOSurfaceLookupFromMachPort(port ").int(port).str(") found no surface with u32 dimensions"),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap` in tests: the same text.
impl core::fmt::Debug for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl core::error::Error for Error {}

/// Why a send failed. Nothing was sent in any case.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The receiver's queue is full (it stopped draining).
    Full,
    /// The receiver is gone (its receive right was destroyed), and nothing will be sent to it.
    Dead,
    /// The sender holds no send right to a receiver yet (the other side has not linked).
    NoRight,
    /// The message is `body` bytes and `ports` rights, over [`MAX_BODY`] or [`MAX_PORTS`].
    TooBig { body: usize, ports: usize },
    /// No memory to lay the message out in.
    NoMemory { why: AllocFailure },
    /// `mach_msg(send)` to `port` refused for another reason.
    Kernel { port: u32, kr: Kern },
}

impl Show for SendError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Self::Full => _ = out.str("the receiver's Mach queue is full (it is not draining)"),
            Self::Dead => _ = out.str("the receiver's Mach port is dead (its process ended or dropped it)"),
            Self::NoRight => _ = out.str("no send right to the receiver is held (the other side has not linked)"),
            Self::TooBig { body, ports } => {
                out.str("a Mach message of ")
                    .int(body)
                    .str(" bytes and ")
                    .int(ports)
                    .str(" ports is over the limit (")
                    .int(MAX_BODY)
                    .str(" bytes, ")
                    .int(MAX_PORTS)
                    .str(" ports)");
            }
            Self::NoMemory { why } => _ = out.str("no memory to lay out a Mach message: ").str(why.what()).str(" refused"),
            Self::Kernel { port, kr } => _ = out.str("mach_msg(send) to port ").int(port).str(": ").show(&kr),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl core::fmt::Display for SendError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `assert_eq!` and `unwrap` in tests: the same text.
impl core::fmt::Debug for SendError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl core::error::Error for SendError {}

/// A receive right this process owns (destroyed on drop).
pub struct RecvPort(MachPort);

/// A send right this process owns (its reference released on drop).
pub struct SendRight(MachPort);

/// A standalone receive owns the body. A dispatch handler borrows it until the next receive.
pub struct Msg<B = Vec<u8>> {
    pub body: B,
    pub ports: FixedVec<SendRight, MAX_PORTS>,
}

impl<'a> DropWith<Alloc<'a>> for Msg {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.body.drop_with(alloc);
    }
}

/// `service` as bootstrap's `name_t`: its bytes and a NUL, refused naming the NUL or the length.
fn name_t(service: &str) -> Result<[u8; BOOTSTRAP_MAX_NAME_LEN], Error> {
    let bytes = service.as_bytes();
    if let Some(at) = bytes.iter().position(|&b| b == 0) {
        return Err(Error::NameNul { at });
    }
    if bytes.len() >= BOOTSTRAP_MAX_NAME_LEN {
        return Err(Error::NameTooLong { len: bytes.len() });
    }
    let mut name = [0u8; BOOTSTRAP_MAX_NAME_LEN];
    for (dst, &src) in name.iter_mut().zip(bytes) {
        *dst = src;
    }
    Ok(name)
}

fn set_qlimit(port: MachPort) -> Result<(), Error> {
    // The kernel reads this natural_t through an integer_t pointer.
    let mut limit = c_int::from_ne_bytes(QUEUE_LIMIT.to_ne_bytes());
    // SAFETY: MACH_PORT_LIMITS_INFO takes one natural_t (mach_port_limits_t { mpl_qlimit }).
    let kr = unsafe { mach_port_set_attributes(task(), port, MACH_PORT_LIMITS_INFO, &mut limit, 1) };
    if kr != KERN_SUCCESS {
        return Err(Error::QueueLimit { port, kr: Kern(kr) });
    }
    Ok(())
}

impl RecvPort {
    /// A new receive port, [`QUEUE_LIMIT`] deep.
    pub fn new() -> Result<Self, Error> {
        let mut name = MACH_PORT_NULL;
        // SAFETY: out-pointer to a local.
        let kr = unsafe { mach_port_allocate(task(), MACH_PORT_RIGHT_RECEIVE, &mut name) };
        if kr != KERN_SUCCESS {
            return Err(Error::Allocate { kr: Kern(kr) });
        }
        let port = Self(name);
        set_qlimit(name)?;
        Ok(port)
    }

    /// Check in bootstrap service `service`: its receive right, which only this process then holds. Fails when another
    /// process already serves it (another host for the same `HARNESS_HOME`) or launchd refuses; the caller names the
    /// service.
    pub fn check_in(service: &str) -> Result<Self, Error> {
        let c = name_t(service)?;
        let mut name = MACH_PORT_NULL;
        // SAFETY: a NUL-terminated name_t and an out-pointer to a local; bootstrap_port is libsystem's, set before main.
        let kr = unsafe { bootstrap_check_in(BOOTSTRAP_PORT, c.as_ptr().cast(), &mut name) };
        match kr {
            KERN_SUCCESS if name == MACH_PORT_NULL || name == u32::MAX => Err(Error::InvalidBootstrapPort { name }),
            KERN_SUCCESS => {
                let port = Self(name);
                set_qlimit(name)?;
                Ok(port)
            }
            BOOTSTRAP_SERVICE_ACTIVE => Err(Error::CheckInActive),
            BOOTSTRAP_NOT_PRIVILEGED => Err(Error::CheckInNotPrivileged),
            kr => Err(Error::CheckIn { kr: Kern(kr) }),
        }
    }

    /// A send right to this port, to hand to the other side.
    pub fn make_send(&self) -> Result<SendRight, Error> {
        // SAFETY: inserting a send right for a receive right we hold, under the same name.
        let kr = unsafe { mach_port_insert_right(task(), self.0, self.0, MACH_MSG_TYPE_MAKE_SEND) };
        if kr != KERN_SUCCESS {
            return Err(Error::MakeSend { port: self.0, kr: Kern(kr) });
        }
        Ok(SendRight(self.0))
    }

    /// The next message, waiting at most `timeout_ms` (0: only what is queued now). `Ok(None)`: none came by then.
    /// The receive buffer and the body are both in `alloc` (a drain loop keeps one buffer: [`Self::recv_with`]).
    pub fn recv(&self, timeout_ms: u32) -> Result<Option<Msg>, Error> using alloc: Alloc<'_> {
        let buf = codec::RecvBuf::new().map_err(|why| Error::NoMemory { port: self.0, why })?;
        let mut buf = LinearGuard::new(buf, move |buf: codec::RecvBuf| buf.drop_with(alloc));
        self.recv_with(&mut buf, timeout_ms).and_then(|message| {
            message.map(|Msg { body, ports }| {
                let body = Vec::try_from_slice(body).map_err(|why| Error::NoMemory { port: self.0, why })?;
                Ok(Msg { body, ports })
            }).transpose()
        })
    }

    /// Borrow the received bytes from the drain loop's buffer until the next receive.
    pub fn recv_with<'a>(&self, buf: &'a mut codec::RecvBuf, timeout_ms: u32) -> Result<Option<Msg<&'a [u8]>>, Error> {
        let raw = buf.as_mut_ptr();
        let capacity = u32::try_from(codec::RecvBuf::LEN).unwrap_or(u32::MAX);
        // SAFETY: buf is RecvBuf::LEN bytes, 8-aligned, and the kernel writes at most that (it refuses a larger message).
        let kr = unsafe { mach_msg(raw, MACH_RCV_MSG | MACH_RCV_TIMEOUT, 0, capacity, self.0, timeout_ms, MACH_PORT_NULL) };
        match kr {
            KERN_SUCCESS => {}
            MACH_RCV_TIMED_OUT => return Ok(None),
            kr if kr & !MACH_MSG_MASK == MACH_RCV_BODY_ERROR => {
                // SAFETY: this receive error delivers a partial message with the
                // successfully transferred resources still owned by the receiver.
                unsafe { mach_msg_destroy(raw) };
                return Err(Error::Receive { port: self.0, kr: Kern(kr) });
            }
            kr => return Err(Error::Receive { port: self.0, kr: Kern(kr) }),
        }
        let message = LinearGuard::new(raw, |raw| {
            // SAFETY: the kernel delivered a whole message. Until decode
            // succeeds no rights have been adopted and no body borrow escapes.
            unsafe { mach_msg_destroy(raw) };
        });
        let d = buf.decode().map_err(|why| Error::Message { port: self.0, why })?;
        let _ = LinearGuard::dismiss(message);
        // Only send rights remain. Guard the unclaimed tail until every
        // name has moved into an owning SendRight.
        let mut names = LinearGuard::new(d.ports.as_slice(), |names: &[u32]| {
            for &name in names {
                drop(SendRight(name));
            }
        });
        let n = names.len();
        let mut ports = FixedVec::new();
        while let Some((&name, rest)) = (*names).split_first() {
            *names = rest;
            let right = SendRight(name);
            ports.push(right).map_err(|_| Error::Message { port: self.0, why: codec::DecodeError::Descriptors { n } })?;
        }
        Ok(Some(Msg { body: d.body, ports }))
    }

    #[must_use]
    pub fn raw(&self) -> u32 {
        self.0
    }
}

impl Drop for RecvPort {
    fn drop(&mut self) {
        // SAFETY: we own one receive right under this name; dropping it makes senders' rights dead names.
        unsafe { mach_port_mod_refs(task(), self.0, MACH_PORT_RIGHT_RECEIVE, -1) };
    }
}

impl SendRight {
    /// Look up bootstrap service `service`. Fails when no process serves it (the host is not running); the caller
    /// names the service.
    pub fn look_up(service: &str) -> Result<Self, Error> {
        let c = name_t(service)?;
        let mut name = MACH_PORT_NULL;
        // SAFETY: c is a NUL-terminated name_t, name is writable, and libsystem initialized bootstrap_port.
        let kr = unsafe { bootstrap_look_up(BOOTSTRAP_PORT, c.as_ptr().cast(), &mut name) };
        match kr {
            KERN_SUCCESS if name == MACH_PORT_NULL || name == u32::MAX => Err(Error::InvalidBootstrapPort { name }),
            KERN_SUCCESS => Ok(Self(name)),
            BOOTSTRAP_UNKNOWN_SERVICE => Err(Error::LookUpUnknown),
            kr => Err(Error::LookUp { kr: Kern(kr) }),
        }
    }

    /// Send `body` and `ports` (each send right copied: the caller keeps its own, dropped as usual), laid out in
    /// `alloc` (scratch: freed when this returns; a frame is the right one). Never blocks.
    pub fn send(&self, body: &[u8], ports: &[&SendRight], alloc: Alloc<'_>) -> Result<(), SendError> {
        let mut names: FixedVec<u32, MAX_PORTS> = FixedVec::new();
        for p in ports {
            names.push(p.0).map_err(|_| SendError::TooBig { body: body.len(), ports: ports.len() })?;
        }
        let buf = with alloc = alloc { codec::encode(self.0, &names, body) }?;
        let mut buf = LinearGuard::new(buf, move |buf: Vec<u32>| buf.drop_with(alloc));
        // The size mach_msg takes is in bytes; the buffer is words.
        let size = u32::try_from(core::mem::size_of_val(buf.as_slice()))
            .map_err(|_| SendError::TooBig { body: body.len(), ports: ports.len() })?;
        // SAFETY: buf is a whole message codec::encode laid out (header, body count, descriptors, bytes), 4-aligned.
        let kr = unsafe { mach_msg(buf.as_mut_ptr().cast(), MACH_SEND_MSG | MACH_SEND_TIMEOUT, size, 0, MACH_PORT_NULL, 0, MACH_PORT_NULL) };
        match kr {
            KERN_SUCCESS => Ok(()),
            MACH_SEND_TIMED_OUT => Err(SendError::Full),
            MACH_SEND_INVALID_DEST => Err(SendError::Dead),
            kr => Err(SendError::Kernel { port: self.0, kr: Kern(kr) }),
        }
    }

    /// Take ownership of a send right named `raw` (one reference).
    ///
    /// # Safety
    /// SAFETY: `raw` names a send right of this task whose reference the caller gives up.
    #[must_use]
    pub unsafe fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    #[must_use]
    pub fn raw(&self) -> u32 {
        self.0
    }
}

impl Drop for SendRight {
    fn drop(&mut self) {
        if self.0 != MACH_PORT_NULL {
            // SAFETY: we own one user reference to this send right (or dead name).
            unsafe { mach_port_deallocate(task(), self.0) };
        }
    }
}

// ---------------------------------------------------------------- a receive port on the main queue

// SAFETY: libdispatch uses opaque object pointers and C callbacks with a single context pointer.
unsafe extern "C" {
    #[link_name = "_dispatch_source_type_mach_recv"]
    static DISPATCH_SOURCE_TYPE_MACH_RECV: c_void;
    #[link_name = "_dispatch_main_q"]
    static DISPATCH_MAIN_Q: c_void;
    fn dispatch_source_create(kind: *const c_void, handle: usize, mask: usize, queue: *const c_void) -> *mut c_void;
    fn dispatch_set_context(object: *mut c_void, context: *mut c_void);
    fn dispatch_source_set_event_handler_f(source: *mut c_void, handler: extern "C" fn(*mut c_void));
    fn dispatch_source_set_cancel_handler_f(source: *mut c_void, handler: extern "C" fn(*mut c_void));
    fn dispatch_resume(object: *mut c_void);
    fn dispatch_source_cancel(source: *mut c_void);
    fn dispatch_release(object: *mut c_void);
}

/// What a [`Source`] hands each message to, or the error that ended its port; boxed in the source's `Alloc<'static>`
/// (dispatch frees the context after the [`Source`] is dropped, so the allocator must outlive any borrow).
pub type Handler = ABox<'static, dyn for<'a> FnMut(Result<Msg<&'a [u8]>, Error>)>;

struct Ctx {
    port: RecvPort,
    buf: Option<codec::RecvBuf>,
    handler: Handler,
    /// The buffer and its context box share this grant until dispatch cancels the source.
    alloc: Alloc<'static>,
}

impl Drop for Ctx {
    fn drop(&mut self) {
        take_option(&mut self.buf).drop_with(self.alloc);
    }
}

// The non-unwinding C ABI aborts on panic. Dispatch must never resume a
// partially mutated FnMut or retry a partially destroyed context.
extern "C" fn on_event(ctx: *mut c_void) {
    if ctx.is_null() {
        return;
    }
    // SAFETY: dispatch serializes events on the main queue and keeps
    // this Box<Ctx> alive until cancellation after the final event.
    let ctx = unsafe { &mut *ctx.cast::<Ctx>() };
    // Once cancellation takes the buffer there is nothing left to drain.
    let Some(buf) = ctx.buf.as_mut() else { return };
    for _ in 0..DRAIN_MAX {
        match ctx.port.recv_with(buf, 0) {
            Ok(Some(m)) => (ctx.handler)(Ok(m)),
            Ok(None) => return,
            Err(e) => return (ctx.handler)(Err(e)),
        }
    }
}

extern "C" fn on_cancel(ctx: *mut c_void) {
    if ctx.is_null() {
        return;
    }
    let ctx = ctx.cast::<Ctx>();
    // SAFETY: cancellation runs once after the final event. The pointer
    // and embedded allocator are the pair from into_raw_with_allocator.
    drop(unsafe { Box::from_raw_in(ctx, (*ctx).alloc) });
}

/// A receive port drained on the main dispatch queue: `handler` gets each message there. Dropping it cancels the
/// source, and the port is destroyed once dispatch has run its last callback.
pub struct Source(*mut c_void);

impl Source {
    /// Drain `port` on the main queue. The handler runs on the main thread, so it may touch AppKit, Metal objects made
    /// there, and CEF's UI-thread objects. The context keeps the allocator for the buffer and its own box.
    pub fn on_main_queue(port: RecvPort, handler: Handler, alloc: Alloc<'static>) -> Result<Self, Error> {
        let raw = port.raw();
        // Neither the handler nor its allocator needs to be Send. Dispatch
        // invokes and drops both on the main queue.
        // SAFETY: pthread_main_np takes no arguments and inspects the calling thread.
        if unsafe { pthread_main_np() } != 1 {
            return Err(Error::OffMainThread { port: raw });
        }
        let handle = usize::try_from(raw).map_err(|_| Error::DispatchSource { port: raw })?;
        let buf = with alloc = alloc { codec::RecvBuf::new() }.map_err(|why| Error::NoMemory { port: raw, why })?;
        let ctx = Ctx { port, buf: Some(buf), handler, alloc };
        let ctx = Box::try_new_in(ctx, alloc).map_err(|refused| Error::NoMemory { port: raw, why: refused.why })?;
        // SAFETY: dispatch's mach-receive source type and main queue are libdispatch statics; `raw` is our receive right.
        let src = unsafe { dispatch_source_create(&raw const DISPATCH_SOURCE_TYPE_MACH_RECV, handle, 0, &raw const DISPATCH_MAIN_Q) };
        if src.is_null() {
            return Err(Error::DispatchSource { port: raw });
        }
        let (ctx, _) = Box::into_raw_with_allocator(ctx); // freed in on_cancel through ctx.alloc
        // SAFETY: src is a fresh, suspended source; ctx lives until on_cancel frees it.
        unsafe {
            dispatch_set_context(src, ctx.cast());
            dispatch_source_set_event_handler_f(src, on_event);
            dispatch_source_set_cancel_handler_f(src, on_cancel);
            dispatch_resume(src);
        }
        Ok(Self(src))
    }
}

impl Drop for Source {
    fn drop(&mut self) {
        // SAFETY: our one reference to a resumed source; cancel then release (the context is freed by on_cancel).
        unsafe {
            dispatch_source_cancel(self.0);
            dispatch_release(self.0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::LinearGuard;

    /// Every private or undocumented symbol this crate calls still resolves (rule macos-private-apis).
    #[test]
    fn symbols_resolve() {
        // SAFETY: Darwin dlsym accepts a loader handle and a C string.
        unsafe extern "C" {
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
        }
        // Darwin compares this sentinel by address. It names no allocation.
        const RTLD_DEFAULT: *mut c_void = core::ptr::without_provenance_mut((-2isize) as usize);
        for sym in [
            crate::c_str!("bootstrap_check_in"),
            crate::c_str!("bootstrap_look_up"),
            crate::c_str!("_dispatch_source_type_mach_recv"),
            crate::c_str!("IOSurfaceCreateMachPort"),
            crate::c_str!("IOSurfaceLookupFromMachPort"),
        ] {
            // SAFETY: dlsym with RTLD_DEFAULT and a NUL-terminated name.
            let p = unsafe { dlsym(RTLD_DEFAULT, sym.as_ptr()) };
            assert!(!p.is_null(), "harness-mach: the symbol {sym:?} no longer resolves on this macOS");
        }
    }

    #[test]
    fn a_message_crosses_a_port_with_a_right() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = RecvPort::new().unwrap();
        let b = RecvPort::new().unwrap();
        let to_a = a.make_send().unwrap();
        let to_b = b.make_send().unwrap();
        to_a.send(b"hello", &[&to_b], alloc).unwrap();
        let m = with alloc = alloc { a.recv(1000) }.unwrap().expect("the message");
        let m = LinearGuard::new(m, move |msg: Msg| msg.drop_with(alloc));
        assert_eq!(m.body.as_slice(), b"hello");
        assert_eq!(m.ports.len(), 1);
        m.ports[0].send(b"back", &[], alloc).unwrap();
        let reply = with alloc = alloc { b.recv(1000) }.unwrap().expect("the reply");
        let reply = LinearGuard::new(reply, move |msg: Msg| msg.drop_with(alloc));
        assert_eq!(reply.body.as_slice(), b"back");
        if let Some(extra) = (with alloc = alloc { a.recv(0) }).unwrap() {
            extra.drop_with(alloc);
            panic!("unexpected message");
        }
    }

    #[test]
    fn a_dead_receiver_is_dead() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = RecvPort::new().unwrap();
        let to_a = a.make_send().unwrap();
        drop(a);
        assert_eq!(to_a.send(b"x", &[], alloc), Err(SendError::Dead));
    }

    #[test]
    fn a_service_name_is_refused_by_what_is_wrong() {
        assert!(matches!(RecvPort::check_in("a\0b"), Err(Error::NameNul { at: 1 })));
        let long = [b'x'; BOOTSTRAP_MAX_NAME_LEN];
        let long = core::str::from_utf8(&long).unwrap();
        assert!(matches!(SendRight::look_up(long), Err(Error::NameTooLong { len: BOOTSTRAP_MAX_NAME_LEN })));
    }
}
