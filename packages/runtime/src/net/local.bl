//! Local connections (packages/runtime/std.md, "The rest of the set", `Local`): pipes and
//! local sockets between tasks and processes.
//!
//! - [`pair`] makes a connected pair in memory, a [`Pair`] of two [`End`]s: what one writes
//!   the other reads, in order and once, through a bounded buffer each way. It needs no
//!   capability: it reaches nothing outside its own two values.
//! - [`Local`] is the capability to the named local sockets beneath one directory: made from a
//!   [`crate::fs::Dir`] ([`Local::beneath`]), narrowed to one socket's path by [`Local::only`], which
//!   never widens. Its connections and listeners are [`crate::net`]'s, over blaze-core's Unix
//!   socket effects, so it has a real provider wherever sockets do.
//!
//! **Finishing.** An [`End`] is linear: leaving one is a compile error, and it ends with
//! [`End::finish`], after which its peer's reads end with 0 and its peer's writes are refused.
//! A panic that unwinds past one closes it the same way in its `Drop`.
//!
//! **Waiting.** A read of an empty pipe and a write to a full one wait through the one wait
//! (`Cx::wait_for`), each in a span naming it, until `cx`'s deadline. In S1's `Inline`
//! layout nothing else runs while a task waits, so such a wait ends at its deadline unless
//! the bytes or the room are there already; under a fiber layout the other end's task wakes
//! it.

mod pipe;

pub use pipe::{End, LocalError, LocalKind, LocalOp, Pair, pair};

use core::fmt;

use crate::{
    cx::Cx,
    fs::{Dir, ReadOnly, Rights},
    narrow::Allowed,
    net::{self, Addr, Conn, Listener, Net, NetError, NetKind, NetOp},
    path::Path,
};

/// The most bytes a local socket's absolute path may hold, its NUL counted: the size of
/// `sockaddr_un.sun_path` (104 on macOS, 108 on Linux). A path longer cannot be bound or
/// connected to; a caller that knows its root's text checks a socket's path against this before
/// either, and says so as its own typed error naming the path (blaze-cli journal_ask.rs
/// `SocketFits`), rather than reading it from a driver's string.
#[cfg(target_os = "macos")]
pub const SOCKET_PATH_MOST: usize = 104;
/// See the macOS item: Linux's `sun_path` is 108 bytes.
#[cfg(not(target_os = "macos"))]
pub const SOCKET_PATH_MOST: usize = 108;

// The constant is the system's: blaze-sys' `sockaddr_un` is the one the driver binds through.
#[cfg(any(target_os = "linux", target_os = "macos"))]
const _: () = assert!(SOCKET_PATH_MOST == blaze_sys::posix::net::sockaddr_un::ZERO.sun_path.len());

/// The named local sockets beneath one directory: from [`Local::beneath`].
#[derive(Clone)]
pub struct Local {
    dir: Dir<ReadOnly>,
    /// Whether it may make a socket (its directory was writable): else it only connects.
    listens: bool,
    allowed: Allowed<Path>,
}

impl Local {
    /// The sockets beneath `dir`: connecting to them, and listening on them where `dir` is
    /// writable (a listen makes the socket's file).
    pub fn beneath<#[blaze::linear] P: Rights>(dir: &Dir<P>) -> Local {
        Local { dir: dir.read_only(), listens: P::WRITE, allowed: Allowed::Any }
    }

    /// Only the socket at `path`, if this reaches it already.
    pub fn only(&self, path: &Path) -> Local {
        // clone: authority held, narrowed: refcounts.
        Local { dir: self.dir.clone(), listens: self.listens, allowed: self.allowed.one(path, self.dir.io().plant()) }
    }

    /// Connects only, to the sockets this reaches.
    pub fn connect_only(&self) -> Local {
        // clone: authority held, narrowed: refcounts.
        Local { dir: self.dir.clone(), listens: false, allowed: self.allowed.clone() }
    }

    /// The socket at `path` as an address, and the network that reaches only it.
    fn socket(&self, path: &Path) -> (Addr, Net) {
        (Addr::Unix(self.dir.path_beneath(path)), Net::new(self.dir.io().clone()))
    }

    /// A connection to the socket at `path`: finished with [`Conn::finish`].
    #[track_caller]
    pub fn connect(&self, cx: &Cx, path: &Path) -> Result<Conn, NetError> {
        let (addr, net) = self.socket(path);
        if !self.allowed.allows(path) {
            return Err(net::error(NetOp::Connect, &addr, NetKind::NotAllowed));
        }
        net.connect(cx, &addr)
    }

    /// Listens on the socket at `path`, making it: finished with [`Listener::close`].
    #[track_caller]
    pub fn listen(&self, cx: &Cx, path: &Path) -> Result<Listener, NetError> {
        let (addr, net) = self.socket(path);
        if !self.listens || !self.allowed.allows(path) {
            return Err(net::error(NetOp::Listen, &addr, NetKind::NotAllowed));
        }
        net.listen(cx, &addr)
    }
}

impl fmt::Debug for Local {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Local(beneath {}, listens: {}, {:?})", self.dir.name(), self.listens, self.allowed)
    }
}
