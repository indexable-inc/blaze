//! Zero-`Effect`/`Done`-bridge direct stream networking backend seam ([`DirectNetBackend`]),
//! deterministic in-memory loopback backend ([`InMemoryDirectNet`]), real OS TCP loopback backend
//! ([`NativeDirectNet`]), and generational-handle handler ([`DirectNetHandler<'io, 'b, B>`])
//! (`docs/plan/design/sans-io-machines.md`).
//!
//! Mirrors `request/direct.rs` for stream networking:
//! - Zero `Effect`/`Done` enum translation on both [`InMemoryDirectNet`] and [`NativeDirectNet`].
//! - Generational driver-branded [`HandleTable`]s for [`ConnKind`] and [`ListenerKind`] with
//!   loud normal-exit leak detection (`finish_checked`) and backend socket reclamation.
//! - Small `#[inline(never)]` `exec_*` methods so monomorphization across caller closures never
//!   inflates generated code (rule 16).

use core::fmt;
use core::net::{IpAddr, SocketAddr};

use blaze_machine::{Handler, Perform, Request};
use blaze_own::{Alloc, Brand, DropWith, cap::Vec, replace_linear};

use super::{
    DriverVec, OsError, OsErrorKind, OsRead as _, OsWrite as _, TcpListener, TcpStream, fmt_into,
};
use crate::Address;
use crate::handle::{
    Conn as ConnHandle, ConnKind, ExitKind, HandleError, HandleTable, HandleTableOpts,
    LeakedHandles, Listener, ListenerKind, TaskId,
};
use crate::request::net::{
    Accept, CloseConn, Connect, Listen, NetError, RecvInto, SendFrom, Unlisten, share_address,
};
use crate::request::{BufError, ByteLen, DmaBuf, FilledBuf};

/// Upper bound on `EINTR` retries for a single OS socket call (rule 18 `bounded-progress`).
const MAX_EINTR_RETRIES: u32 = 8;

/// Default bounded slot capacities for [`NativeDirectNet`] (rule 18 `bounded-progress`).
const DEFAULT_MAX_LISTENERS: usize = 64;
const DEFAULT_MAX_CONNS: usize = 256;

/// Direct stream networking execution seam consumed by [`DirectNetHandler`] with zero
/// `Effect`/`Done` enum translation.
pub trait DirectNetBackend {
    /// Binds a listener at `addr` (supporting ephemeral ports such as `127.0.0.1:0`), returning
    /// `(listener_token, bound_addr)`.
    fn listen(&mut self, addr: &Address) -> Result<(u64, Address), NetError>;

    /// Accepts the next queued connection on `listener`, returning `(conn_token, peer_addr)`.
    fn accept(&mut self, listener: u64) -> Result<(u64, Address), NetError>;

    /// Connects a stream socket to `addr`, returning its connection token.
    fn connect(&mut self, addr: &Address) -> Result<u64, NetError>;

    /// Writes up to `src.len()` bytes onto `conn`, returning the number of bytes accepted.
    fn send(&mut self, conn: u64, src: &[u8]) -> Result<usize, NetError>;

    /// Reads up to `dst.len()` bytes from `conn`, returning `0` on clean peer EOF.
    fn recv(&mut self, conn: u64, dst: &mut [u8]) -> Result<usize, NetError>;

    /// Closes `conn` and releases its backend resources.
    fn close_conn(&mut self, conn: u64) -> Result<(), NetError>;

    /// Closes `listener` and releases its backend resources.
    fn unlisten(&mut self, listener: u64) -> Result<(), NetError>;
}

// ---------------------------------------------------------------------------
// 1. Deterministic in-memory loopback backend (`InMemoryDirectNet<'a>`)
// ---------------------------------------------------------------------------

struct MemListener {
    token: u64,
    addr: Address,
    pending: Vec<(u64, Address)>,
}

struct MemConn {
    token: u64,
    peer: Option<u64>,
    inbox: Vec<u8>,
    read_pos: usize,
}

/// Deterministic in-memory loopback [`DirectNetBackend`] backed by an explicit caller
/// [`Alloc<'a>`].
///
/// Supports ephemeral port binding (`127.0.0.1:0` / `[::1]:0`), FIFO accept/connect pairing,
/// configurable short-write and short-read chunk caps for testing partial TCP framing, and clean
/// peer-close EOF semantics.
pub struct InMemoryDirectNet<'a> {
    alloc: Alloc<'a>,
    listeners: Vec<MemListener>,
    conns: Vec<MemConn>,
    next_token: u64,
    next_ephemeral_port: u16,
    max_write_chunk: Option<usize>,
    max_read_chunk: Option<usize>,
}

impl DropWith<Alloc<'_>> for MemListener {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.pending.drop_with(alloc);
    }
}

impl DropWith<Alloc<'_>> for MemConn {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.inbox.drop_with(alloc);
    }
}

impl Drop for InMemoryDirectNet<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.listeners, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.conns, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl<'a> InMemoryDirectNet<'a> {
    /// Creates an empty deterministic in-memory loopback network in `alloc`.
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            listeners: Vec::new(),
            conns: Vec::new(),
            next_token: 1,
            next_ephemeral_port: 49_152,
            max_write_chunk: None,
            max_read_chunk: None,
        }
    }

    /// Caps each [`DirectNetBackend::send`] call to at most `max_bytes.max(1)` bytes to exercise
    /// partial-write loops and TCP framing.
    #[inline]
    pub fn with_max_write_chunk(mut self, max_bytes: usize) -> Self {
        self.max_write_chunk = Some(max_bytes.max(1));
        self
    }

    /// Caps each [`DirectNetBackend::recv`] call to at most `max_bytes.max(1)` bytes to exercise
    /// partial-read loops and TCP framing.
    #[inline]
    pub fn with_max_read_chunk(mut self, max_bytes: usize) -> Self {
        self.max_read_chunk = Some(max_bytes.max(1));
        self
    }

    /// Returns the bound address of a live listener token, if present.
    #[inline]
    pub fn local_addr(&self, listener: u64) -> Option<&Address> {
        self.listeners.as_slice().iter().find(|l| l.token == listener).map(|l| &l.addr)
    }

    /// Number of currently open connections.
    #[inline]
    pub fn open_conn_count(&self) -> usize {
        self.conns.len()
    }

    /// Number of currently open listeners.
    #[inline]
    pub fn open_listener_count(&self) -> usize {
        self.listeners.len()
    }

    fn alloc_token(&mut self) -> u64 {
        let tok = self.next_token;
        self.next_token = self.next_token.wrapping_add(1);
        tok
    }

    fn alloc_ephemeral_port(&mut self, ip: IpAddr) -> Result<u16, NetError> {
        const START: u16 = 49_152;
        for _ in START..=u16::MAX {
            let port = self.next_ephemeral_port;
            self.next_ephemeral_port = if port == u16::MAX { START } else { port + 1 };
            let candidate = Address::Tcp(SocketAddr::new(ip, port));
            if !self.listeners.as_slice().iter().any(|l| l.addr == candidate) {
                return Ok(port);
            }
        }
        Err(NetError::Io {
            addr: Some(Address::Tcp(SocketAddr::new(ip, 0))),
            message: "no ephemeral port available in in-memory network".into(),
        })
    }

    fn find_listener_idx(&self, token: u64) -> Option<usize> {
        self.listeners.as_slice().iter().position(|l| l.token == token)
    }

    fn find_conn_idx(&self, token: u64) -> Option<usize> {
        self.conns.as_slice().iter().position(|c| c.token == token)
    }

    fn close_conn_internal(&mut self, token: u64) -> bool {
        let Some(idx) = self.find_conn_idx(token) else {
            return false;
        };
        let removed = self.conns.remove_swap(idx);
        if let Some(tok) = removed.peer {
            if let Some(peer) = self.conns.as_mut_slice().iter_mut().find(|conn| conn.token == tok) {
                peer.peer = None;
            }
        }
        removed.drop_with(self.alloc);
        true
    }
}

impl<'a> DirectNetBackend for InMemoryDirectNet<'a> {
    fn listen(&mut self, addr: &Address) -> Result<(u64, Address), NetError> {
        let bound = match addr {
            Address::Tcp(sock) => {
                if sock.port() == 0 {
                    let port = self.alloc_ephemeral_port(sock.ip())?;
                    Address::Tcp(SocketAddr::new(sock.ip(), port))
                } else {
                    if self.listeners.as_slice().iter().any(|l| &l.addr == addr) {
                        return Err(NetError::AddressInUse { addr: share_address(addr) });
                    }
                    Address::Tcp(*sock)
                }
            }
            Address::Unix(_) => {
                if self.listeners.as_slice().iter().any(|l| &l.addr == addr) {
                    return Err(NetError::AddressInUse { addr: share_address(addr) });
                }
                share_address(addr)
            }
            Address::Inherited { .. } => {
                return Err(NetError::Io {
                    addr: Some(share_address(addr)),
                    message: "inherited sockets are not supported by InMemoryDirectNet".into(),
                });
            }
        };
        let token = self.alloc_token();
        with alloc = self.alloc {
            self.listeners.push(MemListener {
                token,
                addr: share_address(&bound),
                pending: Vec::new(),
            });
        }
        Ok((token, bound))
    }

    fn accept(&mut self, listener: u64) -> Result<(u64, Address), NetError> {
        let Some(idx) = self.find_listener_idx(listener) else {
            return Err(NetError::Closed);
        };
        let Some(entry) = self.listeners.get_mut(idx) else {
            return Err(NetError::Closed);
        };
        if entry.pending.is_empty() {
            let addr = share_address(&entry.addr);
            return Err(NetError::Io {
                addr: Some(addr),
                message: "no pending connection queued on in-memory listener".into(),
            });
        }
        let (server_tok, peer_addr) = entry.pending.remove_shift(0);
        Ok((server_tok, peer_addr))
    }

    fn connect(&mut self, addr: &Address) -> Result<u64, NetError> {
        let Some(listener_idx) = self.listeners.as_slice().iter().position(|l| &l.addr == addr)
        else {
            return Err(NetError::ConnectionRefused { addr: share_address(addr) });
        };
        let peer_addr = match addr {
            Address::Tcp(sock) => {
                let port = self.alloc_ephemeral_port(sock.ip())?;
                Address::Tcp(SocketAddr::new(sock.ip(), port))
            }
            Address::Unix(_) | Address::Inherited { .. } => share_address(addr),
        };
        let client_tok = self.alloc_token();
        let server_tok = self.alloc_token();
        with alloc = self.alloc {
            self.conns.push(MemConn {
                token: client_tok,
                peer: Some(server_tok),
                inbox: Vec::new(),
                read_pos: 0,
            });
            self.conns.push(MemConn {
                token: server_tok,
                peer: Some(client_tok),
                inbox: Vec::new(),
                read_pos: 0,
            });
        }
        if let Some(listener) = self.listeners.get_mut(listener_idx) {
            with alloc = self.alloc { listener.pending.push((server_tok, peer_addr)); }
        }
        Ok(client_tok)
    }

    fn send(&mut self, conn: u64, src: &[u8]) -> Result<usize, NetError> {
        let Some(idx) = self.find_conn_idx(conn) else {
            return Err(NetError::Closed);
        };
        let Some(peer_tok) = self.conns.get(idx).and_then(|c| c.peer) else {
            return Err(NetError::BrokenPipe {
                message: "peer closed in-memory connection".into(),
            });
        };
        let Some(peer_idx) = self.find_conn_idx(peer_tok) else {
            return Err(NetError::BrokenPipe {
                message: "peer closed in-memory connection".into(),
            });
        };
        if src.is_empty() {
            return Ok(0);
        }
        let mut n = src.len();
        if let Some(cap) = self.max_write_chunk {
            n = n.min(cap);
        }
        if let (Some(peer), Some(chunk)) = (self.conns.get_mut(peer_idx), src.get(..n)) {
            with alloc = self.alloc {
                peer.inbox.try_extend_from_slice(chunk).map_err(|error| NetError::Io {
                    addr: None,
                    message: fmt_into(format_args!("growing in-memory inbox: {error}")),
                })?;
            }
        }
        Ok(n)
    }

    fn recv(&mut self, conn: u64, dst: &mut [u8]) -> Result<usize, NetError> {
        let Some(idx) = self.find_conn_idx(conn) else {
            return Err(NetError::Closed);
        };
        let max_read_chunk = self.max_read_chunk;
        let Some(entry) = self.conns.get_mut(idx) else {
            return Err(NetError::Closed);
        };
        if dst.is_empty() {
            return Ok(0);
        }
        let avail = entry.inbox.len().saturating_sub(entry.read_pos);
        if avail == 0 {
            if entry.peer.is_none() {
                return Ok(0);
            }
            return Err(NetError::Io {
                addr: None,
                message: "in-memory connection has no buffered bytes ready to read".into(),
            });
        }
        let mut n = avail.min(dst.len());
        if let Some(cap) = max_read_chunk {
            n = n.min(cap);
        }
        let start = entry.read_pos;
        if let (Some(dst_slice), Some(src_slice)) =
            (dst.get_mut(..n), entry.inbox.as_slice().get(start..start + n))
        {
            dst_slice.copy_from_slice(src_slice);
        }
        entry.read_pos += n;
        if entry.read_pos == entry.inbox.len() {
            entry.inbox.clear();
            entry.read_pos = 0;
        } else if entry.read_pos >= entry.inbox.len() - entry.read_pos {
            // A stream with a persistent unread tail must not retain all past traffic.
            let left = entry.inbox.len() - entry.read_pos;
            entry.inbox.as_mut_slice().copy_within(entry.read_pos.., 0);
            entry.inbox.truncate(left);
            entry.read_pos = 0;
        }
        Ok(n)
    }

    fn close_conn(&mut self, conn: u64) -> Result<(), NetError> {
        if self.close_conn_internal(conn) { Ok(()) } else { Err(NetError::Closed) }
    }

    fn unlisten(&mut self, listener: u64) -> Result<(), NetError> {
        let Some(idx) = self.find_listener_idx(listener) else {
            return Err(NetError::Closed);
        };
        let removed = self.listeners.remove_swap(idx);
        for &(server_tok, _) in removed.pending.as_slice() {
            _ = self.close_conn_internal(server_tok);
        }
        removed.drop_with(self.alloc);
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// 2. Real OS TCP loopback backend (`NativeDirectNet`) — zero `Effect`/`Done`
// ---------------------------------------------------------------------------

/// Zero-`Effect`/`Done`-bridge [`DirectNetBackend`] backed directly by OS TCP sockets inside
/// bounded slot tables.
#[derive(Debug)]
pub struct NativeDirectNet {
    listeners: DriverVec<Option<(u64, TcpListener)>>,
    conns: DriverVec<Option<(u64, TcpStream)>>,
    max_listeners: usize,
    max_conns: usize,
    next_token: u64,
}

impl Default for NativeDirectNet {
    fn default() -> Self {
        Self::new()
    }
}

impl NativeDirectNet {
    /// Creates a native OS TCP backend with default bounded slot limits.
    pub fn new() -> Self {
        Self::with_limits(DEFAULT_MAX_LISTENERS, DEFAULT_MAX_CONNS)
    }

    /// Creates a native OS TCP backend with explicit listener and connection table caps.
    pub fn with_limits(max_listeners: usize, max_conns: usize) -> Self {
        Self {
            listeners: DriverVec::default(),
            conns: DriverVec::default(),
            max_listeners,
            max_conns,
            next_token: 1,
        }
    }

    /// Number of currently open OS connections in this backend.
    #[inline]
    pub fn open_conn_count(&self) -> usize {
        self.conns.iter().filter(|slot| slot.is_some()).count()
    }

    /// Number of currently open OS listeners in this backend.
    #[inline]
    pub fn open_listener_count(&self) -> usize {
        self.listeners.iter().filter(|slot| slot.is_some()).count()
    }

    fn alloc_token(&mut self) -> u64 {
        let tok = self.next_token;
        self.next_token = self.next_token.wrapping_add(1);
        tok
    }

    fn require_tcp(addr: &Address) -> Result<SocketAddr, NetError> {
        match addr {
            Address::Tcp(sock) => Ok(*sock),
            Address::Unix(_) | Address::Inherited { .. } => Err(NetError::Io {
                addr: Some(share_address(addr)),
                message: fmt_into(format_args!(
                    "NativeDirectNet supports TCP addresses only, got {addr}"
                )),
            }),
        }
    }

    fn map_io_err(addr: Option<Address>, err: OsError) -> NetError {
        let kind = err.kind();
        if kind == OsErrorKind::ConnectionRefused {
            if let Some(addr) = addr {
                return NetError::ConnectionRefused { addr };
            }
        } else if kind == OsErrorKind::AddrInUse {
            if let Some(addr) = addr {
                return NetError::AddressInUse { addr };
            }
        } else if matches!(
            kind,
            OsErrorKind::BrokenPipe | OsErrorKind::ConnectionReset | OsErrorKind::ConnectionAborted
        ) {
            return NetError::BrokenPipe { message: fmt_into(format_args!("{err}")) };
        }
        NetError::Io { addr, message: fmt_into(format_args!("{err}")) }
    }

    fn insert_listener(&mut self, listener: TcpListener) -> Result<u64, NetError> {
        let tok = self.alloc_token();
        if let Some(slot) = self.listeners.iter_mut().find(|s| s.is_none()) {
            *slot = Some((tok, listener));
            return Ok(tok);
        }
        if self.listeners.len() >= self.max_listeners {
            return Err(NetError::Io {
                addr: None,
                message: fmt_into(format_args!(
                    "native listener table full at cap {}",
                    self.max_listeners
                )),
            });
        }
        self.listeners.push(Some((tok, listener)));
        Ok(tok)
    }

    fn conn_slot(&mut self) -> Result<usize, NetError> {
        if let Some(index) = self.conns.iter().position(Option::is_none) {
            return Ok(index);
        }
        if self.conns.len() >= self.max_conns {
            return Err(NetError::Io {
                addr: None,
                message: fmt_into(format_args!(
                    "native connection table full at cap {}",
                    self.max_conns
                )),
            });
        }
        let index = self.conns.len();
        self.conns.push(None);
        Ok(index)
    }

    fn insert_conn(&mut self, index: usize, stream: TcpStream) -> Result<u64, NetError> {
        let tok = self.alloc_token();
        let slot = self.conns.get_mut(index).ok_or_else(|| NetError::Io {
            addr: None,
            message: "reserved connection slot missing".into(),
        })?;
        *slot = Some((tok, stream));
        Ok(tok)
    }

    fn listener_ref(&self, token: u64) -> Result<&TcpListener, NetError> {
        self.listeners
            .iter()
            .find_map(|slot| match slot {
                Some((tok, listener)) if *tok == token => Some(listener),
                Some(_) | None => None,
            })
            .ok_or(NetError::Closed)
    }

    fn conn_mut(&mut self, token: u64) -> Result<&mut TcpStream, NetError> {
        self.conns
            .iter_mut()
            .find_map(|slot| match slot {
                Some((tok, stream)) if *tok == token => Some(stream),
                Some(_) | None => None,
            })
            .ok_or(NetError::Closed)
    }
}

impl DirectNetBackend for NativeDirectNet {
    #[inline(never)]
    fn listen(&mut self, addr: &Address) -> Result<(u64, Address), NetError> {
        let sock = Self::require_tcp(addr)?;
        #[cfg(unix)]
        let listener = crate::sockopt::listen_tcp(sock, crate::sockopt::Tcp::DEFAULT.get())
            .map_err(|e| Self::map_io_err(Some(share_address(addr)), e))?;
        #[cfg(not(unix))]
        let listener: TcpListener = return Err(Self::map_io_err(
            Some(share_address(addr)),
            OsError::from(OsErrorKind::Unsupported),
        ));
        let bound = listener
            .local_addr()
            .map(Address::Tcp)
            .map_err(|e| Self::map_io_err(Some(share_address(addr)), e))?;
        let token = self.insert_listener(listener)?;
        Ok((token, bound))
    }

    #[inline(never)]
    fn accept(&mut self, listener: u64) -> Result<(u64, Address), NetError> {
        let mut last_err = None;
        let index = self.conn_slot()?;
        for _ in 0..MAX_EINTR_RETRIES {
            let sock = self.listener_ref(listener)?;
            match sock.accept() {
                Ok((stream, peer)) => {
                    stream.set_nodelay(true).map_err(|e| Self::map_io_err(None, e))?;
                    let tok = self.insert_conn(index, stream)?;
                    return Ok((tok, Address::Tcp(peer)));
                }
                Err(e) if e.kind() == OsErrorKind::Interrupted => {
                    last_err = Some(e);
                }
                Err(e) => return Err(Self::map_io_err(None, e)),
            }
        }
        Err(Self::map_io_err(
            None,
            last_err.unwrap_or_else(|| OsError::from(OsErrorKind::Interrupted)),
        ))
    }

    #[inline(never)]
    fn connect(&mut self, addr: &Address) -> Result<u64, NetError> {
        let sock = Self::require_tcp(addr)?;
        let index = self.conn_slot()?;
        #[cfg(unix)]
        let stream = crate::sockopt::connect_tcp(sock, &crate::sockopt::Tcp::DEFAULT)
            .map_err(|e| Self::map_io_err(Some(share_address(addr)), e))?;
        #[cfg(not(unix))]
        let stream: TcpStream = return Err(Self::map_io_err(
            Some(share_address(addr)),
            OsError::from(OsErrorKind::Unsupported),
        ));
        self.insert_conn(index, stream)
    }

    #[inline(never)]
    fn send(&mut self, conn: u64, src: &[u8]) -> Result<usize, NetError> {
        let stream = self.conn_mut(conn)?;
        let mut last_err = None;
        for _ in 0..MAX_EINTR_RETRIES {
            match stream.write(src) {
                Ok(n) => return Ok(n),
                Err(e) if e.kind() == OsErrorKind::Interrupted => {
                    last_err = Some(e);
                }
                Err(e) => return Err(Self::map_io_err(None, e)),
            }
        }
        Err(Self::map_io_err(
            None,
            last_err.unwrap_or_else(|| OsError::from(OsErrorKind::Interrupted)),
        ))
    }

    #[inline(never)]
    fn recv(&mut self, conn: u64, dst: &mut [u8]) -> Result<usize, NetError> {
        let stream = self.conn_mut(conn)?;
        let mut last_err = None;
        for _ in 0..MAX_EINTR_RETRIES {
            match stream.read(dst) {
                Ok(n) => return Ok(n),
                Err(e) if e.kind() == OsErrorKind::Interrupted => {
                    last_err = Some(e);
                }
                Err(e) => return Err(Self::map_io_err(None, e)),
            }
        }
        Err(Self::map_io_err(
            None,
            last_err.unwrap_or_else(|| OsError::from(OsErrorKind::Interrupted)),
        ))
    }

    #[inline(never)]
    fn close_conn(&mut self, conn: u64) -> Result<(), NetError> {
        let slot = self
            .conns
            .iter_mut()
            .find(|s| matches!(s, Some((tok, _)) if *tok == conn))
            .ok_or(NetError::Closed)?;
        *slot = None;
        Ok(())
    }

    #[inline(never)]
    fn unlisten(&mut self, listener: u64) -> Result<(), NetError> {
        let slot = self
            .listeners
            .iter_mut()
            .find(|s| matches!(s, Some((tok, _)) if *tok == listener))
            .ok_or(NetError::Closed)?;
        *slot = None;
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// 3. Direct zero-`Effect`/`Done` handler (`DirectNetHandler<'io, 'b, B>`)
// ---------------------------------------------------------------------------

/// Handler-level error for [`DirectNetHandler`] (open handles, failed cleanup or table capacity).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DirectNetHandlerError {
    LeakedHandles(LeakedHandles),
    TableFull(HandleError),
}

impl fmt::Display for DirectNetHandlerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DirectNetHandlerError::LeakedHandles(l) => write!(f, "{l}"),
            DirectNetHandlerError::TableFull(e) => write!(f, "{e}"),
        }
    }
}

/// Zero-`Effect`/`Done`-bridge `blaze_machine::Handler` driving all 7 typed stream network
/// requests (`Listen`, `Accept`, `Connect`, `SendFrom`, `RecvInto`, `CloseConn`, `Unlisten`)
/// directly over any [`DirectNetBackend`] with branded generational handle tables and loud leak
/// detection.
pub struct DirectNetHandler<'io, 'b, B: DirectNetBackend> {
    backend: &'b mut B,
    task: TaskId,
    conns: HandleTable<'io, ConnKind, u64>,
    listeners: HandleTable<'io, ListenerKind, u64>,
    alloc: Alloc<'io>,
    listener_addrs: Vec<(u64, Address)>,
}

impl<B: DirectNetBackend> Drop for DirectNetHandler<'_, '_, B> {
    fn drop(&mut self) {
        replace_linear(&mut self.listener_addrs, Vec::new()).drop_with(self.alloc);
        // An early return can bypass finish_checked. The backend outlives the handler.
        let backend = &mut *self.backend;
        self.conns.for_each_live(|&tok| {
            _ = backend.close_conn(tok);
        });
        self.listeners.for_each_live(|&tok| {
            _ = backend.unlisten(tok);
        });
    }
}

impl<'io, 'b, B: DirectNetBackend> DirectNetHandler<'io, 'b, B> {
    /// Creates a `DirectNetHandler` bound to `backend`, branded with `brand`, and backed by
    /// `alloc`.
    pub fn new(
        backend: &'b mut B,
        task: TaskId,
        brand: Brand<'io>,
        alloc: Alloc<'io>,
    ) -> Self {
        let conns = HandleTable::new(HandleTableOpts { brand, max_slots: 256, alloc });
        let listeners = HandleTable::new(HandleTableOpts { brand, max_slots: 64, alloc });
        Self {
            backend,
            task,
            conns,
            listeners,
            alloc,
            listener_addrs: Vec::new(),
        }
    }

    #[inline]
    pub fn backend(&self) -> &B {
        self.backend
    }

    #[inline]
    pub fn backend_mut(&mut self) -> &mut B {
        self.backend
    }

    /// Returns the bound [`Address`] of a live [`Listener`] handle (useful after binding an
    /// ephemeral port such as `127.0.0.1:0`).
    pub fn listener_addr(&self, listener: &Listener<'io>) -> Result<&Address, NetError> {
        let &token = self.listeners.get(listener.id()).map_err(NetError::StaleHandle)?;
        self.listener_addrs
            .as_slice()
            .iter()
            .find(|(tok, _)| *tok == token)
            .map(|(_, addr)| addr)
            .ok_or(NetError::Closed)
    }

    /// Reclaims any open connection and listener handles for this task and closes their backend
    /// sockets. [`DirectNetHandlerError::LeakedHandles`] counts all open handles on normal
    /// exit and only unconfirmed backend closes on cancellation.
    pub fn finish_task(&mut self, exit: ExitKind) -> Result<u32, DirectNetHandlerError> {
        let backend = &mut *self.backend;
        let mut unconfirmed = 0u32;
        let conn_count = self.conns.reclaim_cancelled(self.task, |tok| {
            if backend.close_conn(tok).is_err() {
                unconfirmed = unconfirmed.saturating_add(1);
            }
        });
        let listener_count = self.listeners.reclaim_cancelled(self.task, |tok| {
            if backend.unlisten(tok).is_err() {
                unconfirmed = unconfirmed.saturating_add(1);
            }
        });
        self.listener_addrs.clear();

        let total = conn_count.saturating_add(listener_count);
        let count = match exit {
            ExitKind::Cancelled => unconfirmed,
            ExitKind::Normal => total,
        };
        if count == 0 {
            Ok(total)
        } else {
            Err(DirectNetHandlerError::LeakedHandles(LeakedHandles { task: self.task, count }))
        }
    }

    /// Asserts normal task completion with zero leaked handles (`finish_task(ExitKind::Normal)`).
    #[inline]
    pub fn finish_checked(&mut self) -> Result<(), DirectNetHandlerError> {
        self.finish_task(ExitKind::Normal).map(|_| ())
    }

    fn remove_listener_addr(&mut self, token: u64) {
        if let Some(pos) = self.listener_addrs.as_slice().iter().position(|(t, _)| *t == token) {
            _ = self.listener_addrs.remove_swap(pos);
        }
    }

    #[inline(never)]
    fn exec_listen(
        &mut self,
        req: Listen<'io>,
    ) -> Result<Result<Listener<'io>, NetError>, DirectNetHandlerError> {
        let Listen { addr, _brand: _ } = req;
        self.listeners.check_capacity().map_err(DirectNetHandlerError::TableFull)?;
        let (token, bound_addr) = match self.backend.listen(&addr) {
            Ok(pair) => pair,
            Err(e) => return Ok(Err(e)),
        };
        let id = match self.listeners.insert(self.task, token) {
            Ok(id) => id,
            Err(e) => {
                _ = self.backend.unlisten(token);
                return Err(DirectNetHandlerError::TableFull(e));
            }
        };
        with alloc = self.alloc { self.listener_addrs.push((token, bound_addr)); }
        Ok(Ok(Listener::from_id(id)))
    }

    #[inline(never)]
    fn exec_accept(
        &mut self,
        req: Accept<'io>,
    ) -> Result<Result<ConnHandle<'io>, NetError>, DirectNetHandlerError> {
        let listener = req.into_listener();
        let token = match self.listeners.get(listener) {
            Ok(&tok) => tok,
            Err(e) => return Ok(Err(NetError::StaleHandle(e))),
        };
        self.conns.check_capacity().map_err(DirectNetHandlerError::TableFull)?;
        let (conn_tok, _peer_addr) = match self.backend.accept(token) {
            Ok(pair) => pair,
            Err(e) => return Ok(Err(e)),
        };
        let id = match self.conns.insert(self.task, conn_tok) {
            Ok(id) => id,
            Err(e) => {
                _ = self.backend.close_conn(conn_tok);
                return Err(DirectNetHandlerError::TableFull(e));
            }
        };
        Ok(Ok(ConnHandle::from_id(id)))
    }

    #[inline(never)]
    fn exec_connect(
        &mut self,
        req: Connect<'io>,
    ) -> Result<Result<ConnHandle<'io>, NetError>, DirectNetHandlerError> {
        let Connect { addr, _brand: _ } = req;
        self.conns.check_capacity().map_err(DirectNetHandlerError::TableFull)?;
        let conn_tok = match self.backend.connect(&addr) {
            Ok(tok) => tok,
            Err(e) => return Ok(Err(e)),
        };
        let id = match self.conns.insert(self.task, conn_tok) {
            Ok(id) => id,
            Err(e) => {
                _ = self.backend.close_conn(conn_tok);
                return Err(DirectNetHandlerError::TableFull(e));
            }
        };
        Ok(Ok(ConnHandle::from_id(id)))
    }

    #[inline(never)]
    fn exec_send_from<'a>(
        &mut self,
        req: SendFrom<'io, 'a>,
    ) -> Result<Result<DmaBuf<'a>, BufError<'a, NetError>>, DirectNetHandlerError> {
        let SendFrom { conn, buf } = req;
        let token = match self.conns.get(conn) {
            Ok(&tok) => tok,
            Err(e) => return Ok(Err(BufError { buf, error: NetError::StaleHandle(e) })),
        };
        let total = buf.len();
        let mut sent = 0usize;
        loop {
            let Some(remaining) = buf.as_slice().get(sent..) else {
                return Ok(Err(BufError {
                    buf,
                    error: NetError::Io { addr: None, message: "send exceeds DMA buffer".into() },
                }));
            };
            match self.backend.send(token, remaining) {
                Ok(0) if total == 0 => return Ok(Ok(buf)),
                Ok(0) => {
                    return Ok(Err(BufError {
                        buf,
                        error: NetError::BrokenPipe {
                            message: "connection closed during send (wrote 0 bytes)".into(),
                        },
                    }));
                }
                Ok(n) if n <= remaining.len() => {
                    sent += n;
                    if sent == total {
                        return Ok(Ok(buf));
                    }
                }
                Ok(_) => {
                    return Ok(Err(BufError {
                        buf,
                        error: NetError::Io {
                            addr: None,
                            message: "backend sent more bytes than supplied".into(),
                        },
                    }));
                }
                Err(error) => return Ok(Err(BufError { buf, error })),
            }
        }
    }

    #[inline(never)]
    fn exec_recv_into<'a>(
        &mut self,
        req: RecvInto<'io, 'a>,
    ) -> Result<Result<FilledBuf<'a>, BufError<'a, NetError>>, DirectNetHandlerError> {
        let RecvInto { conn, mut buf } = req;
        let token = match self.conns.get(conn) {
            Ok(&tok) => tok,
            Err(e) => return Ok(Err(BufError { buf, error: NetError::StaleHandle(e) })),
        };
        let pre_sized = !buf.is_empty();
        let want = (if pre_sized { buf.len() } else { buf.capacity() }).min(crate::RECV_MOST);
        if want == 0 {
            return Ok(Ok(FilledBuf { buf, filled: ByteLen(0) }));
        }
        if !pre_sized {
            buf.resize_zero(want);
        }
        let result = match buf.as_mut_slice().get_mut(..want) {
            Some(dst) => self.backend.recv(token, dst),
            None => Err(NetError::Io { addr: None, message: "receive exceeds DMA buffer".into() }),
        };
        let error = match result {
            Ok(n) => {
                if let Some(filled) = ByteLen::completed(n, want) {
                    if !pre_sized {
                        buf.bytes.truncate(n);
                    }
                    return Ok(Ok(FilledBuf { buf, filled }));
                }
                NetError::Io {
                    addr: None,
                    message: "backend received more bytes than requested".into(),
                }
            }
            Err(error) => error,
        };
        if !pre_sized {
            buf.bytes.clear();
        }
        Ok(Err(BufError { buf, error }))
    }

    #[inline(never)]
    fn exec_close_conn(
        &mut self,
        req: CloseConn<'io>,
    ) -> Result<Result<(), NetError>, DirectNetHandlerError> {
        let conn = req.into_conn();
        let token = match self.conns.remove(conn, self.task) {
            Ok(tok) => tok,
            Err(e) => return Ok(Err(NetError::StaleHandle(e))),
        };
        Ok(self.backend.close_conn(token))
    }

    #[inline(never)]
    fn exec_unlisten(
        &mut self,
        req: Unlisten<'io>,
    ) -> Result<Result<(), NetError>, DirectNetHandlerError> {
        let listener = req.into_listener();
        let token = match self.listeners.remove(listener, self.task) {
            Ok(tok) => tok,
            Err(e) => return Ok(Err(NetError::StaleHandle(e))),
        };
        self.remove_listener_addr(token);
        Ok(self.backend.unlisten(token))
    }
}

impl<'io, 'b, B: DirectNetBackend> Handler<Listen<'io>> for DirectNetHandler<'io, 'b, B> {
    type Error = DirectNetHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Listen<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Listen<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_listen(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectNetBackend> Handler<Accept<'io>> for DirectNetHandler<'io, 'b, B> {
    type Error = DirectNetHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Accept<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Accept<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_accept(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectNetBackend> Handler<Connect<'io>> for DirectNetHandler<'io, 'b, B> {
    type Error = DirectNetHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Connect<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Connect<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_connect(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'b, B: DirectNetBackend> Handler<SendFrom<'io, 'a>> for DirectNetHandler<'io, 'b, B> {
    type Error = DirectNetHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: SendFrom<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<SendFrom<'io, 'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_send_from(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'b, B: DirectNetBackend> Handler<RecvInto<'io, 'a>> for DirectNetHandler<'io, 'b, B> {
    type Error = DirectNetHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: RecvInto<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<RecvInto<'io, 'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_recv_into(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectNetBackend> Handler<CloseConn<'io>> for DirectNetHandler<'io, 'b, B> {
    type Error = DirectNetHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: CloseConn<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<CloseConn<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_close_conn(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectNetBackend> Handler<Unlisten<'io>> for DirectNetHandler<'io, 'b, B> {
    type Error = DirectNetHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Unlisten<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Unlisten<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_unlisten(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

#[cfg(test)]
mod tests {
    use blaze_machine::{Handler, Perform};
    use blaze_own::testing::heap;
    use blaze_own::{Alloc, with_brand};

    use super::{
        DirectNetBackend, DirectNetHandler, DirectNetHandlerError, InMemoryDirectNet,
        NativeDirectNet,
    };
    use crate::Address;
    use crate::handle::{Conn as ConnHandle, ExitKind, HandleError, LeakedHandles, TaskId};
    use crate::request::net::{
        Accept, CloseConn, Connect, ConnectOpts, Listen, ListenOpts, NetError, RecvInto,
        RecvIntoOpts, SendFrom, SendFromOpts,
    };
    use crate::request::{ByteLen, DmaBuf};

    fn recv_exact<'io, B: DirectNetBackend>(
        handler: &mut DirectNetHandler<'io, '_, B>,
        conn: &ConnHandle<'io>,
        expected_len: usize,
        alloc: Alloc<'static>,
    ) -> DmaBuf<'static> {
        let mut out = DmaBuf::with_capacity_in(ByteLen(u32::try_from(expected_len).unwrap()), alloc);
        let mut buf = DmaBuf::with_capacity_in(ByteLen(64), alloc);
        while out.len() < expected_len {
            let remaining = (expected_len - out.len()).min(64);
            buf.resize_zero(remaining);
            let filled = handler
                .perform(conn.recv_into(RecvIntoOpts { buf }), |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap()
                .unwrap();
            let n = usize::try_from(filled.filled.0).unwrap();
            assert!(n > 0, "unexpected EOF after {} of {expected_len} bytes", out.len());
            out.append(&filled.buf.as_slice()[..n]);
            buf = filled.buf;
        }
        buf.release();
        out
    }

    fn run_echo_framing_sequence<B: DirectNetBackend>(
        backend: &mut B,
        request_payload: &[u8],
        reply_payload: &[u8],
        alloc: Alloc<'static>,
    ) -> (DmaBuf<'static>, DmaBuf<'static>) {
        with_brand(|brand| {
            let mut handler = DirectNetHandler::new(backend, TaskId(801), brand, alloc);

            let listener = handler
                .perform(
                    Listen::new(ListenOpts {
                        addr: Address::Tcp("127.0.0.1:0".parse().unwrap()),
                    }),
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap()
                .unwrap();
            let bound_addr = handler.listener_addr(&listener).unwrap().clone();
            match &bound_addr {
                Address::Tcp(sock) => assert_ne!(sock.port(), 0, "ephemeral port must be non-zero"),
                Address::Unix(_) | Address::Inherited { .. } => {
                    panic!("expected TCP bound address, got {bound_addr}")
                }
            }

            let client = handler
                .perform(Connect::new(ConnectOpts { addr: bound_addr }), |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap()
                .unwrap();
            let server = handler
                .perform(listener.accept(), |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap()
                .unwrap();

            // Client -> Server
            let sent_req = handler
                .perform(
                    client.send_from(SendFromOpts {
                        buf: DmaBuf::from_slice_in(request_payload, alloc),
                    }),
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap()
                .unwrap();
            sent_req.release();

            let server_got = recv_exact(&mut handler, &server, request_payload.len(), alloc);

            // Server -> Client reply
            let sent_reply = handler
                .perform(
                    server.send_from(SendFromOpts {
                        buf: DmaBuf::from_slice_in(reply_payload, alloc),
                    }),
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap()
                .unwrap();
            sent_reply.release();

            let client_got = recv_exact(&mut handler, &client, reply_payload.len(), alloc);

            // Close client first and verify server observes clean EOF (0 bytes).
            assert_eq!(
                handler
                    .perform(client.close(), |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    })
                    .unwrap(),
                Ok(())
            );
            let eof = handler
                .perform(
                    server.recv_into(RecvIntoOpts {
                        buf: DmaBuf::with_capacity_in(ByteLen(16), alloc),
                    }),
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap()
                .unwrap();
            assert_eq!(eof.filled, ByteLen(0));
            assert!(eof.buf.is_empty());
            eof.buf.release();

            // Close server and unlisten.
            assert_eq!(
                handler
                    .perform(server.close(), |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    })
                    .unwrap(),
                Ok(())
            );
            assert_eq!(
                handler
                    .perform(listener.unlisten(), |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    })
                    .unwrap(),
                Ok(())
            );
            assert_eq!(handler.finish_checked(), Ok(()));
            (server_got, client_got)
        })
    }

    #[test]
    fn cancellation_reports_unconfirmed_closes_and_finishes_the_rest() {
        let h = heap();
        let mut backend = InMemoryDirectNet::new(h.alloc());
        with_brand(|brand| {
            let task = TaskId(804);
            let mut handler = DirectNetHandler::new(&mut backend, task, brand, h.alloc());
            let listener = handler.exec_listen(Listen::new(ListenOpts {
                addr: Address::Tcp("127.0.0.1:0".parse().unwrap()),
            })).unwrap().unwrap();
            let addr = handler.listener_addr(&listener).unwrap().clone();
            let client = handler.exec_connect(Connect::new(ConnectOpts { addr })).unwrap().unwrap();
            let server = handler.exec_accept(listener.accept()).unwrap().unwrap();
            let client_id = client.into_id();
            let client_token = *handler.conns.get(client_id).unwrap();
            let listener_token = *handler.listeners.get(listener.into_id()).unwrap();
            _ = server.into_id();
            handler.backend_mut().close_conn(client_token).unwrap();
            handler.backend_mut().unlisten(listener_token).unwrap();
            // The backend token is gone. A zero-room receive only validates the handle.
            let empty = handler.exec_recv_into(RecvInto {
                conn: client_id,
                buf: DmaBuf::with_capacity_in(ByteLen(0), h.alloc()),
            }).unwrap().unwrap();
            assert_eq!(empty.filled, ByteLen(0));
            empty.buf.release();
            assert_eq!(
                handler.finish_task(ExitKind::Cancelled),
                Err(DirectNetHandlerError::LeakedHandles(LeakedHandles { task, count: 2 }))
            );
            assert_eq!(handler.backend().open_conn_count(), 0);
            assert_eq!(handler.finish_task(ExitKind::Cancelled), Ok(0));
        });
    }

    #[test]
    fn full_handler_preserves_pending_connections_and_drop_closes_both_halves() {
        let h = heap();
        let mut backend = InMemoryDirectNet::new(h.alloc());
        with_brand(|brand| {
            let mut handler = DirectNetHandler::new(&mut backend, TaskId(803), brand, h.alloc());
            let listener = handler.exec_listen(Listen::new(ListenOpts {
                addr: Address::Tcp("127.0.0.1:0".parse().unwrap()),
            })).unwrap().unwrap();
            let addr = handler.listener_addr(&listener).unwrap().clone();
            for _ in 0..256 {
                let client = handler.exec_connect(Connect::new(ConnectOpts {
                    addr: addr.clone(),
                })).unwrap().unwrap();
                _ = client.into_id();
            }
            assert!(matches!(
                handler.exec_connect(Connect::new(ConnectOpts { addr })),
                Err(DirectNetHandlerError::TableFull(HandleError::TableFull { .. }))
            ));
            assert_eq!(handler.backend().open_conn_count(), 512);
            assert!(matches!(
                handler.exec_accept(listener.accept()),
                Err(DirectNetHandlerError::TableFull(HandleError::TableFull { .. }))
            ));
            assert_eq!(handler.backend().open_conn_count(), 512);
            _ = listener.into_id();
        });
        assert_eq!(backend.open_conn_count(), 0);
        assert_eq!(backend.open_listener_count(), 0);
    }

    #[test]
    fn unread_tail_does_not_retain_all_preceding_traffic() {
        let h = heap();
        let mut backend = InMemoryDirectNet::new(h.alloc());
        let (listener, addr) = backend.listen(&Address::Tcp("127.0.0.1:0".parse().unwrap())).unwrap();
        let client = backend.connect(&addr).unwrap();
        let (server, _) = backend.accept(listener).unwrap();
        assert_eq!(backend.send(client, &[0]), Ok(1));
        for byte in 1u8..=64 {
            assert_eq!(backend.send(client, &[byte]), Ok(1));
            let mut dst = [0];
            assert_eq!(backend.recv(server, &mut dst), Ok(1));
            assert_eq!(dst, [byte - 1]);
            assert_eq!(backend.conns[backend.find_conn_idx(server).unwrap()].inbox.len(), 1);
        }
        backend.close_conn(client).unwrap();
        backend.close_conn(server).unwrap();
        backend.unlisten(listener).unwrap();
    }

    #[test]
    fn native_capacity_is_reserved_before_connect() {
        let mut native = NativeDirectNet::with_limits(1, 0);
        let addr = Address::Tcp("127.0.0.1:0".parse().unwrap());
        assert!(matches!(
            native.connect(&addr),
            Err(NetError::Io { message, .. }) if message.contains("connection table full")
        ));
        assert_eq!(native.open_conn_count(), 0);
    }

    #[test]
    fn direct_net_handler_native_matches_in_memory_byte_for_byte() {
        let h = heap();
        let mut request_payload = [0u8; 257];
        for (i, slot) in request_payload.iter_mut().enumerate() {
            *slot = i.wrapping_mul(37).wrapping_add(11).to_le_bytes()[0];
        }
        let mut reply_payload = [0u8; 193];
        for (i, slot) in reply_payload.iter_mut().enumerate() {
            *slot = i.wrapping_mul(53).wrapping_add(29).to_le_bytes()[0];
        }

        // Exercise short-write and short-read chunk caps in InMemoryDirectNet.
        let mut in_mem = InMemoryDirectNet::new(h.alloc())
            .with_max_write_chunk(13)
            .with_max_read_chunk(19);
        let (mem_server_got, mem_client_got) =
            run_echo_framing_sequence(&mut in_mem, &request_payload, &reply_payload, h.alloc());

        assert_eq!(mem_server_got.as_slice(), &request_payload[..]);
        assert_eq!(mem_client_got.as_slice(), &reply_payload[..]);
        assert_eq!(in_mem.open_conn_count(), 0);
        assert_eq!(in_mem.open_listener_count(), 0);

        // NativeDirectNet reports Unsupported for bind and connect outside Unix.
        #[cfg(unix)]
        {
            let mut native = NativeDirectNet::new();
            let (nat_server_got, nat_client_got) =
                run_echo_framing_sequence(&mut native, &request_payload, &reply_payload, h.alloc());
            assert_eq!(mem_server_got.as_slice(), nat_server_got.as_slice());
            assert_eq!(mem_client_got.as_slice(), nat_client_got.as_slice());
            assert_eq!(native.open_conn_count(), 0);
            assert_eq!(native.open_listener_count(), 0);
            nat_server_got.release();
            nat_client_got.release();
        }
        mem_server_got.release();
        mem_client_got.release();
    }

    #[test]
    fn direct_net_handler_catches_leaked_conn_and_stale_handle() {
        let h = heap();
        let mut in_mem = InMemoryDirectNet::new(h.alloc());

        with_brand(|brand| {
            let mut handler = DirectNetHandler::new(&mut in_mem, TaskId(802), brand, h.alloc());

            let listener = handler
                .perform(
                    Listen::new(ListenOpts {
                        addr: Address::Tcp("127.0.0.1:0".parse().unwrap()),
                    }),
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap()
                .unwrap();
            let bound_addr = handler.listener_addr(&listener).unwrap().clone();

            let client = handler
                .perform(Connect::new(ConnectOpts { addr: bound_addr }), |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap()
                .unwrap();
            let server = handler
                .perform(listener.accept(), |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap()
                .unwrap();

            // Close `client` cleanly, then verify stale handle reuse is rejected across Send/Recv/Close.
            let stale_conn = client.id();
            assert_eq!(
                handler
                    .perform(client.close(), |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    })
                    .unwrap(),
                Ok(())
            );

            let stale_send = handler
                .perform(
                    SendFrom {
                        conn: stale_conn,
                        buf: DmaBuf::from_slice_in(b"stale", h.alloc()),
                    },
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap();
            match stale_send {
                Err(be) => {
                    assert!(matches!(be.error, NetError::StaleHandle(HandleError::Stale { .. })));
                    be.buf.release();
                }
                Ok(buf) => {
                    buf.release();
                    panic!("stale conn send must fail with StaleHandle");
                }
            }

            let stale_recv = handler
                .perform(
                    RecvInto {
                        conn: stale_conn,
                        buf: DmaBuf::with_capacity_in(ByteLen(16), h.alloc()),
                    },
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap();
            match stale_recv {
                Err(be) => {
                    assert!(matches!(be.error, NetError::StaleHandle(HandleError::Stale { .. })));
                    be.buf.release();
                }
                Ok(filled) => {
                    filled.buf.release();
                    panic!("stale conn recv must fail with StaleHandle");
                }
            }

            let stale_close = handler
                .perform(CloseConn { conn: stale_conn }, |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap();
            assert!(matches!(stale_close, Err(NetError::StaleHandle(HandleError::Stale { .. }))));

            // Close `listener` cleanly and verify stale Accept is rejected.
            let stale_listener = listener.id();
            assert_eq!(
                handler
                    .perform(listener.unlisten(), |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    })
                    .unwrap(),
                Ok(())
            );
            let stale_accept = handler
                .perform(Accept { listener: stale_listener }, |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap();
            match stale_accept {
                Err(NetError::StaleHandle(HandleError::Stale { .. })) => {}
                Ok(conn) => {
                    _ = conn.into_id();
                    panic!("stale accept must fail with StaleHandle");
                }
                Err(other) => panic!("expected StaleHandle on stale accept, got {other:?}"),
            }

            // Deliberately leak `server` without calling `server.close()`:
            // `finish_checked` must fail loudly with `LeakedHandles` AND reclaim the backend conn.
            _ = server.into_id();
            assert_eq!(
                handler.finish_checked(),
                Err(DirectNetHandlerError::LeakedHandles(LeakedHandles {
                    task: TaskId(802),
                    count: 1,
                }))
            );
        });

        assert_eq!(in_mem.open_conn_count(), 0);
        assert_eq!(in_mem.open_listener_count(), 0);
    }
}
