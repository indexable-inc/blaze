//! Direct-style `.do` Actor & TCP-Capability API (`bstd::actors`).
//!
//! Concurrent and serverless Blaze services are written as plain direct-style functions whose
//! capabilities are derived straight from `fn main()`'s `using` clause — zero TOML actor wiring,
//! zero callback-trait boilerplate, zero raw OS threads, and zero `Arc<Mutex<T>>`:
//!
//! ```ignore
//! fn main() using tcp: TcpListen<25565>, actors: Actors {
//!     // Normal locals hoist automatically into `main`'s `.do` coroutine frame and pack into a
//!     // contiguous relocatable `TenantMemorySlice` (no `state: &mut S` entry parameter).
//!     let mut world = World::new();
//!     let shard_00 = actors.spawn::<ShardMsg>(REGION_SHARD_PROGRAM).do?;
//!     loop {
//!         let conn = tcp.accept().do?;
//!         let player = actors.spawn_with(PLAYER_PROGRAM, PlayerMsg::Attach { conn, shard: shard_00 }).do?;
//!         tcp.rebind(conn, player).do?;
//!     }
//! }
//! ```
//!
//! # Architecture
//! - **0-byte `Copy` capabilities (`#[blaze::capability]`):** [`Actors`], [`TcpListen<PORT>`], and
//!   [`Tcp`] carry zero runtime storage (`size_of == 0`), cannot be stored inside `#![blaze::sans_io]`
//!   state ADTs, and produce inert linear [`blaze_machine::Request`] values for `.do` suspension.
//! - **Location-transparent typed handles (`#[blaze::handle]`):** [`ActorRef<M>`] is a 16-byte
//!   `Copy` `(program_id, instance_id)` handle carrying compile-time message type safety via
//!   `PhantomData<fn(M)>` with zero raw pointers; [`ConnHandle`] is a transferable host-owned TCP
//!   connection handle `(node_id, conn_id)` that survives [`TcpListen::rebind`] across actors
//!   without disconnecting the peer.
//! - **Uniform sans-IO requests (`blaze_machine::Request`):** [`SpawnReq`], [`SendReq`],
//!   [`RecvReq`], [`AcceptReq`], [`RebindConnReq`], [`TcpRecvReq`], [`TcpSendReq`], and
//!   [`TcpCloseReq`] drive both native host runtimes and the zero-heap deterministic
//!   [`SimActorRuntime`] through one [`blaze_machine::Handler`] interface.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::{fmt, hash, marker::PhantomData, mem::size_of};

use blaze_machine::{Handler, Perform, Request};
use blaze_own::FixedVec;

/// Default maximum byte slice length requested by [`Tcp::recv`].
pub const DEFAULT_TCP_RECV_MAX: usize = 4096;

/// Default bounded actor-table capacity in [`SimActorRuntime`] (rule 18 `bounded-progress`).
pub const SIM_DEFAULT_MAX_ACTORS: usize = 16;

/// Default bounded per-actor mailbox capacity in [`SimActorRuntime`] (rule 18 `bounded-progress`).
pub const SIM_DEFAULT_MAILBOX_CAP: usize = 16;

/// Default bounded TCP connection-table capacity in [`SimActorRuntime`] (rule 18).
pub const SIM_DEFAULT_MAX_CONNS: usize = 16;

/// Default bounded per-direction TCP stream buffer size in [`SimActorRuntime`] (rule 18).
pub const SIM_DEFAULT_TCP_BUF_CAP: usize = 256;

// ---------------------------------------------------------------------------
// 1. Typed location-transparent handles (`#[blaze::handle]`)
// ---------------------------------------------------------------------------

/// Type-erased 16-byte actor identity `(program_id, instance_id)` used by drivers, error
/// diagnostics, and [`SimActorRuntime`] routing tables.
#[blaze::handle]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ActorId {
    /// Content-addressed / registered program identifier for this actor's code.
    pub program_id: u64,
    /// Unique instance identifier within the runtime cluster.
    pub instance_id: u64,
}

const _: () = assert!(size_of::<ActorId>() == 16);

impl ActorId {
    /// Constructs a raw [`ActorId`] from its `(program_id, instance_id)` pair.
    #[inline]
    pub const fn new(program_id: u64, instance_id: u64) -> Self {
        Self { program_id, instance_id }
    }
}

impl fmt::Display for ActorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "actor#{}:{}", self.program_id, self.instance_id)
    }
}

/// 16-byte `Copy`, location-transparent typed handle to an actor accepting messages of type `M`.
///
/// Carries zero raw pointers and remains `Copy` regardless of whether `M` itself is `Copy` (for
/// example, linear entity-handoff messages). Safe to store inside `#![blaze::sans_io]` state
/// structs and send across actor boundaries.
#[blaze::handle]
pub struct ActorRef<M> {
    /// Content-addressed / registered program identifier of the target actor.
    pub program_id: u64,
    /// Unique instance identifier of the target actor.
    pub instance_id: u64,
    _msg: PhantomData<fn(M)>,
}

const _: () = assert!(size_of::<ActorRef<()>>() == 16);
const _: () = assert!(size_of::<ActorRef<[u8; 64]>>() == 16);

impl<M> ActorRef<M> {
    /// Constructs a typed [`ActorRef<M>`] from its `(program_id, instance_id)` pair.
    #[inline]
    pub const fn new(program_id: u64, instance_id: u64) -> Self {
        Self { program_id, instance_id, _msg: PhantomData }
    }

    /// Returns the target actor's program identifier.
    #[inline]
    pub const fn program_id(self) -> u64 {
        self.program_id
    }

    /// Returns the target actor's instance identifier.
    #[inline]
    pub const fn instance_id(self) -> u64 {
        self.instance_id
    }

    /// Returns the type-erased 16-byte [`ActorId`] for routing and diagnostics.
    #[inline]
    pub const fn raw_id(self) -> ActorId {
        ActorId { program_id: self.program_id, instance_id: self.instance_id }
    }

    /// Builds a typed [`SendReq<M>`] delivering `msg` to this actor (`actor.send(msg).do`).
    #[inline]
    pub const fn send(self, msg: M) -> SendReq<M> {
        SendReq { target: self, msg }
    }
}

impl<M> Clone for ActorRef<M> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<M> Copy for ActorRef<M> {}

impl<M> PartialEq for ActorRef<M> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.program_id == other.program_id && self.instance_id == other.instance_id
    }
}

impl<M> Eq for ActorRef<M> {}

impl<M> PartialOrd for ActorRef<M> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<M> Ord for ActorRef<M> {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        (self.program_id, self.instance_id).cmp(&(other.program_id, other.instance_id))
    }
}

impl<M> hash::Hash for ActorRef<M> {
    #[inline]
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.program_id.hash(state);
        self.instance_id.hash(state);
    }
}

impl<M> fmt::Debug for ActorRef<M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ActorRef")
            .field("program_id", &self.program_id)
            .field("instance_id", &self.instance_id)
            .finish()
    }
}

impl<M> fmt::Display for ActorRef<M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "actor#{}:{}", self.program_id, self.instance_id)
    }
}

/// Transferable host-owned TCP connection handle `(node_id, conn_id)`.
///
/// The underlying socket remains owned by the host runtime across [`TcpListen::rebind`] and
/// [`Tcp::rebind`], allowing zero-disconnect connection handoff from an accept coordinator to a
/// dedicated per-player actor or shard without tearing down the peer TCP stream.
#[blaze::handle]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConnHandle {
    /// Host node identifier that owns the underlying OS socket descriptor.
    pub node_id: u32,
    /// Host-unique monotonic connection identifier on `node_id`.
    pub conn_id: u64,
}

impl ConnHandle {
    /// Constructs a [`ConnHandle`] from its host `node_id` and `conn_id`.
    #[inline]
    pub const fn new(node_id: u32, conn_id: u64) -> Self {
        Self { node_id, conn_id }
    }
}

impl fmt::Display for ConnHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "conn#{}:{}", self.node_id, self.conn_id)
    }
}

// ---------------------------------------------------------------------------
// 2. Typed errors (rule 19 `errors-name-the-thing`, rule 3 `no-fallback`)
// ---------------------------------------------------------------------------

/// Typed failure returned by actor spawn, send, and receive requests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ActorError {
    /// Spawn requested a program identifier not registered with the host runtime.
    UnknownProgram { program_id: u64 },
    /// Target actor does not exist in the runtime actor table.
    UnknownActor { actor: ActorId },
    /// Actor table reached its bounded capacity (rule 18 `bounded-progress`).
    ActorTableFull { max_actors: usize },
    /// Target actor's bounded mailbox is full (rule 18 `bounded-progress`).
    MailboxFull { actor: ActorId, capacity: usize },
    /// Actor mailbox has no queued message ready to receive.
    MailboxEmpty { actor: ActorId },
    /// Target actor has stopped and can no longer receive messages.
    ActorStopped { actor: ActorId },
    /// Envelope delivered to `actor` did not match the expected typed message `M`.
    MessageTypeMismatch { actor: ActorId },
}

impl fmt::Display for ActorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ActorError::UnknownProgram { program_id } => {
                write!(f, "actor spawn failed: unknown program id {program_id}")
            }
            ActorError::UnknownActor { actor } => write!(f, "unknown actor {actor}"),
            ActorError::ActorTableFull { max_actors } => {
                write!(f, "actor table full (bounded capacity {max_actors})")
            }
            ActorError::MailboxFull { actor, capacity } => {
                write!(f, "mailbox full for {actor} (capacity {capacity})")
            }
            ActorError::MailboxEmpty { actor } => write!(f, "mailbox empty for {actor}"),
            ActorError::ActorStopped { actor } => write!(f, "actor {actor} has stopped"),
            ActorError::MessageTypeMismatch { actor } => {
                write!(f, "message type mismatch delivered to {actor}")
            }
        }
    }
}

/// Typed failure returned by TCP listen, accept, rebind, and socket I/O requests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TcpError {
    /// No incoming connection is currently queued on `port`.
    NoPendingConnection { port: u16 },
    /// Connection handle does not match any active host socket.
    UnknownConnection { conn: ConnHandle },
    /// Connection was already closed.
    ConnectionClosed { conn: ConnHandle },
    /// Calling actor does not currently own `conn` (for example, after `tcp.rebind`).
    NotOwner { conn: ConnHandle, caller: ActorId, owner: ActorId },
    /// Rebind target actor does not exist or has stopped.
    TargetActorUnknown { target: ActorId },
    /// Host connection table reached its bounded capacity (rule 18).
    ConnTableFull { max_conns: usize },
    /// Per-connection stream buffer reached its bounded capacity (rule 18).
    BufferFull { conn: ConnHandle, capacity: usize },
    /// No unread bytes are currently buffered for `conn`.
    WouldBlock { conn: ConnHandle },
}

impl fmt::Display for TcpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TcpError::NoPendingConnection { port } => {
                write!(f, "no pending TCP connection on port {port}")
            }
            TcpError::UnknownConnection { conn } => write!(f, "unknown TCP connection {conn}"),
            TcpError::ConnectionClosed { conn } => write!(f, "TCP connection {conn} is closed"),
            TcpError::NotOwner { conn, caller, owner } => {
                write!(f, "actor {caller} does not own {conn} (owned by {owner})")
            }
            TcpError::TargetActorUnknown { target } => {
                write!(f, "cannot rebind TCP connection to unknown actor {target}")
            }
            TcpError::ConnTableFull { max_conns } => {
                write!(f, "TCP connection table full (bounded capacity {max_conns})")
            }
            TcpError::BufferFull { conn, capacity } => {
                write!(f, "TCP buffer full for {conn} (capacity {capacity} bytes)")
            }
            TcpError::WouldBlock { conn } => write!(f, "TCP recv would block on {conn}"),
        }
    }
}

// ---------------------------------------------------------------------------
// 3. 0-byte `Copy` Capabilities (`#[blaze::capability]`)
// ---------------------------------------------------------------------------

/// 0-byte `Copy` capability granting authority to spawn actors and receive/send typed messages.
///
/// Declared directly in `fn main() using actors: Actors` (zero TOML wiring). Because it carries
/// `#[blaze::capability]`, `#![blaze::sans_io]` ADTs cannot store it as a field.
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Actors {
    _priv: (),
}

const _: () = assert!(size_of::<Actors>() == 0);

impl Actors {
    /// Mints an [`Actors`] capability grant for a host runtime driver or simulation harness.
    #[inline(always)]
    pub const fn grant_for_driver() -> Self {
        Self { _priv: () }
    }

    /// Builds a [`SpawnReq<M>`] spawning a new actor running `program_id` with an empty mailbox.
    #[inline]
    pub const fn spawn<M>(self, program_id: u64) -> SpawnReq<M> {
        SpawnReq { program_id, initial_msg: None }
    }

    /// Builds a [`SpawnReq<M>`] spawning a new actor running `program_id` and atomically seeding
    /// its mailbox with `initial_msg` before it first runs.
    #[inline]
    pub const fn spawn_with<M>(self, program_id: u64, initial_msg: M) -> SpawnReq<M> {
        SpawnReq { program_id, initial_msg: Some(initial_msg) }
    }

    /// Builds a [`SendReq<M>`] delivering `msg` to `target`.
    #[inline]
    pub const fn send<M>(self, target: ActorRef<M>, msg: M) -> SendReq<M> {
        SendReq { target, msg }
    }

    /// Builds a [`RecvReq<M>`] suspending until the calling actor receives its next message `M`.
    #[inline]
    pub const fn recv<M>(self) -> RecvReq<M> {
        RecvReq { _msg: PhantomData }
    }
}

/// 0-byte `Copy` capability representing a compile-time port-bound TCP listen grant.
///
/// Declared directly in `fn main() using tcp: TcpListen<25565>` so the host runtime binds port
/// `PORT` from the signature itself without external TOML service manifests.
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TcpListen<const PORT: u16> {
    _priv: (),
}

const _: () = assert!(size_of::<TcpListen<25565>>() == 0);

impl<const PORT: u16> TcpListen<PORT> {
    /// Mints a [`TcpListen<PORT>`] capability grant for a host runtime driver or simulation.
    #[inline(always)]
    pub const fn grant_for_driver() -> Self {
        Self { _priv: () }
    }

    /// Returns the statically bound TCP port number `PORT`.
    #[inline(always)]
    pub const fn port(self) -> u16 {
        PORT
    }

    /// Builds an [`AcceptReq<PORT>`] suspending until the next client connects to `PORT`.
    #[inline]
    pub const fn accept(self) -> AcceptReq<PORT> {
        AcceptReq { _priv: () }
    }

    /// Builds a [`RebindConnReq<M>`] atomically transferring ownership of `conn` to `actor`
    /// with zero TCP disconnect and zero dropped bytes.
    #[inline]
    pub const fn rebind<M>(self, conn: ConnHandle, actor: ActorRef<M>) -> RebindConnReq<M> {
        RebindConnReq { conn, target: actor }
    }
}

/// 0-byte `Copy` capability granting socket I/O authority over actor-owned [`ConnHandle`]s.
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Tcp {
    _priv: (),
}

const _: () = assert!(size_of::<Tcp>() == 0);

impl Tcp {
    /// Mints a [`Tcp`] capability grant for a host runtime driver or simulation harness.
    #[inline(always)]
    pub const fn grant_for_driver() -> Self {
        Self { _priv: () }
    }

    /// Builds a [`TcpRecvReq`] reading up to [`DEFAULT_TCP_RECV_MAX`] bytes from `conn`.
    #[inline]
    pub const fn recv(self, conn: ConnHandle) -> TcpRecvReq {
        TcpRecvReq { conn, max_bytes: DEFAULT_TCP_RECV_MAX }
    }

    /// Builds a [`TcpRecvReq`] reading up to `max_bytes` bytes from `conn`.
    #[inline]
    pub const fn recv_max(self, conn: ConnHandle, max_bytes: usize) -> TcpRecvReq {
        TcpRecvReq { conn, max_bytes }
    }

    /// Builds a [`TcpSendReq`] writing `bytes` onto `conn` without heap allocation.
    #[inline]
    pub const fn send<'a>(self, conn: ConnHandle, bytes: &'a [u8]) -> TcpSendReq<'a> {
        TcpSendReq { conn, bytes }
    }

    /// Builds a [`RebindConnReq<M>`] transferring ownership of an actor-owned `conn` to `actor`.
    #[inline]
    pub const fn rebind<M>(self, conn: ConnHandle, actor: ActorRef<M>) -> RebindConnReq<M> {
        RebindConnReq { conn, target: actor }
    }

    /// Builds a [`TcpCloseReq`] closing `conn` cleanly.
    #[inline]
    pub const fn close(self, conn: ConnHandle) -> TcpCloseReq {
        TcpCloseReq { conn }
    }
}

// ---------------------------------------------------------------------------
// 4. Uniform Sans-IO Requests (`blaze_machine::Request`)
// ---------------------------------------------------------------------------

/// Linear request spawning a new typed actor running `program_id`.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct SpawnReq<M> {
    /// Program identifier for the spawned actor.
    pub program_id: u64,
    /// Optional initial message atomically enqueued into the spawned actor's mailbox.
    pub initial_msg: Option<M>,
}

impl<M> SpawnReq<M> {
    /// Consumes this request into `(program_id, initial_msg)`.
    #[blaze::consumes]
    #[inline]
    pub fn into_parts(self) -> (u64, Option<M>) {
        (self.program_id, self.initial_msg)
    }
}

impl<M> Request for SpawnReq<M> {
    type Answer<'s> = Result<ActorRef<M>, ActorError>;
}

/// Linear request sending a typed message `msg` to `target`.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct SendReq<M> {
    /// Location-transparent recipient handle.
    pub target: ActorRef<M>,
    /// Owned message value moved into the recipient's mailbox.
    pub msg: M,
}

impl<M> SendReq<M> {
    /// Consumes this request into `(target, msg)`.
    #[blaze::consumes]
    #[inline]
    pub fn into_parts(self) -> (ActorRef<M>, M) {
        (self.target, self.msg)
    }
}

impl<M> Request for SendReq<M> {
    type Answer<'s> = Result<(), ActorError>;
}

/// Linear request receiving the calling actor's next typed message `M`.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct RecvReq<M> {
    _msg: PhantomData<fn() -> M>,
}

impl<M> RecvReq<M> {
    /// Consumes this request token when serviced by a handler.
    #[blaze::consumes]
    #[inline]
    pub const fn consume(self) {}
}

impl<M> Request for RecvReq<M> {
    type Answer<'s> = Result<M, ActorError>;
}

/// Linear request accepting the next inbound TCP connection on compile-time port `PORT`.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct AcceptReq<const PORT: u16> {
    _priv: (),
}

impl<const PORT: u16> AcceptReq<PORT> {
    /// Consumes this request token when serviced by a handler.
    #[blaze::consumes]
    #[inline]
    pub const fn consume(self) {}
}

impl<const PORT: u16> Request for AcceptReq<PORT> {
    type Answer<'s> = Result<ConnHandle, TcpError>;
}

/// Linear request rebinding ownership of host-owned `conn` to `target` without disconnecting.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct RebindConnReq<M> {
    /// Host connection handle to transfer.
    pub conn: ConnHandle,
    /// New owning actor handle.
    pub target: ActorRef<M>,
}

impl<M> RebindConnReq<M> {
    /// Consumes this request into `(conn, target)`.
    #[blaze::consumes]
    #[inline]
    pub const fn into_parts(self) -> (ConnHandle, ActorRef<M>) {
        (self.conn, self.target)
    }
}

impl<M> Request for RebindConnReq<M> {
    type Answer<'s> = Result<(), TcpError>;
}

/// Linear request receiving up to `max_bytes` bytes from `conn` into driver scratch storage.
///
/// Answer borrows `&'s [u8]` directly from the driver/runtime buffer with zero heap allocation;
/// an empty slice `&[]` signals clean peer EOF.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct TcpRecvReq {
    /// Connection handle owned by the calling actor.
    pub conn: ConnHandle,
    /// Maximum bytes to read in this step.
    pub max_bytes: usize,
}

impl TcpRecvReq {
    /// Consumes this request into `(conn, max_bytes)`.
    #[blaze::consumes]
    #[inline]
    pub const fn into_parts(self) -> (ConnHandle, usize) {
        (self.conn, self.max_bytes)
    }
}

impl Request for TcpRecvReq {
    type Answer<'s> = Result<&'s [u8], TcpError>;
}

/// Linear request writing a borrowed byte slice onto `conn` with zero heap allocation.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct TcpSendReq<'a> {
    /// Connection handle owned by the calling actor.
    pub conn: ConnHandle,
    /// Borrowed payload bytes to transmit.
    pub bytes: &'a [u8],
}

impl<'a> TcpSendReq<'a> {
    /// Consumes this request into `(conn, bytes)`.
    #[blaze::consumes]
    #[inline]
    pub const fn into_parts(self) -> (ConnHandle, &'a [u8]) {
        (self.conn, self.bytes)
    }
}

impl<'a> Request for TcpSendReq<'a> {
    type Answer<'s> = Result<usize, TcpError>;
}

/// Linear request closing `conn` cleanly.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct TcpCloseReq {
    /// Connection handle owned by the calling actor.
    pub conn: ConnHandle,
}

impl TcpCloseReq {
    /// Consumes this request into its [`ConnHandle`].
    #[blaze::consumes]
    #[inline]
    pub const fn into_conn(self) -> ConnHandle {
        self.conn
    }
}

impl Request for TcpCloseReq {
    type Answer<'s> = Result<(), TcpError>;
}

// ---------------------------------------------------------------------------
// 5. Zero-Heap Deterministic Simulation Runtime (`SimActorRuntime`)
// ---------------------------------------------------------------------------

/// Fixed-capacity O(1) inline FIFO queue with zero heap allocation and zero `Copy` bound on `T`.
struct InlineQueue<T, const CAP: usize> {
    slots: [Option<T>; CAP],
    head: usize,
    len: usize,
}

impl<T, const CAP: usize> InlineQueue<T, CAP> {
    fn new() -> Self {
        Self { slots: core::array::from_fn(|_| None), head: 0, len: 0 }
    }

    #[inline]
    const fn len(&self) -> usize {
        self.len
    }

    fn push(&mut self, value: T) -> Result<(), T> {
        if self.len == CAP || CAP == 0 {
            return Err(value);
        }
        let tail = (self.head + self.len) % CAP;
        self.slots[tail] = Some(value);
        self.len += 1;
        Ok(())
    }

    fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 || CAP == 0 {
            return None;
        }
        let item = self.slots[self.head].take();
        self.head = (self.head + 1) % CAP;
        self.len -= 1;
        item
    }
}

struct SimActorSlot<E, const MAILBOX_CAP: usize> {
    id: ActorId,
    alive: bool,
    inbox: InlineQueue<E, MAILBOX_CAP>,
}

struct SimTcpConn<const BUF_CAP: usize> {
    handle: ConnHandle,
    port: u16,
    owner: Option<ActorId>,
    closed: bool,
    rebind_count: u32,
    disconnect_count: u32,
    client_to_server: FixedVec<u8, BUF_CAP>,
    c2s_pos: usize,
    server_to_client: FixedVec<u8, BUF_CAP>,
}

/// Zero-heap, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic actor + TCP simulation
/// runtime with bounded inline tables (rule 18 `bounded-progress`) and zero stored allocators.
///
/// Executes [`SpawnReq`], [`SendReq`], [`RecvReq`], [`AcceptReq`], [`RebindConnReq`],
/// [`TcpRecvReq`], [`TcpSendReq`], and [`TcpCloseReq`] directly or through the uniform
/// [`blaze_machine::Handler`] adapter [`SimActorContext`].
pub struct SimActorRuntime<
    E,
    const MAX_ACTORS: usize = SIM_DEFAULT_MAX_ACTORS,
    const MAILBOX_CAP: usize = SIM_DEFAULT_MAILBOX_CAP,
    const MAX_CONNS: usize = SIM_DEFAULT_MAX_CONNS,
    const BUF_CAP: usize = SIM_DEFAULT_TCP_BUF_CAP,
> {
    node_id: u32,
    next_instance_id: u64,
    next_conn_id: u64,
    actors: [Option<SimActorSlot<E, MAILBOX_CAP>>; MAX_ACTORS],
    actor_count: usize,
    conns: [Option<SimTcpConn<BUF_CAP>>; MAX_CONNS],
    conn_count: usize,
    pending_accepts: InlineQueue<ConnHandle, MAX_CONNS>,
}

impl<
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> SimActorRuntime<E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    /// Creates an empty deterministic simulation runtime for host node `node_id`.
    pub fn new(node_id: u32) -> Self {
        Self {
            node_id,
            next_instance_id: 1,
            next_conn_id: 1,
            actors: core::array::from_fn(|_| None),
            actor_count: 0,
            conns: core::array::from_fn(|_| None),
            conn_count: 0,
            pending_accepts: InlineQueue::new(),
        }
    }

    /// Mints the 0-byte [`Actors`] capability for simulated actors running on this runtime.
    #[inline(always)]
    pub const fn actors(&self) -> Actors {
        Actors::grant_for_driver()
    }

    /// Mints a 0-byte [`TcpListen<PORT>`] capability for simulated listeners on `PORT`.
    #[inline(always)]
    pub const fn tcp_listen<const PORT: u16>(&self) -> TcpListen<PORT> {
        TcpListen::grant_for_driver()
    }

    /// Mints the 0-byte [`Tcp`] capability for simulated socket I/O.
    #[inline(always)]
    pub const fn tcp(&self) -> Tcp {
        Tcp::grant_for_driver()
    }

    /// Creates a [`SimActorContext`] binding `caller` as the active actor for [`Handler`] calls.
    #[inline]
    pub fn context_for(
        &mut self,
        caller: ActorId,
    ) -> SimActorContext<'_, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP> {
        SimActorContext { runtime: self, caller, recv_scratch: [0u8; BUF_CAP] }
    }

    /// Registers a root actor (for example, `main`) directly in the runtime actor table.
    pub fn register_actor<M>(&mut self, program_id: u64) -> Result<ActorRef<M>, ActorError> {
        let slot_idx = self
            .actors
            .iter()
            .position(Option::is_none)
            .ok_or(ActorError::ActorTableFull { max_actors: MAX_ACTORS })?;
        let instance_id = self.next_instance_id;
        self.next_instance_id += 1;
        let id = ActorId::new(program_id, instance_id);
        self.actors[slot_idx] = Some(SimActorSlot { id, alive: true, inbox: InlineQueue::new() });
        self.actor_count += 1;
        Ok(ActorRef::new(program_id, instance_id))
    }

    /// Injects a simulated external TCP client connection onto `port`'s accept queue.
    pub fn inject_tcp_connect(&mut self, port: u16) -> Result<ConnHandle, TcpError> {
        let slot_idx = self
            .conns
            .iter()
            .position(Option::is_none)
            .ok_or(TcpError::ConnTableFull { max_conns: MAX_CONNS })?;
        let conn_id = self.next_conn_id;
        self.next_conn_id += 1;
        let handle = ConnHandle::new(self.node_id, conn_id);
        if self.pending_accepts.push(handle).is_err() {
            return Err(TcpError::ConnTableFull { max_conns: MAX_CONNS });
        }
        self.conns[slot_idx] = Some(SimTcpConn {
            handle,
            port,
            owner: None,
            closed: false,
            rebind_count: 0,
            disconnect_count: 0,
            client_to_server: FixedVec::new(),
            c2s_pos: 0,
            server_to_client: FixedVec::new(),
        });
        self.conn_count += 1;
        Ok(handle)
    }

    /// Enqueues inbound bytes from the remote TCP client onto `conn`.
    pub fn inject_client_bytes(&mut self, conn: ConnHandle, bytes: &[u8]) -> Result<(), TcpError> {
        let slot = self.find_conn_mut(conn)?;
        if slot.closed {
            return Err(TcpError::ConnectionClosed { conn });
        }
        if slot.client_to_server.len() + bytes.len() > BUF_CAP {
            return Err(TcpError::BufferFull { conn, capacity: BUF_CAP });
        }
        for &b in bytes {
            let _ = slot.client_to_server.push(b);
        }
        Ok(())
    }

    /// Reads all outbound bytes written by actors to the remote TCP client on `conn`.
    pub fn sent_to_client(&self, conn: ConnHandle) -> Result<&[u8], TcpError> {
        let slot = self.find_conn(conn)?;
        Ok(slot.server_to_client.as_slice())
    }

    /// Returns whether `conn` is currently open (not closed).
    pub fn conn_is_open(&self, conn: ConnHandle) -> bool {
        self.find_conn(conn).is_ok_and(|c| !c.closed)
    }

    /// Returns the actor that currently owns `conn`, if accepted.
    pub fn conn_owner(&self, conn: ConnHandle) -> Option<ActorId> {
        self.find_conn(conn).ok().and_then(|c| c.owner)
    }

    /// Returns how many times `conn` has been atomically rebound across actors.
    pub fn conn_rebind_count(&self, conn: ConnHandle) -> u32 {
        self.find_conn(conn).map_or(0, |c| c.rebind_count)
    }

    /// Returns how many times `conn` was disconnected/closed.
    pub fn conn_disconnect_count(&self, conn: ConnHandle) -> u32 {
        self.find_conn(conn).map_or(0, |c| c.disconnect_count)
    }

    /// Returns the number of queued messages currently in `actor`'s mailbox.
    pub fn mailbox_len(&self, actor: ActorId) -> usize {
        self.find_actor(actor).map_or(0, |a| a.inbox.len())
    }

    /// Returns the number of active actors currently registered in this runtime.
    #[inline]
    pub const fn actor_count(&self) -> usize {
        self.actor_count
    }

    /// Executes a [`SpawnReq<M>`], allocating a fresh actor slot and optionally enqueueing its
    /// initial message.
    pub fn exec_spawn<M>(
        &mut self,
        #[blaze::consumes] req: SpawnReq<M>,
    ) -> Result<ActorRef<M>, ActorError>
    where
        E: From<M>,
    {
        let (program_id, initial_msg) = req.into_parts();
        if program_id == 0 {
            return Err(ActorError::UnknownProgram { program_id });
        }
        let actor_ref = self.register_actor::<M>(program_id)?;
        if let Some(msg) = initial_msg {
            let slot = self.find_actor_mut(actor_ref.raw_id())?;
            if slot.inbox.push(E::from(msg)).is_err() {
                return Err(ActorError::MailboxFull {
                    actor: actor_ref.raw_id(),
                    capacity: MAILBOX_CAP,
                });
            }
        }
        Ok(actor_ref)
    }

    /// Executes a [`SendReq<M>`], moving `msg` into `target`'s bounded FIFO mailbox.
    pub fn exec_send<M>(&mut self, #[blaze::consumes] req: SendReq<M>) -> Result<(), ActorError>
    where
        E: From<M>,
    {
        let (target, msg) = req.into_parts();
        let actor = target.raw_id();
        let slot = self.find_actor_mut(actor)?;
        if !slot.alive {
            return Err(ActorError::ActorStopped { actor });
        }
        if slot.inbox.push(E::from(msg)).is_err() {
            return Err(ActorError::MailboxFull { actor, capacity: MAILBOX_CAP });
        }
        Ok(())
    }

    /// Executes a [`RecvReq<M>`] for `caller`, popping the next message from `caller`'s mailbox.
    pub fn exec_recv<M>(
        &mut self,
        caller: ActorRef<M>,
        #[blaze::consumes] req: RecvReq<M>,
    ) -> Result<M, ActorError>
    where
        E: TryInto<M>,
    {
        req.consume();
        self.exec_recv_by_id::<M>(caller.raw_id())
    }

    /// Executes a typed receive for raw `caller: ActorId`.
    pub fn exec_recv_by_id<M>(&mut self, caller: ActorId) -> Result<M, ActorError>
    where
        E: TryInto<M>,
    {
        let slot = self.find_actor_mut(caller)?;
        let env = slot.inbox.pop_front().ok_or(ActorError::MailboxEmpty { actor: caller })?;
        env.try_into().map_err(|_| ActorError::MessageTypeMismatch { actor: caller })
    }

    /// Executes an [`AcceptReq<PORT>`] on behalf of `caller`, assigning socket ownership to
    /// `caller`.
    pub fn exec_accept<const PORT: u16>(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: AcceptReq<PORT>,
    ) -> Result<ConnHandle, TcpError> {
        req.consume();
        let pending_len = self.pending_accepts.len();
        let mut matched: Option<ConnHandle> = None;
        for _ in 0..pending_len {
            let Some(handle) = self.pending_accepts.pop_front() else { break };
            let matches_port = self.find_conn(handle).is_ok_and(|c| c.port == PORT && !c.closed);
            if matched.is_none() && matches_port {
                matched = Some(handle);
            } else {
                let _ = self.pending_accepts.push(handle);
            }
        }
        let handle = matched.ok_or(TcpError::NoPendingConnection { port: PORT })?;
        let slot = self.find_conn_mut(handle)?;
        slot.owner = Some(caller);
        Ok(handle)
    }

    /// Executes a [`RebindConnReq<M>`], verifying `caller` owns `conn` and atomically reassigning
    /// socket ownership to `req.target` with zero disconnect and zero lost buffered bytes.
    pub fn exec_rebind<M>(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: RebindConnReq<M>,
    ) -> Result<(), TcpError> {
        let (conn, target) = req.into_parts();
        let target_id = target.raw_id();
        if !self.find_actor(target_id).is_ok_and(|a| a.alive) {
            return Err(TcpError::TargetActorUnknown { target: target_id });
        }
        let slot = self.find_conn_mut(conn)?;
        if slot.closed {
            return Err(TcpError::ConnectionClosed { conn });
        }
        match slot.owner {
            Some(owner) if owner == caller => {
                slot.owner = Some(target_id);
                slot.rebind_count += 1;
                Ok(())
            }
            Some(owner) => Err(TcpError::NotOwner { conn, caller, owner }),
            None => Err(TcpError::UnknownConnection { conn }),
        }
    }

    /// Executes a [`TcpRecvReq`] into caller-provided `scratch`, verifying `caller` owns `conn`.
    pub fn exec_tcp_recv<'s>(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: TcpRecvReq,
        scratch: &'s mut [u8],
    ) -> Result<&'s [u8], TcpError> {
        let (conn, max_bytes) = req.into_parts();
        let slot = self.find_conn_mut(conn)?;
        if slot.closed {
            return Err(TcpError::ConnectionClosed { conn });
        }
        match slot.owner {
            Some(owner) if owner == caller => {}
            Some(owner) => return Err(TcpError::NotOwner { conn, caller, owner }),
            None => return Err(TcpError::UnknownConnection { conn }),
        }
        let available = slot.client_to_server.len().saturating_sub(slot.c2s_pos);
        if available == 0 {
            return Err(TcpError::WouldBlock { conn });
        }
        let take = available.min(max_bytes).min(scratch.len());
        let src = &slot.client_to_server.as_slice()[slot.c2s_pos..slot.c2s_pos + take];
        scratch[..take].copy_from_slice(src);
        slot.c2s_pos += take;
        Ok(&scratch[..take])
    }

    /// Executes a [`TcpSendReq`], verifying `caller` owns `conn` and appending `bytes` to the
    /// outbound TCP stream.
    pub fn exec_tcp_send(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: TcpSendReq<'_>,
    ) -> Result<usize, TcpError> {
        let (conn, bytes) = req.into_parts();
        let slot = self.find_conn_mut(conn)?;
        if slot.closed {
            return Err(TcpError::ConnectionClosed { conn });
        }
        match slot.owner {
            Some(owner) if owner == caller => {}
            Some(owner) => return Err(TcpError::NotOwner { conn, caller, owner }),
            None => return Err(TcpError::UnknownConnection { conn }),
        }
        if slot.server_to_client.len() + bytes.len() > BUF_CAP {
            return Err(TcpError::BufferFull { conn, capacity: BUF_CAP });
        }
        for &b in bytes {
            let _ = slot.server_to_client.push(b);
        }
        Ok(bytes.len())
    }

    /// Executes a [`TcpCloseReq`], verifying `caller` owns `conn` and closing the socket cleanly.
    pub fn exec_tcp_close(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: TcpCloseReq,
    ) -> Result<(), TcpError> {
        let conn = req.into_conn();
        let slot = self.find_conn_mut(conn)?;
        if slot.closed {
            return Err(TcpError::ConnectionClosed { conn });
        }
        match slot.owner {
            Some(owner) if owner == caller => {
                slot.closed = true;
                slot.disconnect_count += 1;
                Ok(())
            }
            Some(owner) => Err(TcpError::NotOwner { conn, caller, owner }),
            None => Err(TcpError::UnknownConnection { conn }),
        }
    }

    fn find_actor(&self, actor: ActorId) -> Result<&SimActorSlot<E, MAILBOX_CAP>, ActorError> {
        self.actors
            .iter()
            .flatten()
            .find(|a| a.id == actor)
            .ok_or(ActorError::UnknownActor { actor })
    }

    fn find_actor_mut(
        &mut self,
        actor: ActorId,
    ) -> Result<&mut SimActorSlot<E, MAILBOX_CAP>, ActorError> {
        self.actors
            .iter_mut()
            .flatten()
            .find(|a| a.id == actor)
            .ok_or(ActorError::UnknownActor { actor })
    }

    fn find_conn(&self, conn: ConnHandle) -> Result<&SimTcpConn<BUF_CAP>, TcpError> {
        self.conns
            .iter()
            .flatten()
            .find(|c| c.handle == conn)
            .ok_or(TcpError::UnknownConnection { conn })
    }

    fn find_conn_mut(&mut self, conn: ConnHandle) -> Result<&mut SimTcpConn<BUF_CAP>, TcpError> {
        self.conns
            .iter_mut()
            .flatten()
            .find(|c| c.handle == conn)
            .ok_or(TcpError::UnknownConnection { conn })
    }
}

/// Scoped [`blaze_machine::Handler`] adapter binding an active `caller: ActorId` onto a
/// [`SimActorRuntime`] so any compiled `.do` [`blaze_machine::DoWorkflow`] or explicit
/// [`blaze_machine::Machine`] can be driven via [`blaze_machine::drive`] with zero heap
/// allocations.
pub struct SimActorContext<
    'rt,
    E,
    const MAX_ACTORS: usize = SIM_DEFAULT_MAX_ACTORS,
    const MAILBOX_CAP: usize = SIM_DEFAULT_MAILBOX_CAP,
    const MAX_CONNS: usize = SIM_DEFAULT_MAX_CONNS,
    const BUF_CAP: usize = SIM_DEFAULT_TCP_BUF_CAP,
> {
    runtime: &'rt mut SimActorRuntime<E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>,
    caller: ActorId,
    recv_scratch: [u8; BUF_CAP],
}

impl<
    'rt,
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    /// Returns the actor identity currently executing in this handler context.
    #[inline]
    pub const fn caller(&self) -> ActorId {
        self.caller
    }
}

impl<
    'rt,
    E,
    M,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<SpawnReq<M>> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: From<M>,
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: SpawnReq<M>,
        deliver: impl FnOnce(Perform<<SpawnReq<M> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_spawn(request);
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl<
    'rt,
    E,
    M,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<SendReq<M>> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: From<M>,
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: SendReq<M>,
        deliver: impl FnOnce(Perform<<SendReq<M> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_send(request);
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl<
    'rt,
    E,
    M,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<RecvReq<M>> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: TryInto<M>,
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: RecvReq<M>,
        deliver: impl FnOnce(Perform<<RecvReq<M> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        request.consume();
        let ans = self.runtime.exec_recv_by_id::<M>(self.caller);
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl<
    'rt,
    E,
    const PORT: u16,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<AcceptReq<PORT>> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: AcceptReq<PORT>,
        deliver: impl FnOnce(Perform<<AcceptReq<PORT> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_accept(self.caller, request);
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl<
    'rt,
    E,
    M,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<RebindConnReq<M>>
    for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: RebindConnReq<M>,
        deliver: impl FnOnce(Perform<<RebindConnReq<M> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_rebind(self.caller, request);
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl<
    'rt,
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<TcpRecvReq> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: TcpRecvReq,
        deliver: impl FnOnce(Perform<<TcpRecvReq as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_tcp_recv(self.caller, request, &mut self.recv_scratch);
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl<
    'rt,
    'a,
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<TcpSendReq<'a>> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: TcpSendReq<'a>,
        deliver: impl FnOnce(Perform<<TcpSendReq<'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_tcp_send(self.caller, request);
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl<
    'rt,
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<TcpCloseReq> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: TcpCloseReq,
        deliver: impl FnOnce(Perform<<TcpCloseReq as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_tcp_close(self.caller, request);
        Ok(deliver(Perform::Answered(ans)))
    }
}

// ---------------------------------------------------------------------------
// 6. Zero-Heap Deterministic Unit Tests (`actors::tests`)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use blaze_machine::{DriveOpts, Handler, Machine, Perform, Request, Turn, drive};

    use super::{
        AcceptReq, ActorError, ActorId, ActorRef, Actors, ConnHandle, RebindConnReq, SendReq,
        SimActorRuntime, SpawnReq, Tcp, TcpCloseReq, TcpError, TcpListen, TcpRecvReq, TcpSendReq,
    };

    const WORLD_COORDINATOR_PROGRAM: u64 = 1;
    const REGION_SHARD_PROGRAM: u64 = 2;
    const PLAYER_CONN_PROGRAM: u64 = 3;
    const WORLD_PORT: u16 = 25565;
    const SHARD_BORDER_X: i32 = 16;

    /// Non-`Copy` linear player entity: moving across `x = 16` transfers sole ownership to
    /// `RegionShard(1, 0)` so zero duplicates can exist at any point in time.
    #[derive(Debug, PartialEq, Eq)]
    struct PlayerEntity {
        entity_id: u64,
        x: i32,
        y: i32,
        inventory_digest: u64,
        player_actor: ActorRef<PlayerMsg>,
    }

    #[derive(Debug, PartialEq, Eq)]
    enum ShardMsg {
        Enter(PlayerEntity),
        Move { entity_id: u64, dx: i32, dy: i32 },
        Handoff(PlayerEntity),
    }

    #[derive(Debug, PartialEq, Eq)]
    enum PlayerMsg {
        Attach { conn: ConnHandle, shard: ActorRef<ShardMsg> },
        Ack { shard_coords: (i32, i32), x: i32, y: i32 },
        ShardMigrated { new_shard: ActorRef<ShardMsg>, shard_coords: (i32, i32), x: i32, y: i32 },
    }

    /// Typed envelope carrying messages across the 3 simulated actor kinds without heap allocation.
    #[derive(Debug, PartialEq, Eq)]
    enum WorldEnvelope {
        Shard(ShardMsg),
        Player(PlayerMsg),
    }

    impl From<ShardMsg> for WorldEnvelope {
        fn from(msg: ShardMsg) -> Self {
            WorldEnvelope::Shard(msg)
        }
    }

    impl From<PlayerMsg> for WorldEnvelope {
        fn from(msg: PlayerMsg) -> Self {
            WorldEnvelope::Player(msg)
        }
    }

    impl TryFrom<WorldEnvelope> for ShardMsg {
        type Error = WorldEnvelope;

        fn try_from(env: WorldEnvelope) -> Result<Self, Self::Error> {
            match env {
                WorldEnvelope::Shard(m) => Ok(m),
                other => Err(other),
            }
        }
    }

    impl TryFrom<WorldEnvelope> for PlayerMsg {
        type Error = WorldEnvelope;

        fn try_from(env: WorldEnvelope) -> Result<Self, Self::Error> {
            match env {
                WorldEnvelope::Player(m) => Ok(m),
                other => Err(other),
            }
        }
    }

    /// Simulated `RegionShard(rx, ry)` owning a bounded inline table of linear [`PlayerEntity`]s.
    struct RegionShardState {
        coords: (i32, i32),
        east_neighbor: Option<ActorRef<ShardMsg>>,
        entities: [Option<PlayerEntity>; 4],
    }

    impl RegionShardState {
        fn new(coords: (i32, i32), east_neighbor: Option<ActorRef<ShardMsg>>) -> Self {
            Self { coords, east_neighbor, entities: [None, None, None, None] }
        }

        fn insert(&mut self, entity: PlayerEntity) {
            let slot = self
                .entities
                .iter_mut()
                .find(|s| s.is_none())
                .expect("shard inline entity table has room");
            *slot = Some(entity);
        }

        fn take_entity(&mut self, entity_id: u64) -> Option<PlayerEntity> {
            for slot in &mut self.entities {
                if slot.as_ref().is_some_and(|e| e.entity_id == entity_id) {
                    return slot.take();
                }
            }
            None
        }

        fn count_entity(&self, entity_id: u64) -> usize {
            self.entities.iter().flatten().filter(|e| e.entity_id == entity_id).count()
        }

        fn entity_pos(&self, entity_id: u64) -> Option<(i32, i32)> {
            self.entities
                .iter()
                .flatten()
                .find(|e| e.entity_id == entity_id)
                .map(|e| (e.x, e.y))
        }

        fn step_one(
            &mut self,
            self_ref: ActorRef<ShardMsg>,
            actors: Actors,
            rt: &mut SimActorRuntime<WorldEnvelope>,
        ) -> bool {
            let Ok(msg) = rt.exec_recv(self_ref, actors.recv::<ShardMsg>()) else {
                return false;
            };
            match msg {
                ShardMsg::Enter(entity) => {
                    self.insert(entity);
                }
                ShardMsg::Move { entity_id, dx, dy } => {
                    let mut entity = self
                        .take_entity(entity_id)
                        .expect("moving entity must live on target shard");
                    entity.x += dx;
                    entity.y += dy;
                    if self.coords == (0, 0) && entity.x >= SHARD_BORDER_X {
                        // Linear handoff: `entity` is moved out of `(0, 0)` and into `(1, 0)` with
                        // zero clone and zero duplicate existence.
                        let east = self.east_neighbor.expect("east shard configured");
                        rt.exec_send(east.send(ShardMsg::Handoff(entity)))
                            .expect("handoff send ok");
                    } else {
                        let ack = PlayerMsg::Ack {
                            shard_coords: self.coords,
                            x: entity.x,
                            y: entity.y,
                        };
                        let player_actor = entity.player_actor;
                        self.insert(entity);
                        rt.exec_send(player_actor.send(ack)).expect("ack send ok");
                    }
                }
                ShardMsg::Handoff(entity) => {
                    let migrated = PlayerMsg::ShardMigrated {
                        new_shard: self_ref,
                        shard_coords: self.coords,
                        x: entity.x,
                        y: entity.y,
                    };
                    let player_actor = entity.player_actor;
                    self.insert(entity);
                    rt.exec_send(player_actor.send(migrated)).expect("migrated send ok");
                }
            }
            true
        }
    }

    /// Simulated `PlayerConn` actor owning the rebound [`ConnHandle`] and routing client frames to
    /// its active [`RegionShard`].
    struct PlayerConnState {
        entity_id: u64,
        conn: Option<ConnHandle>,
        shard: Option<ActorRef<ShardMsg>>,
    }

    impl PlayerConnState {
        fn new(entity_id: u64) -> Self {
            Self { entity_id, conn: None, shard: None }
        }

        fn process_inbox(
            &mut self,
            self_ref: ActorRef<PlayerMsg>,
            actors: Actors,
            tcp: Tcp,
            rt: &mut SimActorRuntime<WorldEnvelope>,
        ) -> bool {
            let Ok(msg) = rt.exec_recv(self_ref, actors.recv::<PlayerMsg>()) else {
                return false;
            };
            match msg {
                PlayerMsg::Attach { conn, shard } => {
                    self.conn = Some(conn);
                    self.shard = Some(shard);
                }
                PlayerMsg::Ack { shard_coords, x, y } => {
                    let conn = self.conn.expect("attached conn");
                    let frame = [b'A', shard_coords.0 as u8, shard_coords.1 as u8, x as u8, y as u8];
                    rt.exec_tcp_send(self_ref.raw_id(), tcp.send(conn, &frame))
                        .expect("tcp send ack ok");
                }
                PlayerMsg::ShardMigrated { new_shard, shard_coords, x, y } => {
                    self.shard = Some(new_shard);
                    let conn = self.conn.expect("attached conn");
                    let frame = [b'M', shard_coords.0 as u8, shard_coords.1 as u8, x as u8, y as u8];
                    rt.exec_tcp_send(self_ref.raw_id(), tcp.send(conn, &frame))
                        .expect("tcp send migration ack ok");
                }
            }
            true
        }

        fn poll_tcp_move_frame(
            &self,
            self_ref: ActorRef<PlayerMsg>,
            tcp: Tcp,
            rt: &mut SimActorRuntime<WorldEnvelope>,
        ) -> bool {
            let Some(conn) = self.conn else { return false };
            let Some(shard) = self.shard else { return false };
            let mut buf = [0u8; 2];
            let Ok(bytes) = rt.exec_tcp_recv(self_ref.raw_id(), tcp.recv_max(conn, 2), &mut buf)
            else {
                return false;
            };
            assert_eq!(bytes.len(), 2);
            let dx = bytes[0] as i8 as i32;
            let dy = bytes[1] as i8 as i32;
            rt.exec_send(shard.send(ShardMsg::Move { entity_id: self.entity_id, dx, dy }))
                .expect("send move to active shard ok");
            true
        }
    }

    #[test]
    fn layout_and_capability_invariants() {
        assert_eq!(size_of::<Actors>(), 0);
        assert_eq!(size_of::<TcpListen<WORLD_PORT>>(), 0);
        assert_eq!(size_of::<Tcp>(), 0);
        assert_eq!(size_of::<ActorId>(), 16);
        assert_eq!(size_of::<ActorRef<PlayerEntity>>(), 16);
        assert_eq!(size_of::<ActorRef<ShardMsg>>(), 16);

        // `ActorRef<M>` is `Copy` even when `M` is move-only (`PlayerEntity`).
        let r1: ActorRef<PlayerEntity> = ActorRef::new(42, 7);
        let r2 = r1;
        assert_eq!(r1, r2);
        assert_eq!(r1.program_id(), 42);
        assert_eq!(r1.instance_id(), 7);

        let conn = ConnHandle::new(3, 99);
        let conn_copy = conn;
        assert_eq!(conn, conn_copy);
        assert_eq!(conn.node_id, 3);
        assert_eq!(conn.conn_id, 99);
    }

    #[test]
    fn sharded_world_accept_rebind_and_linear_handoff_zero_disconnects() {
        let mut rt: SimActorRuntime<WorldEnvelope> = SimActorRuntime::new(1);
        let actors = rt.actors();
        let tcp_listen = rt.tcp_listen::<WORLD_PORT>();
        let tcp = rt.tcp();

        // 1. Register `WorldCoordinator` and spawn `RegionShard(0,0)` + `RegionShard(1,0)`.
        let coordinator: ActorRef<PlayerMsg> =
            rt.register_actor(WORLD_COORDINATOR_PROGRAM).expect("register coordinator");
        let shard_10 =
            rt.exec_spawn(actors.spawn::<ShardMsg>(REGION_SHARD_PROGRAM)).expect("spawn shard 1,0");
        let shard_00 =
            rt.exec_spawn(actors.spawn::<ShardMsg>(REGION_SHARD_PROGRAM)).expect("spawn shard 0,0");

        let mut state_00 = RegionShardState::new((0, 0), Some(shard_10));
        let mut state_10 = RegionShardState::new((1, 0), None);

        // 2. External client connects to port 25565 and sends 3 move frames:
        //    (dx=+10, dy=0) -> x=10 in (0,0)
        //    (dx=+8,  dy=0) -> x=18 crosses x=16 -> linear handoff to (1,0)
        //    (dx=+3,  dy=1) -> x=21, y=1 directly on (1,0)
        let client_conn = rt.inject_tcp_connect(WORLD_PORT).expect("client connect");
        rt.inject_client_bytes(client_conn, &[10, 0, 8, 0, 3, 1]).expect("client bytes");

        // 3. `WorldCoordinator`: TcpAccept -> actors.spawn -> tcp.rebind -> Enter(entity).
        let accepted = rt
            .exec_accept(coordinator.raw_id(), tcp_listen.accept())
            .expect("coordinator accept");
        assert_eq!(accepted, client_conn);
        assert_eq!(rt.conn_owner(accepted), Some(coordinator.raw_id()));

        let player_ref = rt
            .exec_spawn(actors.spawn_with(
                PLAYER_CONN_PROGRAM,
                PlayerMsg::Attach { conn: accepted, shard: shard_00 },
            ))
            .expect("spawn player actor");

        rt.exec_rebind(coordinator.raw_id(), tcp_listen.rebind(accepted, player_ref))
            .expect("rebind conn to player actor");
        assert_eq!(rt.conn_owner(accepted), Some(player_ref.raw_id()));
        assert_eq!(rt.conn_rebind_count(accepted), 1);
        assert_eq!(rt.conn_disconnect_count(accepted), 0);
        assert!(rt.conn_is_open(accepted));

        // Security invariant: once rebound, `WorldCoordinator` can no longer read/write the socket.
        let mut probe = [0u8; 4];
        assert_eq!(
            rt.exec_tcp_recv(coordinator.raw_id(), tcp.recv(accepted), &mut probe),
            Err(TcpError::NotOwner {
                conn: accepted,
                caller: coordinator.raw_id(),
                owner: player_ref.raw_id(),
            })
        );

        let entity_id = 777;
        rt.exec_send(shard_00.send(ShardMsg::Enter(PlayerEntity {
            entity_id,
            x: 0,
            y: 0,
            inventory_digest: 0xDEAD_BEEF_CAFE_1234,
            player_actor: player_ref,
        })))
        .expect("enter shard 0,0");

        let mut player_state = PlayerConnState::new(entity_id);

        // 4. Drive deterministic event loop to quiescence (bounded step budget, zero OS threads).
        let mut steps = 0usize;
        let max_steps = 64usize;
        while steps < max_steps {
            let mut progressed = false;
            progressed |= state_00.step_one(shard_00, actors, &mut rt);
            progressed |= state_10.step_one(shard_10, actors, &mut rt);
            progressed |= player_state.process_inbox(player_ref, actors, tcp, &mut rt);
            // Once attached and shards drained, pump next client movement frame.
            if !progressed {
                progressed |= player_state.poll_tcp_move_frame(player_ref, tcp, &mut rt);
            }
            if !progressed {
                break;
            }
            // Linear uniqueness invariant after every single actor step: at most 1 copy in flight
            // or resident, never duplicated across shards!
            let resident = state_00.count_entity(entity_id) + state_10.count_entity(entity_id);
            assert!(resident <= 1, "linear entity duplicated across shards: {resident}");
            steps += 1;
        }
        assert!(steps < max_steps, "simulation converged within bounded steps");

        // 5. Verify final state: entity lives solely on `RegionShard(1, 0)` at (21, 1),
        //    zero duplicates, zero TCP disconnects, and all 3 ordered frames arrived seamlessly.
        assert_eq!(state_00.count_entity(entity_id), 0);
        assert_eq!(state_10.count_entity(entity_id), 1);
        assert_eq!(state_10.entity_pos(entity_id), Some((21, 1)));
        assert_eq!(player_state.shard, Some(shard_10));
        assert!(rt.conn_is_open(accepted));
        assert_eq!(rt.conn_disconnect_count(accepted), 0);
        assert_eq!(rt.conn_rebind_count(accepted), 1);

        let wire = rt.sent_to_client(accepted).expect("outbound wire bytes");
        assert_eq!(
            wire,
            &[
                b'A', 0, 0, 10, 0, // Move 1: stayed in RegionShard(0, 0) -> (10, 0)
                b'M', 1, 0, 18, 0, // Move 2: crossed x=16 -> linear handoff to RegionShard(1, 0)
                b'A', 1, 0, 21, 1, // Move 3: routed directly to RegionShard(1, 0) -> (21, 1)
            ]
        );

        // 6. Clean close by owning `PlayerConn`.
        rt.exec_tcp_close(player_ref.raw_id(), tcp.close(accepted)).expect("clean close");
        assert!(!rt.conn_is_open(accepted));
        assert_eq!(rt.conn_disconnect_count(accepted), 1);
    }

    #[test]
    fn handler_drives_actor_requests_via_blaze_machine() {
        // Demonstrates a single-request-union `Machine` driving `AcceptReq`, `SpawnReq`,
        // `RebindConnReq`, `SendReq`, `TcpRecvReq`, `TcpSendReq`, and `TcpCloseReq` through
        // `blaze_machine::drive` over `SimActorContext`.
        enum CoordReq {
            Accept(AcceptReq<WORLD_PORT>),
            Spawn(SpawnReq<PlayerMsg>),
            Rebind(RebindConnReq<PlayerMsg>),
            Send(SendReq<ShardMsg>),
        }

        enum CoordAns {
            Accept(Result<ConnHandle, TcpError>),
            Spawn(Result<ActorRef<PlayerMsg>, ActorError>),
            Rebind(Result<(), TcpError>),
            Send(Result<(), ActorError>),
        }

        impl Request for CoordReq {
            type Answer<'s> = CoordAns;
        }

        struct CoordHandler<'a>(&'a mut super::SimActorContext<'a, WorldEnvelope>);

        impl Handler<CoordReq> for CoordHandler<'_> {
            type Error = core::convert::Infallible;

            fn perform<Out>(
                &mut self,
                request: CoordReq,
                deliver: impl FnOnce(Perform<CoordAns>) -> Out,
            ) -> Result<Out, Self::Error> {
                match request {
                    CoordReq::Accept(r) => self
                        .0
                        .perform(r, |p| match p {
                            Perform::Answered(a) => deliver(Perform::Answered(CoordAns::Accept(a))),
                            Perform::Stopped(s) => deliver(Perform::Stopped(s)),
                        }),
                    CoordReq::Spawn(r) => self
                        .0
                        .perform(r, |p| match p {
                            Perform::Answered(a) => deliver(Perform::Answered(CoordAns::Spawn(a))),
                            Perform::Stopped(s) => deliver(Perform::Stopped(s)),
                        }),
                    CoordReq::Rebind(r) => self
                        .0
                        .perform(r, |p| match p {
                            Perform::Answered(a) => deliver(Perform::Answered(CoordAns::Rebind(a))),
                            Perform::Stopped(s) => deliver(Perform::Stopped(s)),
                        }),
                    CoordReq::Send(r) => self
                        .0
                        .perform(r, |p| match p {
                            Perform::Answered(a) => deliver(Perform::Answered(CoordAns::Send(a))),
                            Perform::Stopped(s) => deliver(Perform::Stopped(s)),
                        }),
                }
            }
        }

        enum CoordMachine {
            Start { shard: ActorRef<ShardMsg> },
            Accepting { shard: ActorRef<ShardMsg> },
            Spawning { shard: ActorRef<ShardMsg>, conn: ConnHandle },
            Rebinding { shard: ActorRef<ShardMsg>, conn: ConnHandle, player: ActorRef<PlayerMsg> },
            Notifying { conn: ConnHandle, player: ActorRef<PlayerMsg> },
        }

        impl Machine<(Actors, TcpListen<WORLD_PORT>)> for CoordMachine {
            type Req = CoordReq;
            type Out = (ConnHandle, ActorRef<PlayerMsg>);
            type Err = &'static str;

            fn start(
                self,
                cx: &mut (Actors, TcpListen<WORLD_PORT>),
            ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
                match self {
                    CoordMachine::Start { shard } => Turn::Ask {
                        request: CoordReq::Accept(cx.1.accept()),
                        next: CoordMachine::Accepting { shard },
                    },
                    _ => Turn::Fail("unexpected start state"),
                }
            }

            fn resume(
                self,
                answer: CoordAns,
                cx: &mut (Actors, TcpListen<WORLD_PORT>),
            ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
                match (self, answer) {
                    (CoordMachine::Accepting { shard }, CoordAns::Accept(Ok(conn))) => Turn::Ask {
                        request: CoordReq::Spawn(cx.0.spawn_with(
                            PLAYER_CONN_PROGRAM,
                            PlayerMsg::Attach { conn, shard },
                        )),
                        next: CoordMachine::Spawning { shard, conn },
                    },
                    (CoordMachine::Spawning { shard, conn }, CoordAns::Spawn(Ok(player))) => {
                        Turn::Ask {
                            request: CoordReq::Rebind(cx.1.rebind(conn, player)),
                            next: CoordMachine::Rebinding { shard, conn, player },
                        }
                    }
                    (
                        CoordMachine::Rebinding { shard, conn, player },
                        CoordAns::Rebind(Ok(())),
                    ) => Turn::Ask {
                        request: CoordReq::Send(shard.send(ShardMsg::Enter(PlayerEntity {
                            entity_id: 42,
                            x: 1,
                            y: 2,
                            inventory_digest: 7,
                            player_actor: player,
                        }))),
                        next: CoordMachine::Notifying { conn, player },
                    },
                    (CoordMachine::Notifying { conn, player }, CoordAns::Send(Ok(()))) => {
                        Turn::Done((conn, player))
                    }
                    _ => Turn::Fail("unexpected transition"),
                }
            }
        }

        let mut rt: SimActorRuntime<WorldEnvelope> = SimActorRuntime::new(2);
        let actors = rt.actors();
        let tcp_listen = rt.tcp_listen::<WORLD_PORT>();
        let tcp = rt.tcp();

        let coord: ActorRef<PlayerMsg> =
            rt.register_actor(WORLD_COORDINATOR_PROGRAM).expect("register coord");
        let shard = rt.register_actor::<ShardMsg>(REGION_SHARD_PROGRAM).expect("register shard");
        let conn = rt.inject_tcp_connect(WORLD_PORT).expect("connect");
        rt.inject_client_bytes(conn, b"ping").expect("queue ping");

        let (accepted_conn, player_ref) = {
            let mut ctx = rt.context_for(coord.raw_id());
            let mut handler = CoordHandler(&mut ctx);
            let mut caps = (actors, tcp_listen);
            drive(
                &mut handler,
                &mut caps,
                CoordMachine::Start { shard },
                DriveOpts { max_steps: 16 },
            )
            .expect("machine completed")
        };

        assert_eq!(accepted_conn, conn);
        assert_eq!(rt.conn_owner(conn), Some(player_ref.raw_id()));
        assert_eq!(rt.mailbox_len(shard.raw_id()), 1);

        // Exercise `Handler<TcpRecvReq>`, `Handler<TcpSendReq>`, and `Handler<TcpCloseReq>` via
        // `SimActorContext` for the newly bound `player_ref`.
        {
            let mut pctx = rt.context_for(player_ref.raw_id());
            let recv_req: TcpRecvReq = tcp.recv(conn);
            let got = pctx
                .perform(recv_req, |p| match p {
                    Perform::Answered(Ok(bytes)) => bytes == b"ping",
                    _ => false,
                })
                .expect("infallible");
            assert!(got);

            let send_req: TcpSendReq<'_> = tcp.send(conn, b"pong");
            let wrote = pctx
                .perform(send_req, |p| match p {
                    Perform::Answered(Ok(n)) => n,
                    _ => 0,
                })
                .expect("infallible");
            assert_eq!(wrote, 4);

            let close_req: TcpCloseReq = tcp.close(conn);
            let closed = pctx
                .perform(close_req, |p| matches!(p, Perform::Answered(Ok(()))))
                .expect("infallible");
            assert!(closed);
        }

        assert_eq!(rt.sent_to_client(conn).expect("sent bytes"), b"pong");
        assert!(!rt.conn_is_open(conn));
    }

    #[test]
    fn bounded_capacity_and_error_paths() {
        // Bounded capacities: max 2 actors, mailbox cap 1, max 1 conn, 4-byte TCP buffer.
        let mut rt: SimActorRuntime<u32, 2, 1, 1, 4> = SimActorRuntime::new(9);
        let actors = rt.actors();
        let listen = rt.tcp_listen::<8080>();
        let tcp = rt.tcp();

        assert_eq!(
            rt.exec_spawn(actors.spawn::<u32>(0)),
            Err(ActorError::UnknownProgram { program_id: 0 })
        );

        let a1 = rt.exec_spawn(actors.spawn::<u32>(1)).expect("a1");
        let a2 = rt.exec_spawn(actors.spawn::<u32>(1)).expect("a2");
        assert_eq!(rt.actor_count(), 2);
        assert_eq!(
            rt.exec_spawn(actors.spawn::<u32>(1)),
            Err(ActorError::ActorTableFull { max_actors: 2 })
        );

        // Mailbox bounded to 1 message.
        rt.exec_send(a1.send(10)).expect("first msg ok");
        assert_eq!(
            rt.exec_send(a1.send(20)),
            Err(ActorError::MailboxFull { actor: a1.raw_id(), capacity: 1 })
        );
        assert_eq!(rt.exec_recv(a1, actors.recv::<u32>()), Ok(10));
        assert_eq!(
            rt.exec_recv(a1, actors.recv::<u32>()),
            Err(ActorError::MailboxEmpty { actor: a1.raw_id() })
        );

        // Unknown actor target fails loudly.
        let ghost = ActorRef::<u32>::new(1, 999);
        assert_eq!(
            rt.exec_send(ghost.send(1)),
            Err(ActorError::UnknownActor { actor: ghost.raw_id() })
        );

        // Empty accept queue fails loudly.
        assert_eq!(
            rt.exec_accept(a1.raw_id(), listen.accept()),
            Err(TcpError::NoPendingConnection { port: 8080 })
        );

        // Bounded connection table & buffer cap.
        let c1 = rt.inject_tcp_connect(8080).expect("c1");
        assert_eq!(rt.inject_tcp_connect(8080), Err(TcpError::ConnTableFull { max_conns: 1 }));
        assert_eq!(
            rt.inject_client_bytes(c1, b"12345"),
            Err(TcpError::BufferFull { conn: c1, capacity: 4 })
        );
        assert_eq!(rt.exec_accept(a1.raw_id(), listen.accept()), Ok(c1));
        assert_eq!(
            rt.exec_rebind(a1.raw_id(), listen.rebind(c1, ghost)),
            Err(TcpError::TargetActorUnknown { target: ghost.raw_id() })
        );
        assert_eq!(rt.exec_rebind(a1.raw_id(), listen.rebind(c1, a2)), Ok(()));
        assert_eq!(
            rt.exec_tcp_send(a1.raw_id(), tcp.send(c1, b"hi")),
            Err(TcpError::NotOwner { conn: c1, caller: a1.raw_id(), owner: a2.raw_id() })
        );
        assert_eq!(rt.exec_tcp_close(a2.raw_id(), tcp.close(c1)), Ok(()));
        assert_eq!(
            rt.exec_tcp_close(a2.raw_id(), tcp.close(c1)),
            Err(TcpError::ConnectionClosed { conn: c1 })
        );
    }
}
