//! Direct-style `.do` Actor & TCP-Capability API (`bstd::actors`).
//!
//! Blaze's concurrency model rests on **three minimal, orthogonal PL primitives** — explicitly
//! forbidding destructive future-cancelling `select!`:
//!
//! 1. **Straight-line `.do` for linear phases (free typestate):** parameterless
//!    `fn main() using ...` hoists normal locals into `main`'s `.do` coroutine frame and packs
//!    them into a contiguous relocatable `TenantMemorySlice` (zero `Pin`, zero `state: &mut S`,
//!    zero TOML actor wiring, zero callback-trait boilerplate).
//! 2. **`actors.spawn` for independent concurrent lifecycles (share-nothing ownership):** each
//!    actor owns its exclusive `TenantMemorySlice` & `BlockVolume` (zero raw OS threads, zero
//!    `Arc<Mutex<T>>`, zero shared global `BTreeMap` hot caches), communicating solely via typed
//!    [`ActorRef<M>`] messages or lock-free rings and transferring live TCP sockets via
//!    [`TcpListen::rebind`].
//! 3. **[`Inbox<M>`] + passive non-cancelling [`wait_any2`]/[`wait_any3`] + loop-top
//!    [`hot_safepoint`] (`#[blaze::hot_loop]`):** non-linear multi-input actors match exhaustively
//!    on `inbox.recv().do` or passively wait for readiness across [`Waitable`] handles
//!    ([`TcpListen<PORT>`], [`ConnHandle`], [`Inbox<M>`], [`Timer`]) without ever cancelling an
//!    in-flight computation or dropping a linear `io_uring` buffer, and swap live machine code
//!    cleanly at loop-top safepoints with zero TCP disconnects.
//!
//! ```ignore
//! fn main() using tcp: TcpListen<25565>, actors: Actors, inbox: Inbox<ControlMsg> {
//!     // Normal locals hoist automatically into `main`'s `.do` coroutine frame and pack into a
//!     // contiguous relocatable `TenantMemorySlice` (no `state: &mut S` entry parameter).
//!     let mut world = World::new();
//!     let shard_00 = actors.spawn::<ShardMsg>(REGION_SHARD_PROGRAM).do?;
//!     #[blaze::hot_loop]
//!     loop {
//!         let _swapped = hot_safepoint(&mut world);
//!         match wait_any2(&tcp, &inbox).do {
//!             Ready2::First => {
//!                 let conn = tcp.accept().do?;
//!                 let player = actors
//!                     .spawn_with(PLAYER_PROGRAM, PlayerMsg::Attach { conn, shard: shard_00 })
//!                     .do?;
//!                 tcp.rebind(conn, player).do?;
//!             }
//!             Ready2::Second => match inbox.recv().do {
//!                 ControlMsg::Shutdown => break,
//!             },
//!         }
//!     }
//! }
//! ```
//!
//! # Why Passive Readiness Instead of Future-Cancelling `select!`
//! Destructive future-cancelling `select!` polls multiple stateful sub-computations concurrently
//! and drops the losing branches mid-flight. That causes:
//! - **Cancellation-safety bugs:** partially framed bytes or half-applied mutations are silently
//!   discarded when another branch wins.
//! - **Linear `io_uring` buffer unsoundness:** dropping an in-flight kernel DMA buffer while the
//!   kernel still holds its address violates linear ownership.
//! - **Hot-reload and DST hazards:** arbitrary mid-future drop states break clean loop-top
//!   quiescence and complicate deterministic `blaze-sim` replay.
//!
//! By contrast, [`wait_any2`] / [`wait_any3`] accept **only** passive [`Waitable`] event sources
//! and return a plain readiness token ([`Ready2`] / [`Ready3`]). Nothing is started until a source
//! is ready, nothing is ever cancelled mid-flight, linear `io_uring` buffers stay 100% sound,
//! `blaze-sim` DST stays completely deterministic, and live code swaps occur cleanly at
//! [`hot_safepoint`] / `#[blaze::hot_loop]`.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::{hash, marker::PhantomData, mem::size_of};

use blaze_int::Int as _;
use blaze_machine::{Handler, Perform, Request};
use blaze_own::FixedVec;
use blaze_text::{Put, Show, Writes as _};

/// Default maximum byte slice length requested by [`Tcp::recv`].
pub const DEFAULT_TCP_RECV_MAX: usize = 4096;

/// Default bounded actor-table capacity in [`SimActorRuntime`] (rule 18 `bounded-progress`).
pub const SIM_DEFAULT_MAX_ACTORS: usize = 16;

/// Default bounded per-actor mailbox capacity in [`SimActorRuntime`] (rule 18 `bounded-progress`).
pub const SIM_DEFAULT_MAILBOX_CAP: usize = 64;

/// Default bounded TCP connection-table capacity in [`SimActorRuntime`] (rule 18).
pub const SIM_DEFAULT_MAX_CONNS: usize = 16;

/// Default bounded per-direction TCP stream buffer size in [`SimActorRuntime`] (rule 18).
pub const SIM_DEFAULT_TCP_BUF_CAP: usize = 256;

/// Default bounded timer-table capacity in [`SimActorRuntime`] (rule 18 `bounded-progress`).
pub const SIM_DEFAULT_MAX_TIMERS: usize = 16;

// ---------------------------------------------------------------------------
// 1. Typed location-transparent handles (`#[blaze::handle]`)
// ---------------------------------------------------------------------------

/// Type-erased 16-byte actor identity `(program_id, instance_id)` used by drivers, error
/// diagnostics, and [`SimActorRuntime`] routing tables.
#[blaze::handle]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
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

impl Show for ActorId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("actor#").int(self.program_id).byte(b':').int(self.instance_id);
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

impl<M> Show for ActorRef<M> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("actor#").int(self.program_id).byte(b':').int(self.instance_id);
    }
}

/// Transferable host-owned TCP connection handle `(node_id, conn_id)`.
///
/// The underlying socket remains owned by the host runtime across [`TcpListen::rebind`] and
/// [`Tcp::rebind`], allowing zero-disconnect connection handoff from an accept coordinator to a
/// dedicated per-player actor or shard without tearing down the peer TCP stream.
#[blaze::handle]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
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

impl Show for ConnHandle {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("conn#").int(self.node_id).byte(b':').int(self.conn_id);
    }
}

// ---------------------------------------------------------------------------
// 2. Typed errors (rule 19 `errors-name-the-thing`, rule 3 `no-fallback`)
// ---------------------------------------------------------------------------

/// Typed failure returned by actor spawn, send, and receive requests.
#[derive(Clone, Copy, PartialEq, Eq)]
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

impl Show for ActorError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ActorError::UnknownProgram { program_id } => {
                out.str("actor spawn failed: unknown program id ").int(program_id);
            }
            ActorError::UnknownActor { actor } => {
                out.str("unknown actor ").show(&actor);
            }
            ActorError::ActorTableFull { max_actors } => {
                out.str("actor table full (bounded capacity ").int(max_actors).byte(b')');
            }
            ActorError::MailboxFull { actor, capacity } => {
                out.str("mailbox full for ").show(&actor).str(" (capacity ").int(capacity).byte(b')');
            }
            ActorError::MailboxEmpty { actor } => {
                out.str("mailbox empty for ").show(&actor);
            }
            ActorError::ActorStopped { actor } => {
                out.str("actor ").show(&actor).str(" has stopped");
            }
            ActorError::MessageTypeMismatch { actor } => {
                out.str("message type mismatch delivered to ").show(&actor);
            }
        }
    }
}

/// Typed failure returned by TCP listen, accept, rebind, and socket I/O requests.
#[derive(Clone, Copy, PartialEq, Eq)]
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

impl Show for TcpError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            TcpError::NoPendingConnection { port } => {
                out.str("no pending TCP connection on port ").int(port);
            }
            TcpError::UnknownConnection { conn } => {
                out.str("unknown TCP connection ").show(&conn);
            }
            TcpError::ConnectionClosed { conn } => {
                out.str("TCP connection ").show(&conn).str(" is closed");
            }
            TcpError::NotOwner { conn, caller, owner } => {
                out.str("actor ").show(&caller).str(" does not own ").show(&conn).str(" (owned by ").show(&owner).byte(b')');
            }
            TcpError::TargetActorUnknown { target } => {
                out.str("cannot rebind TCP connection to unknown actor ").show(&target);
            }
            TcpError::ConnTableFull { max_conns } => {
                out.str("TCP connection table full (bounded capacity ").int(max_conns).byte(b')');
            }
            TcpError::BufferFull { conn, capacity } => {
                out.str("TCP buffer full for ").show(&conn).str(" (capacity ").int(capacity).str(" bytes)");
            }
            TcpError::WouldBlock { conn } => {
                out.str("TCP recv would block on ").show(&conn);
            }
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
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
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

    /// Builds an [`OutboxBatchReq`] flushing all queued outbound messages in `outbox` in a single
    /// sans-IO batch (`actors.send_batch(&mut outbox).do`).
    #[inline]
    pub fn send_batch<'a, M, const CAP: usize>(
        self,
        outbox: &'a mut Outbox<M, CAP>,
    ) -> OutboxBatchReq<'a, M, CAP> {
        outbox.flush_batch()
    }
}

/// 0-byte `Copy` capability representing a compile-time port-bound TCP listen grant.
///
/// Declared directly in `fn main() using tcp: TcpListen<25565>` so the host runtime binds port
/// `PORT` from the signature itself without external TOML service manifests.
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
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
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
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

/// 0-byte `Copy` typed mailbox capability for non-linear multi-input actor loops.
///
/// Declared directly in `fn main() using inbox: Inbox<ShardMsg>` (zero TOML wiring). Calling
/// `inbox.recv().do` suspends on the actor's single typed mailbox and yields `M` directly for
/// exhaustive `match inbox.recv().do { ... }` dispatch; [`Inbox::try_recv`] provides non-blocking
/// draining. Also implements [`Waitable`] so an actor can passively multiplex its mailbox with
/// [`TcpListen<PORT>`], [`ConnHandle`], and [`Timer`] via [`wait_any2`] / [`wait_any3`] without
/// destructive future cancellation.
#[blaze::capability]
pub struct Inbox<M> {
    _priv: (),
    _msg: PhantomData<fn() -> M>,
}

const _: () = assert!(size_of::<Inbox<()>>() == 0);
const _: () = assert!(size_of::<Inbox<[u8; 64]>>() == 0);

impl<M> Inbox<M> {
    /// Mints an [`Inbox<M>`] capability grant for a host runtime driver or simulation harness.
    #[inline(always)]
    pub const fn grant_for_driver() -> Self {
        Self { _priv: (), _msg: PhantomData }
    }

    /// Builds a [`RecvNeed<M>`] suspending on the actor's mailbox and yielding `M` directly
    /// (`match inbox.recv().do { ... }`).
    #[inline]
    pub const fn recv(&self) -> RecvNeed<M> {
        RecvNeed { _msg: PhantomData }
    }

    /// Non-blocking drain helper: returns `Some(msg)` if a typed message is immediately queued in
    /// the actor's mailbox, or `None` if empty.
    ///
    /// Lowered by Blaze's actor runtime to a non-suspending mailbox pop; in pure standalone
    /// sans-IO code (with no ambient host runtime), prefer [`Inbox::try_recv_req`] driven through
    /// [`SimActorRuntime`] or [`blaze_machine::Handler`].
    #[inline]
    pub fn try_recv(&self) -> Option<M> {
        None
    }

    /// Builds a non-blocking [`TryRecvReq<M>`] (`Request<Answer = Option<M>>`) for explicit
    /// sans-IO driving over [`SimActorRuntime`] and [`blaze_machine::Handler`].
    #[inline]
    pub const fn try_recv_req(&self) -> TryRecvReq<M> {
        TryRecvReq { _msg: PhantomData }
    }

    /// Builds a [`DrainBatchReq`] draining all currently queued mailbox messages into the
    /// contiguous [`EventBatch`] `out` in one bulk step (`inbox.drain_into(&mut batch).do`).
    #[inline]
    pub fn drain_into<'a, const CAP: usize>(
        &self,
        out: &'a mut EventBatch<M, CAP>,
    ) -> DrainBatchReq<'a, M, CAP> {
        DrainBatchReq { out }
    }
}

impl<M> Clone for Inbox<M> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<M> Copy for Inbox<M> {}

impl<M> PartialEq for Inbox<M> {
    #[inline]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<M> Eq for Inbox<M> {}

impl<M> hash::Hash for Inbox<M> {
    #[inline]
    fn hash<H: hash::Hasher>(&self, _state: &mut H) {}
}

/// Lightweight monotonic timer capability (`after_ms`, `interval_ms`, `tick_wait().do`).
///
/// Implements [`Waitable`] for passive non-cancelling readiness waits ([`wait_any2`] /
/// [`wait_any3`]) and is driven strictly by the runtime's injected/virtual monotonic clock (zero
/// ambient wall clock, Rule 75 `nothing-ambient`).
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Timer {
    timer_id: u64,
    period_ms: u64,
    repeating: bool,
}

impl Timer {
    /// Creates a one-shot timer firing after `delay_ms` milliseconds on the runtime's monotonic
    /// clock.
    #[inline]
    pub const fn after_ms(delay_ms: u64) -> Self {
        Self { timer_id: 0, period_ms: delay_ms, repeating: false }
    }

    /// Creates a repeating interval timer firing every `period_ms` milliseconds on the runtime's
    /// monotonic clock.
    #[inline]
    pub const fn interval_ms(period_ms: u64) -> Self {
        Self { timer_id: 0, period_ms, repeating: true }
    }

    /// Assigns an explicit `timer_id` to distinguish multiple timers owned by the same actor.
    #[inline]
    pub const fn with_id(mut self, timer_id: u64) -> Self {
        self.timer_id = timer_id;
        self
    }

    /// Returns this timer's identifier.
    #[inline]
    pub const fn timer_id(self) -> u64 {
        self.timer_id
    }

    /// Returns this timer's delay/period in milliseconds.
    #[inline]
    pub const fn period_ms(self) -> u64 {
        self.period_ms
    }

    /// Returns `true` for repeating [`Timer::interval_ms`] timers and `false` for one-shot
    /// [`Timer::after_ms`] timers.
    #[inline]
    pub const fn is_repeating(self) -> bool {
        self.repeating
    }

    /// Builds a [`TimerTickReq`] suspending until this timer fires (`timer.tick_wait().do`),
    /// returning the monotonic timestamp in milliseconds at which the tick fired.
    #[inline]
    pub const fn tick_wait(self) -> TimerTickReq {
        TimerTickReq {
            timer_id: self.timer_id,
            period_ms: self.period_ms,
            repeating: self.repeating,
        }
    }

    /// Builds a [`DrainTimersReq`] draining all currently due timers into the contiguous
    /// [`DueBatch`] `out` in one bulk step (`timer.drain_due(&mut tm_buf).do`).
    #[inline]
    pub fn drain_due<'a, const CAP: usize>(
        &self,
        out: &'a mut DueBatch<CAP>,
    ) -> DrainTimersReq<'a, CAP> {
        DrainTimersReq { out }
    }
}

// ---------------------------------------------------------------------------
// 3b. Passive Non-Cancelling Readiness Wait (`Waitable`, `Ready2`/`Ready3`, `wait_any2`/`wait_any3`)
// ---------------------------------------------------------------------------

/// Pure sans-IO descriptor of a passive, non-cancelling readiness event source.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum WaitSource {
    /// Inbound TCP connection queued on compile-time port `port`.
    TcpAccept { port: u16 },
    /// Unread bytes (or peer EOF) ready on host-owned connection `conn`.
    TcpReadable { conn: ConnHandle },
    /// At least one typed message queued in the calling actor's [`Inbox<M>`].
    Inbox,
    /// Scheduled monotonic [`Timer`] deadline/interval tick elapsed.
    Timer { timer_id: u64, period_ms: u64, repeating: bool },
}

/// Passive, non-cancelling readiness source accepted by [`wait_any2`] and [`wait_any3`].
///
/// Implemented **exclusively** for passive event sources ([`TcpListen<PORT>`], [`ConnHandle`],
/// [`Inbox<M>`], [`Timer`]) — **never** for arbitrary stateful computations or futures.
///
/// Waiting on a `Waitable` never starts stateful I/O, never mutates actor state, and never drops
/// an in-flight linear `io_uring` buffer. This eliminates Tokio's future-cancellation safety bug
/// class by construction while keeping deterministic `blaze-sim` DST replay and loop-top
/// hot-reload 100% sound.
pub trait Waitable {
    /// Returns the pure sans-IO [`WaitSource`] descriptor for this passive source.
    fn wait_source(&self) -> WaitSource;
}

impl<const PORT: u16> Waitable for TcpListen<PORT> {
    #[inline]
    fn wait_source(&self) -> WaitSource {
        WaitSource::TcpAccept { port: PORT }
    }
}

impl Waitable for ConnHandle {
    #[inline]
    fn wait_source(&self) -> WaitSource {
        WaitSource::TcpReadable { conn: *self }
    }
}

impl<M> Waitable for Inbox<M> {
    #[inline]
    fn wait_source(&self) -> WaitSource {
        WaitSource::Inbox
    }
}

impl Waitable for Timer {
    #[inline]
    fn wait_source(&self) -> WaitSource {
        WaitSource::Timer {
            timer_id: self.timer_id,
            period_ms: self.period_ms,
            repeating: self.repeating,
        }
    }
}

/// Readiness token yielded by [`wait_any2`] indicating which passive [`Waitable`] source is ready.
///
/// Neither source has been consumed or cancelled; the caller then performs the matching `.do`
/// operation (e.g. `tcp.accept().do?` or `inbox.recv().do`) cleanly.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ready2 {
    /// The first [`Waitable`] source is ready.
    First,
    /// The second [`Waitable`] source is ready.
    Second,
}

/// Readiness token yielded by [`wait_any3`] indicating which passive [`Waitable`] source is ready.
///
/// None of the three sources has been consumed or cancelled; linear `io_uring` buffers and
/// in-flight state remain untouched.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ready3 {
    /// The first [`Waitable`] source is ready.
    First,
    /// The second [`Waitable`] source is ready.
    Second,
    /// The third [`Waitable`] source is ready.
    Third,
}

/// Linear request passively waiting until either `first` or `second` becomes ready (zero
/// cancellation).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct WaitAny2Req {
    /// First passive readiness source.
    pub first: WaitSource,
    /// Second passive readiness source.
    pub second: WaitSource,
}

impl WaitAny2Req {
    /// Consumes this request into `(first, second)`.
    #[blaze::consumes]
    #[inline]
    pub const fn into_parts(self) -> (WaitSource, WaitSource) {
        (self.first, self.second)
    }
}

impl Request for WaitAny2Req {
    type Answer<'s> = Ready2;
}

/// Linear request passively waiting until any of `first`, `second`, or `third` becomes ready
/// (zero cancellation).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct WaitAny3Req {
    /// First passive readiness source.
    pub first: WaitSource,
    /// Second passive readiness source.
    pub second: WaitSource,
    /// Third passive readiness source.
    pub third: WaitSource,
}

impl WaitAny3Req {
    /// Consumes this request into `(first, second, third)`.
    #[blaze::consumes]
    #[inline]
    pub const fn into_parts(self) -> (WaitSource, WaitSource, WaitSource) {
        (self.first, self.second, self.third)
    }
}

impl Request for WaitAny3Req {
    type Answer<'s> = Ready3;
}

/// Passively waits for either `first` or `second` to become ready without starting or cancelling
/// any stateful computation (`match wait_any2(&tcp, &inbox).do { Ready2::First => ..., ... }`).
///
/// Explicitly **not** future-cancelling `select!`: only passive [`Waitable`] sources are accepted,
/// preserving cancellation safety, linear `io_uring` buffer soundness, `blaze-sim` determinism,
/// and clean loop-top hot-reload.
#[inline]
pub fn wait_any2<A: Waitable, B: Waitable>(first: &A, second: &B) -> WaitAny2Req {
    WaitAny2Req { first: first.wait_source(), second: second.wait_source() }
}

/// Passively waits for any of `first`, `second`, or `third` to become ready without starting or
/// cancelling any stateful computation (`match wait_any3(&inbox, &conn, &timer).do { ... }`).
///
/// Explicitly **not** future-cancelling `select!`: only passive [`Waitable`] sources are accepted,
/// preserving cancellation safety, linear `io_uring` buffer soundness, `blaze-sim` determinism,
/// and clean loop-top hot-reload.
#[inline]
pub fn wait_any3<A: Waitable, B: Waitable, C: Waitable>(
    first: &A,
    second: &B,
    third: &C,
) -> WaitAny3Req {
    WaitAny3Req {
        first: first.wait_source(),
        second: second.wait_source(),
        third: third.wait_source(),
    }
}

/// Typed failure returned by [`SimActorContext`] when a passive wait or timer tick has no ready
/// event yet on the virtual clock.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WaitError {
    /// None of the waited passive sources is currently ready.
    NoneReady,
    /// Timer `timer_id` has not yet reached its scheduled deadline on the virtual clock.
    TimerNotElapsed { timer_id: u64, now_ms: u64, due_ms: u64 },
    /// Bounded simulation timer table is full (rule 18 `bounded-progress`).
    TimerTableFull { max_timers: usize },
    /// Repeating timer was armed with a zero millisecond period (rule 18 `bounded-progress`).
    ZeroPeriod,
    /// Target actor does not exist in the runtime table.
    UnknownActor { actor: ActorId },
}

impl Show for WaitError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            WaitError::NoneReady => {
                out.str("no passive Waitable source is currently ready");
            }
            WaitError::TimerNotElapsed { timer_id, now_ms, due_ms } => {
                out.str("timer #").int(timer_id).str(" has not elapsed yet (now=").int(now_ms).str("ms, due=").int(due_ms).str("ms)");
            }
            WaitError::TimerTableFull { max_timers } => {
                out.str("timer table full (bounded capacity ").int(max_timers).byte(b')');
            }
            WaitError::ZeroPeriod => {
                out.str("repeating timer period_ms must be non-zero");
            }
            WaitError::UnknownActor { actor } => {
                out.str("unknown actor ").show(&actor);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 3c. First-Class Hot-Reload Loop-Top Safepoint (`HotSafepoint`, `HotSwapInfo`, `hot_safepoint`)
// ---------------------------------------------------------------------------

/// Metadata returned when a live machine-code hot swap completes at a loop-top safepoint.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct HotSwapInfo {
    /// Previous code generation executing before the swap.
    pub from_gen: u64,
    /// New code generation executing after the swap.
    pub to_gen: u64,
    /// Elapsed nanoseconds spent swapping the actor's code slot at the quiescent safepoint.
    pub swap_ns: u64,
    /// Bytes migrated in `TenantMemorySlice` (`0` for an instant zero-copy code-only pointer flip
    /// when `state_schema_hash` is unchanged; `> 0` for a V1 -> V2 schema migration).
    pub migrated_bytes: u64,
}

impl HotSwapInfo {
    /// Returns `true` when this hot swap flipped code pointers in place with zero state copy.
    #[inline]
    pub const fn is_zero_copy(self) -> bool {
        self.migrated_bytes == 0
    }
}

impl Show for HotSwapInfo {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("hot-swap gen ")
            .int(self.from_gen)
            .str(" -> ")
            .int(self.to_gen)
            .str(" (")
            .int(self.swap_ns)
            .str(" ns, migrated ")
            .int(self.migrated_bytes)
            .str(" B)");
    }
}

/// Linear request representing an explicit loop-top hot-reload safepoint (`#[blaze::hot_loop]`).
///
/// At a loop-top safepoint, the actor's `TenantMemorySlice` state is quiescent and no linear
/// `io_uring` buffer is in flight, allowing the runtime to swap machine code between iterations
/// without disconnecting any [`ConnHandle`].
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct HotSafepoint {
    _priv: (),
}

impl HotSafepoint {
    /// Creates a loop-top [`HotSafepoint`] request token.
    #[inline(always)]
    pub const fn new() -> Self {
        Self { _priv: () }
    }

    /// Consumes this safepoint request token when serviced by a handler.
    #[blaze::consumes]
    #[inline(always)]
    pub const fn consume(self) {}
}

impl Default for HotSafepoint {
    #[inline(always)]
    fn default() -> Self {
        Self::new()
    }
}

impl Request for HotSafepoint {
    type Answer<'s> = Option<HotSwapInfo>;
}

/// Explicit zero-overhead loop-top safepoint for live machine-code hot-reload.
///
/// Place at the top of an actor's event loop (typically paired with `#[blaze::hot_loop]`):
/// - When no new generation is staged, this compiles to a single predicted-not-taken generation
///   check with zero heap allocation and zero socket disruption.
/// - When a new generation is staged, the runtime swaps the actor's code pointer while preserving
///   its contiguous relocatable `TenantMemorySlice` state (`_state`) and all active
///   [`ConnHandle`]s, returning `Some(HotSwapInfo)`.
#[inline]
pub fn hot_safepoint<S: ?Sized>(_state: &mut S) -> Option<HotSwapInfo> {
    None
}

// ---------------------------------------------------------------------------
// 3d. Bulk ECS Event-Batch, TimerQueue, Single-Wake `wait_batch`, and `Outbox`
// ---------------------------------------------------------------------------

/// Linear-safe backpressure error returned when a bounded queue/batch/outbox is full (Rules 18,
/// 73). Returns ownership of `value` to the caller so linear messages are never silently dropped.
#[derive(PartialEq, Eq)]
pub struct QueueFull<M> {
    /// Ownership of the rejected message returned to the caller.
    pub value: M,
    /// Fixed capacity of the bounded queue or batch that refused the push.
    pub capacity: usize,
}

impl<M> QueueFull<M> {
    /// Consumes this backpressure error and recovers the unqueued value `M`.
    #[blaze::consumes]
    #[inline]
    pub fn into_inner(self) -> M {
        self.value
    }
}

/// Typed failure returned by [`TimerQueue`] operations (Rules 3, 18, 73).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum TimerError {
    /// Bounded timer queue reached its compile-time slot capacity `max_timers`.
    TableFull { max_timers: usize },
    /// Repeating timer was armed with `period_ms == 0`.
    ZeroPeriod,
    /// Attempted to cancel or inspect a [`TimerId`] that is not currently armed.
    UnknownTimer(TimerId),
    /// Target actor does not exist in the runtime table.
    UnknownActor(ActorId),
}

/// Contiguous, zero-heap, fixed-capacity inline batch buffer for bulk SoA/SIMD ECS processing
/// (`#![no_std]`, `#![forbid(unsafe_code)]`, 0 stored allocators).
///
/// Reused across loop iterations by [`wait_batch`], [`Inbox::drain_into`], and
/// [`Timer::drain_due`] without allocating or freeing per event.
pub struct EventBatch<M, const CAP: usize> {
    items: FixedVec<M, CAP>,
}

impl<M, const CAP: usize> EventBatch<M, CAP> {
    /// Creates an empty contiguous batch buffer with compile-time capacity `CAP`.
    #[inline]
    pub const fn new() -> Self {
        Self { items: FixedVec::new() }
    }

    /// Number of events currently held in this batch.
    #[inline]
    pub const fn len(&self) -> usize {
        self.items.len()
    }

    /// Returns `true` when this batch holds zero events.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Compile-time capacity `CAP` of this batch.
    #[inline]
    pub const fn cap(&self) -> usize {
        CAP
    }

    /// Number of additional events that can be pushed before reaching `CAP`.
    #[inline]
    pub const fn remaining(&self) -> usize {
        CAP.saturating_sub(self.items.len())
    }

    /// Borrows all queued events as one contiguous slice for SoA/SIMD ECS loops.
    #[inline]
    pub fn as_slice(&self) -> &[M] {
        self.items.as_slice()
    }

    /// Mutably borrows all queued events as one contiguous slice.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [M] {
        self.items.as_mut_slice()
    }

    /// Appends one event; returns `Err(QueueFull { value: msg, capacity: CAP })` if full without
    /// dropping `msg`.
    #[inline]
    pub fn push(&mut self, msg: M) -> Result<(), QueueFull<M>> {
        self.items.try_push(msg).map_err(|value| QueueFull { value, capacity: CAP })
    }

    /// Clears all buffered events without freeing inline capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.items.clear();
    }

    /// Returns a narrow push-only [`BatchSink`] view (Rule 91 `narrow-collection-views`).
    #[inline]
    pub fn sink(&mut self) -> BatchSink<'_, M, CAP> {
        BatchSink { items: &mut self.items, pushed: 0 }
    }

    /// Returns a narrow drain-only [`BatchDrain`] view yielding owned events in FIFO order and
    /// clearing any unconsumed tail on drop (Rule 91 `narrow-collection-views`).
    #[inline]
    pub fn drain(&mut self) -> BatchDrain<'_, M, CAP> {
        BatchDrain { items: &mut self.items }
    }
}

impl<M, const CAP: usize> Default for EventBatch<M, CAP> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Narrow push-only view over an [`EventBatch`] (Rule 91 `narrow-collection-views`): producers may
/// append events and query remaining capacity, never read, clear, or mutate prior entries.
pub struct BatchSink<'a, M, const CAP: usize> {
    items: &'a mut FixedVec<M, CAP>,
    pushed: usize,
}

impl<M, const CAP: usize> BatchSink<'_, M, CAP> {
    /// Appends `msg` into the backing batch; returns `Err(QueueFull)` with `msg` owned back when
    /// full.
    #[inline]
    pub fn try_push(&mut self, msg: M) -> Result<(), QueueFull<M>> {
        self.items.try_push(msg).map_err(|value| QueueFull { value, capacity: CAP })?;
        self.pushed += 1;
        Ok(())
    }

    /// Number of events appended through this sink view.
    #[inline]
    pub const fn pushed(&self) -> usize {
        self.pushed
    }

    /// Remaining inline slots available before hitting `CAP`.
    #[inline]
    pub const fn remaining(&self) -> usize {
        CAP.saturating_sub(self.items.len())
    }

    /// Returns `true` when no additional events can be appended.
    #[inline]
    pub const fn is_full(&self) -> bool {
        self.items.len() >= CAP
    }
}

/// Narrow drain-only FIFO iterator over an [`EventBatch`] (Rule 91 `narrow-collection-views`):
/// consumers drain owned events without authority to push into the backing batch, and any
/// unconsumed tail is cleared when the view drops.
pub struct BatchDrain<'a, M, const CAP: usize> {
    items: &'a mut FixedVec<M, CAP>,
}

impl<M, const CAP: usize> BatchDrain<'_, M, CAP> {
    /// Number of unconsumed events remaining in this drain view.
    #[inline]
    pub const fn remaining(&self) -> usize {
        self.items.len()
    }
}

impl<M, const CAP: usize> Iterator for BatchDrain<'_, M, CAP> {
    type Item = M;

    #[inline]
    fn next(&mut self) -> Option<M> {
        if self.items.is_empty() {
            None
        } else {
            Some(self.items.remove_shift(0))
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.items.len();
        (len, Some(len))
    }
}

impl<M, const CAP: usize> ExactSizeIterator for BatchDrain<'_, M, CAP> {}

impl<M, const CAP: usize> Drop for BatchDrain<'_, M, CAP> {
    #[inline]
    fn drop(&mut self) {
        self.items.clear();
    }
}

/// Bounded, zero-heap, O(1) inline sans-IO event ring buffer (`#![no_std]`,
/// `#![forbid(unsafe_code)]`, Rule 18 `bounded-progress`).
///
/// Accumulates inbound events without per-message wakeups and drains them in bulk into a
/// contiguous [`EventBatch`] / [`BatchSink`] for SoA/SIMD ECS loops.
pub struct EventQueue<M, const CAP: usize> {
    inner: InlineQueue<M, CAP>,
}

impl<M, const CAP: usize> EventQueue<M, CAP> {
    /// Creates an empty bounded event ring buffer.
    pub fn new() -> Self {
        Self { inner: InlineQueue::new() }
    }

    /// Number of events currently buffered.
    #[inline]
    pub const fn len(&self) -> usize {
        self.inner.len()
    }

    /// Returns `true` when zero events are buffered.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.inner.len() == 0
    }

    /// Compile-time capacity `CAP`.
    #[inline]
    pub const fn cap(&self) -> usize {
        CAP
    }

    /// Enqueues `msg` in O(1); returns `Err(QueueFull { value: msg, capacity: CAP })` if full
    /// without dropping `msg`.
    #[inline]
    pub fn push(&mut self, msg: M) -> Result<(), QueueFull<M>> {
        self.inner.push(msg).map_err(|value| QueueFull { value, capacity: CAP })
    }

    /// Pops the oldest event in O(1).
    #[inline]
    pub fn pop(&mut self) -> Option<M> {
        self.inner.pop_front()
    }

    /// Drains all queued events (up to `sink.remaining()`) into `sink`, returning how many events
    /// were transferred.
    pub fn drain_into<const OUT_CAP: usize>(&mut self, sink: &mut BatchSink<'_, M, OUT_CAP>) -> usize {
        let mut drained = 0usize;
        while !sink.is_full() {
            let Some(msg) = self.inner.pop_front() else { break };
            if sink.try_push(msg).is_err() {
                break;
            }
            drained += 1;
        }
        drained
    }

    /// Clears `out` and drains all queued events (up to `OUT_CAP`) into `out`, returning how many
    /// events were transferred.
    pub fn drain_all<const OUT_CAP: usize>(&mut self, out: &mut EventBatch<M, OUT_CAP>) -> usize {
        out.clear();
        let mut sink = out.sink();
        self.drain_into(&mut sink)
    }
}

impl<M, const CAP: usize> Default for EventQueue<M, CAP> {
    fn default() -> Self {
        Self::new()
    }
}

/// Linear request draining all currently queued [`Inbox<M>`] messages into `out` in one contiguous
/// bulk step (`inbox.drain_into(&mut ev_buf).do`).
#[blaze::linear]
pub struct DrainBatchReq<'a, M, const CAP: usize> {
    out: &'a mut EventBatch<M, CAP>,
}

impl<'a, M, const CAP: usize> DrainBatchReq<'a, M, CAP> {
    /// Consumes this request into its destination [`EventBatch`].
    #[blaze::consumes]
    #[inline]
    pub fn into_batch(self) -> &'a mut EventBatch<M, CAP> {
        self.out
    }
}

impl<'a, M, const CAP: usize> Request for DrainBatchReq<'a, M, CAP> {
    type Answer<'s> = usize;
}

/// Strong newtype identifying an armed timer inside a [`TimerQueue`] (Rule 73).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TimerId(pub u32);

/// One due timer event emitted by [`TimerQueue::drain_due`] or [`wait_batch`].
///
/// For repeating fixed-timestep timers (e.g. a 50ms 20Hz ECS world tick), multiple elapsed
/// intervals coalesce into one [`DueTimer`] carrying exact drift-free `missed_ticks` so the ECS
/// loop never falls into a death spiral or drifts off phase.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct DueTimer {
    /// Identifier of the armed timer that fired.
    pub id: TimerId,
    /// Original phase-locked deadline in milliseconds for this firing.
    pub scheduled_ms: u64,
    /// Actual monotonic clock timestamp in milliseconds when the timer was drained.
    pub fired_at_ms: u64,
    /// Additional repeating intervals coalesced into this firing (`0` for on-time or one-shot).
    pub missed_ticks: u32,
}

/// Schedule specification for an entry in [`TimerQueue`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum TimerSchedule {
    /// One-shot timer firing once when `now_ms >= deadline_ms`.
    Once { deadline_ms: u64 },
    /// Drift-free repeating fixed-timestep timer firing whenever `now_ms >= next_due_ms`, then
    /// advancing `next_due_ms` by an exact integer multiple of `period_ms`.
    Repeating { next_due_ms: u64, period_ms: u64 },
}

/// Contiguous zero-heap inline batch of [`DueTimer`]s drained in one bulk wake.
pub type DueBatch<const CAP: usize> = EventBatch<DueTimer, CAP>;

#[derive(Clone, Copy)]
struct TimerQueueEntry {
    id: TimerId,
    schedule: TimerSchedule,
}

impl TimerQueueEntry {
    #[inline]
    const fn due_ms(&self) -> u64 {
        match self.schedule {
            TimerSchedule::Once { deadline_ms } => deadline_ms,
            TimerSchedule::Repeating { next_due_ms, .. } => next_due_ms,
        }
    }
}

/// Bounded, zero-heap, `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` timer queue
/// supporting both one-shot deadlines and drift-free fixed-timestep repeating ticks with
/// `missed_ticks` coalescing and O(N) bounded cancellation (Rule 18 `bounded-progress`).
pub struct TimerQueue<const CAP: usize = SIM_DEFAULT_MAX_TIMERS> {
    entries: [Option<TimerQueueEntry>; CAP],
    next_id: u32,
    len: usize,
}

impl<const CAP: usize> TimerQueue<CAP> {
    /// Creates an empty bounded timer queue.
    pub fn new() -> Self {
        Self { entries: [None; CAP], next_id: 1, len: 0 }
    }

    /// Number of currently armed timers.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when zero timers are armed.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compile-time capacity `CAP`.
    #[inline]
    pub const fn cap(&self) -> usize {
        CAP
    }

    /// Arms a one-shot timer firing at absolute monotonic timestamp `deadline_ms`.
    #[inline]
    pub fn arm_once(&mut self, deadline_ms: u64) -> Result<TimerId, TimerError> {
        self.arm(TimerSchedule::Once { deadline_ms })
    }

    /// Arms a drift-free fixed-timestep repeating timer firing every `period_ms` starting at
    /// `now_ms + period_ms`. Refuses `period_ms == 0` loudly (`TimerError::ZeroPeriod`).
    #[inline]
    pub fn arm_repeating(&mut self, now_ms: u64, period_ms: u64) -> Result<TimerId, TimerError> {
        if period_ms == 0 {
            return Err(TimerError::ZeroPeriod);
        }
        self.arm(TimerSchedule::Repeating {
            next_due_ms: now_ms.saturating_add(period_ms),
            period_ms,
        })
    }

    /// Arms a timer with an explicit [`TimerSchedule`].
    pub fn arm(&mut self, schedule: TimerSchedule) -> Result<TimerId, TimerError> {
        if let TimerSchedule::Repeating { period_ms: 0, .. } = schedule {
            return Err(TimerError::ZeroPeriod);
        }
        let slot = self
            .entries
            .iter_mut()
            .find(|s| s.is_none())
            .ok_or(TimerError::TableFull { max_timers: CAP })?;
        let id = TimerId(self.next_id);
        self.next_id = self.next_id.wrapping_add(1).max(1);
        *slot = Some(TimerQueueEntry { id, schedule });
        self.len += 1;
        Ok(id)
    }

    /// Cancels an armed timer by [`TimerId`], returning `Err(TimerError::UnknownTimer(id))` if it
    /// is not currently armed (Rule 3 `no-fallback`).
    pub fn cancel(&mut self, id: TimerId) -> Result<(), TimerError> {
        for slot in &mut self.entries {
            if slot.is_some_and(|e| e.id == id) {
                *slot = None;
                self.len = self.len.saturating_sub(1);
                return Ok(());
            }
        }
        Err(TimerError::UnknownTimer(id))
    }

    /// Returns the earliest deadline in milliseconds across all armed timers, or `None` if empty.
    pub fn next_deadline_ms(&self) -> Option<u64> {
        let mut earliest: Option<u64> = None;
        for entry in self.entries.iter().flatten() {
            let due = entry.due_ms();
            earliest = Some(match earliest {
                Some(cur) if cur <= due => cur,
                _ => due,
            });
        }
        earliest
    }

    /// Passively checks whether at least one armed timer is due at `now_ms` without mutating any
    /// timer state.
    pub fn has_due(&self, now_ms: u64) -> bool {
        self.entries.iter().flatten().any(|e| now_ms >= e.due_ms())
    }

    /// Counts how many armed timers are currently due at `now_ms` without mutating any timer
    /// state.
    pub fn count_due(&self, now_ms: u64) -> usize {
        self.entries.iter().flatten().filter(|e| now_ms >= e.due_ms()).count()
    }

    /// Drains all timers due at or before `now_ms` into `out` in deterministic `(due_ms, id)`
    /// order, coalescing overdue repeating ticks without phase drift.
    pub fn drain_due<const OUT_CAP: usize>(
        &mut self,
        now_ms: u64,
        out: &mut DueBatch<OUT_CAP>,
    ) -> usize {
        out.clear();
        let mut drained = 0usize;
        while out.remaining() > 0 {
            let mut best_idx: Option<usize> = None;
            let mut best_key: (u64, TimerId) = (u64::MAX, TimerId(u32::MAX));
            for (idx, slot) in self.entries.iter().enumerate() {
                let Some(entry) = slot else { continue };
                let due = entry.due_ms();
                if now_ms < due {
                    continue;
                }
                let key = (due, entry.id);
                if best_idx.is_none() || key < best_key {
                    best_idx = Some(idx);
                    best_key = key;
                }
            }
            let Some(idx) = best_idx else { break };
            let Some(entry) = self.entries.get(idx).copied().flatten() else { break };
            let due_event = match entry.schedule {
                TimerSchedule::Once { deadline_ms } => {
                    if let Some(slot) = self.entries.get_mut(idx) {
                        *slot = None;
                    }
                    self.len = self.len.saturating_sub(1);
                    DueTimer {
                        id: entry.id,
                        scheduled_ms: deadline_ms,
                        fired_at_ms: now_ms,
                        missed_ticks: 0,
                    }
                }
                TimerSchedule::Repeating { next_due_ms, period_ms } => {
                    let late_ms = now_ms.saturating_sub(next_due_ms);
                    let extra_ticks = late_ms / period_ms;
                    let missed_ticks = extra_ticks.saturate::<u32>();
                    let advance = extra_ticks.saturating_add(1).saturating_mul(period_ms);
                    let updated_due = next_due_ms.saturating_add(advance);
                    if let Some(slot) = self.entries.get_mut(idx) {
                        *slot = Some(TimerQueueEntry {
                            id: entry.id,
                            schedule: TimerSchedule::Repeating {
                                next_due_ms: updated_due,
                                period_ms,
                            },
                        });
                    }
                    DueTimer {
                        id: entry.id,
                        scheduled_ms: next_due_ms,
                        fired_at_ms: now_ms,
                        missed_ticks,
                    }
                }
            };
            if out.push(due_event).is_err() {
                break;
            }
            drained += 1;
        }
        drained
    }
}

impl<const CAP: usize> Default for TimerQueue<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

/// Linear request draining all currently due timers into `out` in one contiguous bulk step
/// (`timer.drain_due(&mut tm_buf).do`).
#[blaze::linear]
pub struct DrainTimersReq<'a, const CAP: usize> {
    out: &'a mut DueBatch<CAP>,
}

impl<'a, const CAP: usize> DrainTimersReq<'a, CAP> {
    /// Consumes this request into its destination [`DueBatch`].
    #[blaze::consumes]
    #[inline]
    pub fn into_batch(self) -> &'a mut DueBatch<CAP> {
        self.out
    }
}

impl<'a, const CAP: usize> Request for DrainTimersReq<'a, CAP> {
    type Answer<'s> = usize;
}

/// Contiguous bulk-wake delivery returned by [`wait_batch`].
///
/// Delivers **all** currently queued inbound events AND **all** currently due timers together in
/// a single wakeup through narrow read-only slice views (`events() -> &[M]`,
/// `timers() -> &[DueTimer]`, Rule 91), paired with deterministic replay (`batch_seq`, `now_ms`)
/// and backpressure (`remaining_events`, `remaining_timers`) metadata.
pub struct BatchWake<'ev, 'tm, M> {
    events: &'ev [M],
    timers: &'tm [DueTimer],
    /// Strictly monotonic per-actor wake sequence number for bit-for-bit `blaze-sim` replay.
    pub batch_seq: u64,
    /// Monotonic runtime timestamp in milliseconds at which this bulk wake fired.
    pub now_ms: u64,
    /// Number of inbound events delivered in this wake (`self.events().len()`).
    pub events_len: usize,
    /// Number of due timers delivered in this wake (`self.timers().len()`).
    pub timers_len: usize,
    /// Additional queued inbox events still waiting after filling `events` (backpressure signal).
    pub remaining_events: u32,
    /// Additional due timers still waiting after filling `timers` (backpressure signal).
    pub remaining_timers: u32,
}

impl<M> BatchWake<'_, '_, M> {
    /// Narrow read-only slice view of all inbound events drained in this wake (Rule 91).
    #[inline]
    pub fn events(&self) -> &[M] {
        self.events
    }

    /// Narrow read-only slice view of all due timers drained in this wake (Rule 91).
    #[inline]
    pub fn timers(&self) -> &[DueTimer] {
        self.timers
    }

    /// Returns `true` if both slices are empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.events_len == 0 && self.timers_len == 0
    }

    /// Returns `true` when additional events or due timers remain buffered for immediate follow-up.
    #[inline]
    pub const fn has_backlog(&self) -> bool {
        self.remaining_events > 0 || self.remaining_timers > 0
    }
}

/// Linear single-wake request suspending until EITHER `>= 1` inbox event arrives OR `>= 1` timer
/// is due, then draining ALL queued events into `events` and ALL due timers into `timers` in one
/// contiguous [`BatchWake`] (`wait_batch(&inbox, &timer, &mut ev_buf, &mut tm_buf).do`).
#[blaze::linear]
pub struct WaitBatchReq<'ev, 'tm, M, const EV_CAP: usize, const TM_CAP: usize> {
    events: &'ev mut EventBatch<M, EV_CAP>,
    timers: &'tm mut DueBatch<TM_CAP>,
}

impl<'ev, 'tm, M, const EV_CAP: usize, const TM_CAP: usize>
    WaitBatchReq<'ev, 'tm, M, EV_CAP, TM_CAP>
{
    /// Consumes this request into `(events, timers)`.
    #[blaze::consumes]
    #[inline]
    pub fn into_buffers(self) -> (&'ev mut EventBatch<M, EV_CAP>, &'tm mut DueBatch<TM_CAP>) {
        (self.events, self.timers)
    }
}

impl<'ev, 'tm, M, const EV_CAP: usize, const TM_CAP: usize> Request
    for WaitBatchReq<'ev, 'tm, M, EV_CAP, TM_CAP>
{
    type Answer<'s> = BatchWake<'ev, 'tm, M>;
}

/// Suspends the actor ONCE until either `>= 1` message is queued in `inbox` OR `>= 1` timer is
/// due in `timer`, then drains ALL queued events into `events` and ALL due timers into `timers`
/// as one contiguous [`BatchWake`]:
///
/// ```ignore
/// #[blaze::hot_loop]
/// loop {
///     let wake = wait_batch(&inbox, &timer, &mut ev_buf, &mut tm_buf).do;
///     apply_events_soa(&mut ecs, wake.events());
///     run_timers_soa(&mut ecs, wake.timers());
///     outbox.flush_batch().do?;
/// }
/// ```
#[inline]
pub fn wait_batch<'ev, 'tm, M, const EV_CAP: usize, const TM_CAP: usize>(
    _inbox: &Inbox<M>,
    _timer: &Timer,
    events: &'ev mut EventBatch<M, EV_CAP>,
    timers: &'tm mut DueBatch<TM_CAP>,
) -> WaitBatchReq<'ev, 'tm, M, EV_CAP, TM_CAP> {
    WaitBatchReq { events, timers }
}

/// One typed `(target, msg)` entry buffered inside a bulk [`Outbox`].
#[derive(PartialEq, Eq)]
pub struct OutboxEntry<M> {
    /// Destination actor handle.
    pub target: ActorRef<M>,
    /// Typed message value to deliver.
    pub msg: M,
}

/// Bounded, zero-heap contiguous outbound message batch buffer for bulk ECS reply/broadcast
/// flushing (`#![no_std]`, `#![forbid(unsafe_code)]`, 0 stored allocators).
pub struct Outbox<M, const CAP: usize> {
    entries: FixedVec<OutboxEntry<M>, CAP>,
}

impl<M, const CAP: usize> Outbox<M, CAP> {
    /// Creates an empty bounded outbound batch buffer.
    #[inline]
    pub const fn new() -> Self {
        Self { entries: FixedVec::new() }
    }

    /// Number of outbound messages queued for the next flush.
    #[inline]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when zero outbound messages are queued.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Compile-time capacity `CAP`.
    #[inline]
    pub const fn cap(&self) -> usize {
        CAP
    }

    /// Remaining inline slots available before hitting `CAP`.
    #[inline]
    pub const fn remaining(&self) -> usize {
        CAP.saturating_sub(self.entries.len())
    }

    /// Appends `(target, msg)` to this outbound batch; returns `Err(QueueFull { value: msg, capacity: CAP })`
    /// if full so linear messages are never dropped.
    #[inline]
    pub fn try_send(&mut self, target: ActorRef<M>, msg: M) -> Result<(), QueueFull<M>> {
        self.entries
            .try_push(OutboxEntry { target, msg })
            .map_err(|entry| QueueFull { value: entry.msg, capacity: CAP })
    }

    /// Returns a narrow push-only [`OutboxWriter`] view for ECS systems (Rule 91): systems can
    /// only append outbound messages, never inspect, mutate, or flush raw backing storage.
    #[inline]
    pub fn writer(&mut self) -> OutboxWriter<'_, M, CAP> {
        OutboxWriter { entries: &mut self.entries, pushed: 0 }
    }

    /// Returns a narrow drain-only [`OutboxDrain`] iterator for drivers/handlers (Rule 91).
    #[inline]
    pub fn drain(&mut self) -> OutboxDrain<'_, M, CAP> {
        OutboxDrain { entries: &mut self.entries }
    }

    /// Builds an [`OutboxBatchReq`] flushing all buffered replies/broadcasts in ONE sans-IO batch
    /// (`outbox.flush_batch().do`).
    #[inline]
    pub fn flush_batch(&mut self) -> OutboxBatchReq<'_, M, CAP> {
        OutboxBatchReq { outbox: self }
    }
}

impl<M, const CAP: usize> Default for Outbox<M, CAP> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Narrow push-only view over an [`Outbox`] (Rule 91 `narrow-collection-views`): ECS systems can
/// only append outbound replies/broadcasts without inspecting, mutating, or flushing the buffer.
pub struct OutboxWriter<'a, M, const CAP: usize> {
    entries: &'a mut FixedVec<OutboxEntry<M>, CAP>,
    pushed: usize,
}

impl<M, const CAP: usize> OutboxWriter<'_, M, CAP> {
    /// Enqueues `(target, msg)` into the outbound batch; returns `Err(QueueFull)` giving ownership
    /// of `msg` back to the caller when full (Rules 18, 73).
    #[inline]
    pub fn push(&mut self, target: ActorRef<M>, msg: M) -> Result<(), QueueFull<M>> {
        self.entries
            .try_push(OutboxEntry { target, msg })
            .map_err(|entry| QueueFull { value: entry.msg, capacity: CAP })?;
        self.pushed += 1;
        Ok(())
    }

    /// Number of messages appended through this writer view.
    #[inline]
    pub const fn pushed(&self) -> usize {
        self.pushed
    }

    /// Remaining inline slots available before hitting `CAP`.
    #[inline]
    pub const fn remaining(&self) -> usize {
        CAP.saturating_sub(self.entries.len())
    }

    /// Returns `true` when no additional messages can be pushed.
    #[inline]
    pub const fn is_full(&self) -> bool {
        self.entries.len() >= CAP
    }
}

/// Narrow drain-only FIFO iterator over an [`Outbox`] (Rule 91 `narrow-collection-views`).
pub struct OutboxDrain<'a, M, const CAP: usize> {
    entries: &'a mut FixedVec<OutboxEntry<M>, CAP>,
}

impl<M, const CAP: usize> OutboxDrain<'_, M, CAP> {
    /// Number of unconsumed outbound entries remaining.
    #[inline]
    pub const fn remaining(&self) -> usize {
        self.entries.len()
    }
}

impl<M, const CAP: usize> Iterator for OutboxDrain<'_, M, CAP> {
    type Item = OutboxEntry<M>;

    #[inline]
    fn next(&mut self) -> Option<OutboxEntry<M>> {
        if self.entries.is_empty() {
            None
        } else {
            Some(self.entries.remove_shift(0))
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.entries.len();
        (len, Some(len))
    }
}

impl<M, const CAP: usize> ExactSizeIterator for OutboxDrain<'_, M, CAP> {}

impl<M, const CAP: usize> Drop for OutboxDrain<'_, M, CAP> {
    #[inline]
    fn drop(&mut self) {
        self.entries.clear();
    }
}

/// Linear request flushing an entire [`Outbox`] in ONE sans-IO batch (`outbox.flush_batch().do` /
/// `actors.send_batch(&mut outbox).do`).
#[blaze::linear]
pub struct OutboxBatchReq<'a, M, const CAP: usize> {
    outbox: &'a mut Outbox<M, CAP>,
}

impl<'a, M, const CAP: usize> OutboxBatchReq<'a, M, CAP> {
    /// Consumes this request into a narrow drain-only [`OutboxDrain`] view (Rule 91).
    #[blaze::consumes]
    #[inline]
    pub fn into_drain(self) -> OutboxDrain<'a, M, CAP> {
        self.outbox.drain()
    }
}

impl<'a, M, const CAP: usize> Request for OutboxBatchReq<'a, M, CAP> {
    type Answer<'s> = Result<usize, ActorError>;
}

// ---------------------------------------------------------------------------
// 4. Uniform Sans-IO Requests (`blaze_machine::Request`)
// ---------------------------------------------------------------------------

/// Linear request spawning a new typed actor running `program_id`.
#[blaze::linear]
#[derive(PartialEq, Eq)]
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
#[derive(PartialEq, Eq)]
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
#[derive(PartialEq, Eq)]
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
#[derive(PartialEq, Eq)]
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
#[derive(PartialEq, Eq)]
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
#[derive(PartialEq, Eq)]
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
#[derive(PartialEq, Eq)]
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
#[derive(PartialEq, Eq)]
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

/// Linear request suspending on an actor's [`Inbox<M>`] and yielding `M` directly
/// (`match inbox.recv().do { ... }`).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct RecvNeed<M> {
    _msg: PhantomData<fn() -> M>,
}

impl<M> RecvNeed<M> {
    /// Consumes this request token when serviced by a handler.
    #[blaze::consumes]
    #[inline]
    pub const fn consume(self) {}
}

impl<M> Request for RecvNeed<M> {
    type Answer<'s> = M;
}

/// Linear request polling an actor's [`Inbox<M>`] non-blockingly (`Option<M>`).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct TryRecvReq<M> {
    _msg: PhantomData<fn() -> M>,
}

impl<M> TryRecvReq<M> {
    /// Consumes this request token when serviced by a handler.
    #[blaze::consumes]
    #[inline]
    pub const fn consume(self) {}
}

impl<M> Request for TryRecvReq<M> {
    type Answer<'s> = Option<M>;
}

/// Linear request suspending until a [`Timer`] deadline/interval elapses (`timer.tick_wait().do`),
/// returning the monotonic timestamp in milliseconds at which the tick fired.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct TimerTickReq {
    /// Timer identifier within the actor.
    pub timer_id: u64,
    /// Timer delay or interval period in milliseconds.
    pub period_ms: u64,
    /// Whether the timer re-arms automatically after firing.
    pub repeating: bool,
}

impl TimerTickReq {
    /// Consumes this request into `(timer_id, period_ms, repeating)`.
    #[blaze::consumes]
    #[inline]
    pub const fn into_parts(self) -> (u64, u64, bool) {
        (self.timer_id, self.period_ms, self.repeating)
    }
}

impl Request for TimerTickReq {
    type Answer<'s> = u64;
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
        let Some(slot) = self.slots.get_mut(tail) else {
            return Err(value);
        };
        *slot = Some(value);
        self.len += 1;
        Ok(())
    }

    fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 || CAP == 0 {
            return None;
        }
        let item = self.slots.get_mut(self.head).and_then(Option::take);
        self.head = (self.head + 1) % CAP;
        self.len -= 1;
        item
    }
}

struct SimActorSlot<E, const MAILBOX_CAP: usize> {
    id: ActorId,
    alive: bool,
    code_gen: u64,
    next_batch_seq: u64,
    staged_swap: Option<HotSwapInfo>,
    inbox: InlineQueue<E, MAILBOX_CAP>,
    timer_queue: TimerQueue<SIM_DEFAULT_MAX_TIMERS>,
}

struct SimTimerSlot {
    owner: ActorId,
    timer_id: u64,
    period_ms: u64,
    repeating: bool,
    due_ms: u64,
    armed: bool,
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
/// runtime with bounded inline tables (rule 18 `bounded-progress`), virtual monotonic clock,
/// passive non-cancelling readiness polling, hot-reload safepoints, and zero stored allocators.
///
/// Executes [`SpawnReq`], [`SendReq`], [`RecvReq`], [`RecvNeed`], [`TryRecvReq`], [`AcceptReq`],
/// [`RebindConnReq`], [`TcpRecvReq`], [`TcpSendReq`], [`TcpCloseReq`], [`WaitAny2Req`],
/// [`WaitAny3Req`], [`TimerTickReq`], and [`HotSafepoint`] directly or through the uniform
/// [`blaze_machine::Handler`] adapter [`SimActorContext`].
pub struct SimActorRuntime<
    E,
    const MAX_ACTORS: usize = SIM_DEFAULT_MAX_ACTORS,
    const MAILBOX_CAP: usize = SIM_DEFAULT_MAILBOX_CAP,
    const MAX_CONNS: usize = SIM_DEFAULT_MAX_CONNS,
    const BUF_CAP: usize = SIM_DEFAULT_TCP_BUF_CAP,
> {
    node_id: u32,
    now_ms: u64,
    next_instance_id: u64,
    next_conn_id: u64,
    actors: [Option<SimActorSlot<E, MAILBOX_CAP>>; MAX_ACTORS],
    actor_count: usize,
    conns: [Option<SimTcpConn<BUF_CAP>>; MAX_CONNS],
    conn_count: usize,
    pending_accepts: InlineQueue<ConnHandle, MAX_CONNS>,
    timers: [Option<SimTimerSlot>; SIM_DEFAULT_MAX_TIMERS],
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
            now_ms: 0,
            next_instance_id: 1,
            next_conn_id: 1,
            actors: core::array::from_fn(|_| None),
            actor_count: 0,
            conns: core::array::from_fn(|_| None),
            conn_count: 0,
            pending_accepts: InlineQueue::new(),
            timers: core::array::from_fn(|_| None),
        }
    }

    /// Mints the 0-byte [`Actors`] capability for simulated actors running on this runtime.
    #[inline(always)]
    pub const fn actors(&self) -> Actors {
        Actors::grant_for_driver()
    }

    /// Mints a 0-byte [`Inbox<M>`] capability for simulated actors running on this runtime.
    #[inline(always)]
    pub const fn inbox<M>(&self) -> Inbox<M> {
        Inbox::grant_for_driver()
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

    /// Returns the runtime's deterministic virtual monotonic clock in milliseconds.
    #[inline(always)]
    pub const fn now_ms(&self) -> u64 {
        self.now_ms
    }

    /// Advances the runtime's deterministic virtual monotonic clock by `delta_ms` milliseconds.
    #[inline]
    pub fn advance_clock_ms(&mut self, delta_ms: u64) -> u64 {
        self.now_ms = self.now_ms.saturating_add(delta_ms);
        self.now_ms
    }

    /// Arms (or re-arms) `timer` for `owner` relative to [`Self::now_ms`].
    pub fn arm_timer(&mut self, owner: ActorId, timer: Timer) -> Result<u64, WaitError> {
        let due_ms = self.now_ms.saturating_add(timer.period_ms);
        if let Some(existing) = self
            .timers
            .iter_mut()
            .flatten()
            .find(|t| t.owner == owner && t.timer_id == timer.timer_id)
        {
            existing.period_ms = timer.period_ms;
            existing.repeating = timer.repeating;
            existing.due_ms = due_ms;
            existing.armed = true;
            return Ok(due_ms);
        }
        let slot = self
            .timers
            .iter_mut()
            .find(|s| s.is_none())
            .ok_or(WaitError::TimerTableFull { max_timers: SIM_DEFAULT_MAX_TIMERS })?;
        *slot = Some(SimTimerSlot {
            owner,
            timer_id: timer.timer_id,
            period_ms: timer.period_ms,
            repeating: timer.repeating,
            due_ms,
            armed: true,
        });
        Ok(due_ms)
    }

    /// Stages a zero-copy code-only live hot-reload swap (`migrated_bytes: 0`) for `actor` to
    /// execute on its next loop-top [`HotSafepoint`] without disconnecting any sockets.
    pub fn stage_hot_reload(
        &mut self,
        actor: ActorId,
        to_gen: u64,
        swap_ns: u64,
    ) -> Result<HotSwapInfo, ActorError> {
        self.stage_hot_reload_migrated(actor, to_gen, swap_ns, 0)
    }

    /// Stages a live hot-reload swap with explicit `migrated_bytes` (`0` for code-only flip;
    /// `> 0` for V1 -> V2 `TenantMemorySlice` schema migration).
    pub fn stage_hot_reload_migrated(
        &mut self,
        actor: ActorId,
        to_gen: u64,
        swap_ns: u64,
        migrated_bytes: u64,
    ) -> Result<HotSwapInfo, ActorError> {
        let slot = self.find_actor_mut(actor)?;
        let info = HotSwapInfo { from_gen: slot.code_gen, to_gen, swap_ns, migrated_bytes };
        slot.staged_swap = Some(info);
        Ok(info)
    }

    /// Returns the current active code generation of `actor`.
    pub fn actor_code_gen(&self, actor: ActorId) -> Result<u64, ActorError> {
        self.find_actor(actor).map(|s| s.code_gen)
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
        let slot = self
            .actors
            .iter_mut()
            .find(|s| s.is_none())
            .ok_or(ActorError::ActorTableFull { max_actors: MAX_ACTORS })?;
        let instance_id = self.next_instance_id;
        self.next_instance_id += 1;
        let id = ActorId::new(program_id, instance_id);
        *slot = Some(SimActorSlot {
            id,
            alive: true,
            code_gen: 1,
            next_batch_seq: 1,
            staged_swap: None,
            inbox: InlineQueue::new(),
            timer_queue: TimerQueue::new(),
        });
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
        let Some(slot) = self.conns.get_mut(slot_idx) else {
            return Err(TcpError::ConnTableFull { max_conns: MAX_CONNS });
        };
        *slot = Some(SimTcpConn {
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
            if slot.client_to_server.push(b).is_err() {
                return Err(TcpError::BufferFull { conn, capacity: BUF_CAP });
            }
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
        self.conns.iter().flatten().find(|c| c.handle == conn).and_then(|c| c.owner)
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
            } else if self.pending_accepts.push(handle).is_err() {
                return Err(TcpError::ConnTableFull { max_conns: MAX_CONNS });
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
        let Some(src) = slot.client_to_server.as_slice().get(slot.c2s_pos..slot.c2s_pos + take) else {
            return Err(TcpError::WouldBlock { conn });
        };
        let Some(dst) = scratch.get_mut(..take) else {
            return Err(TcpError::WouldBlock { conn });
        };
        dst.copy_from_slice(src);
        slot.c2s_pos += take;
        Ok(&*dst)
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
            if slot.server_to_client.push(b).is_err() {
                return Err(TcpError::BufferFull { conn, capacity: BUF_CAP });
            }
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

    /// Executes an [`Inbox::recv`] ([`RecvNeed<M>`]) for `caller`, yielding `M` directly when a
    /// message is queued.
    pub fn exec_recv_need<M>(
        &mut self,
        caller: ActorRef<M>,
        #[blaze::consumes] req: RecvNeed<M>,
    ) -> Result<M, ActorError>
    where
        E: TryInto<M>,
    {
        req.consume();
        self.exec_recv_by_id::<M>(caller.raw_id())
    }

    /// Executes a non-blocking [`Inbox::try_recv_req`] ([`TryRecvReq<M>`]) for `caller`.
    pub fn exec_try_recv<M>(
        &mut self,
        caller: ActorRef<M>,
        #[blaze::consumes] req: TryRecvReq<M>,
    ) -> Result<Option<M>, ActorError>
    where
        E: TryInto<M>,
    {
        req.consume();
        match self.exec_recv_by_id::<M>(caller.raw_id()) {
            Ok(msg) => Ok(Some(msg)),
            Err(ActorError::MailboxEmpty { .. }) => Ok(None),
            Err(err) => Err(err),
        }
    }

    /// Checks passively whether `source` is ready for `caller` WITHOUT consuming, mutating, or
    /// cancelling any state or linear buffer.
    pub fn is_source_ready(&self, caller: ActorId, source: WaitSource) -> bool {
        match source {
            WaitSource::TcpAccept { port } => self
                .conns
                .iter()
                .flatten()
                .any(|c| c.port == port && c.owner.is_none() && !c.closed),
            WaitSource::TcpReadable { conn } => self.find_conn(conn).is_ok_and(|c| {
                !c.closed
                    && c.owner == Some(caller)
                    && c.client_to_server.len() > c.c2s_pos
            }),
            WaitSource::Inbox => self.find_actor(caller).is_ok_and(|a| a.inbox.len() > 0),
            WaitSource::Timer { timer_id, period_ms, .. } => self
                .timers
                .iter()
                .flatten()
                .find(|t| t.owner == caller && t.timer_id == timer_id)
                .map_or(self.now_ms >= period_ms, |t| t.armed && self.now_ms >= t.due_ms),
        }
    }

    /// Executes a passive non-cancelling [`WaitAny2Req`] for `caller`, returning [`Ready2`]
    /// without consuming either source or cancelling any in-flight work.
    pub fn exec_wait_any2(
        &self,
        caller: ActorId,
        #[blaze::consumes] req: WaitAny2Req,
    ) -> Result<Ready2, WaitError> {
        let (first, second) = req.into_parts();
        if self.is_source_ready(caller, first) {
            Ok(Ready2::First)
        } else if self.is_source_ready(caller, second) {
            Ok(Ready2::Second)
        } else {
            Err(WaitError::NoneReady)
        }
    }

    /// Executes a passive non-cancelling [`WaitAny3Req`] for `caller`, returning [`Ready3`]
    /// without consuming any source or cancelling any in-flight work.
    pub fn exec_wait_any3(
        &self,
        caller: ActorId,
        #[blaze::consumes] req: WaitAny3Req,
    ) -> Result<Ready3, WaitError> {
        let (first, second, third) = req.into_parts();
        if self.is_source_ready(caller, first) {
            Ok(Ready3::First)
        } else if self.is_source_ready(caller, second) {
            Ok(Ready3::Second)
        } else if self.is_source_ready(caller, third) {
            Ok(Ready3::Third)
        } else {
            Err(WaitError::NoneReady)
        }
    }

    /// Executes a [`TimerTickReq`] (`timer.tick_wait().do`) against the runtime's deterministic
    /// virtual clock, re-arming repeating interval timers automatically.
    pub fn exec_timer_tick(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: TimerTickReq,
    ) -> Result<u64, WaitError> {
        let (timer_id, period_ms, repeating) = req.into_parts();
        if let Some(slot) = self
            .timers
            .iter_mut()
            .flatten()
            .find(|t| t.owner == caller && t.timer_id == timer_id)
        {
            if !slot.armed || self.now_ms < slot.due_ms {
                return Err(WaitError::TimerNotElapsed {
                    timer_id,
                    now_ms: self.now_ms,
                    due_ms: slot.due_ms,
                });
            }
            let fired_at = self.now_ms;
            if slot.repeating {
                slot.due_ms = self.now_ms.saturating_add(slot.period_ms);
            } else {
                slot.armed = false;
            }
            return Ok(fired_at);
        }
        if self.now_ms < period_ms {
            return Err(WaitError::TimerNotElapsed {
                timer_id,
                now_ms: self.now_ms,
                due_ms: period_ms,
            });
        }
        if repeating {
            self.arm_timer(caller, Timer::interval_ms(period_ms).with_id(timer_id))?;
        }
        Ok(self.now_ms)
    }

    /// Arms a one-shot timer in `actor`'s [`TimerQueue`] firing at `deadline_ms`.
    pub fn arm_once_timer(
        &mut self,
        actor: ActorId,
        deadline_ms: u64,
    ) -> Result<TimerId, TimerError> {
        let slot = self.find_actor_mut(actor).map_err(|_| TimerError::UnknownActor(actor))?;
        slot.timer_queue.arm_once(deadline_ms)
    }

    /// Arms a drift-free repeating timer in `actor`'s [`TimerQueue`] firing every `period_ms`
    /// starting at `self.now_ms() + period_ms`.
    pub fn arm_repeating_timer(
        &mut self,
        actor: ActorId,
        period_ms: u64,
    ) -> Result<TimerId, TimerError> {
        let now_ms = self.now_ms;
        let slot = self.find_actor_mut(actor).map_err(|_| TimerError::UnknownActor(actor))?;
        slot.timer_queue.arm_repeating(now_ms, period_ms)
    }

    /// Cancels an armed timer `id` inside `actor`'s [`TimerQueue`].
    pub fn cancel_timer(&mut self, actor: ActorId, id: TimerId) -> Result<(), TimerError> {
        let slot = self.find_actor_mut(actor).map_err(|_| TimerError::UnknownActor(actor))?;
        slot.timer_queue.cancel(id)
    }

    /// Returns the earliest armed deadline in milliseconds in `actor`'s [`TimerQueue`].
    pub fn next_timer_deadline_ms(&self, actor: ActorId) -> Result<Option<u64>, ActorError> {
        let slot = self.find_actor(actor)?;
        Ok(slot.timer_queue.next_deadline_ms())
    }

    /// Executes a [`DrainBatchReq`] draining all currently queued messages for `caller` into `out`.
    pub fn exec_drain_batch<M, const CAP: usize>(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: DrainBatchReq<'_, M, CAP>,
    ) -> Result<usize, ActorError>
    where
        E: TryInto<M>,
    {
        let out = req.into_batch();
        out.clear();
        let slot = self.find_actor_mut(caller)?;
        let mut drained = 0usize;
        while out.remaining() > 0 {
            let Some(env) = slot.inbox.pop_front() else { break };
            let msg = env.try_into().map_err(|_| ActorError::MessageTypeMismatch { actor: caller })?;
            if out.push(msg).is_err() {
                break;
            }
            drained += 1;
        }
        Ok(drained)
    }

    /// Executes a [`DrainTimersReq`] draining all timers due at `self.now_ms()` for `caller`.
    pub fn exec_drain_timers<const CAP: usize>(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: DrainTimersReq<'_, CAP>,
    ) -> Result<usize, ActorError> {
        let now_ms = self.now_ms;
        let out = req.into_batch();
        let slot = self.find_actor_mut(caller)?;
        Ok(slot.timer_queue.drain_due(now_ms, out))
    }

    /// Executes a single-wake [`WaitBatchReq`] (`wait_batch(&inbox, &timer, &mut ev_buf, &mut tm_buf).do`):
    /// returns `Err(WaitError::NoneReady)` if neither an inbox event nor a due timer is ready, or
    /// drains ALL queued events and ALL due timers together into one contiguous [`BatchWake`].
    pub fn exec_wait_batch<'ev, 'tm, M, const EV_CAP: usize, const TM_CAP: usize>(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: WaitBatchReq<'ev, 'tm, M, EV_CAP, TM_CAP>,
    ) -> Result<BatchWake<'ev, 'tm, M>, WaitError>
    where
        E: TryInto<M>,
    {
        let now_ms = self.now_ms;
        let (ev_buf, tm_buf) = req.into_buffers();
        let slot = self
            .find_actor_mut(caller)
            .map_err(|_| WaitError::UnknownActor { actor: caller })?;
        let has_events = slot.inbox.len() > 0;
        let has_timers = slot.timer_queue.has_due(now_ms);
        if !has_events && !has_timers {
            return Err(WaitError::NoneReady);
        }
        ev_buf.clear();
        let mut events_len = 0usize;
        while ev_buf.remaining() > 0 {
            let Some(env) = slot.inbox.pop_front() else { break };
            let Ok(msg) = env.try_into() else { break };
            if ev_buf.push(msg).is_err() {
                break;
            }
            events_len += 1;
        }
        let timers_len = slot.timer_queue.drain_due(now_ms, tm_buf);
        let batch_seq = slot.next_batch_seq;
        slot.next_batch_seq = slot.next_batch_seq.saturating_add(1);
        let remaining_events = slot.inbox.len().saturate::<u32>();
        let remaining_timers = slot.timer_queue.count_due(now_ms).saturate::<u32>();
        Ok(BatchWake {
            events: ev_buf.as_slice(),
            timers: tm_buf.as_slice(),
            batch_seq,
            now_ms,
            events_len,
            timers_len,
            remaining_events,
            remaining_timers,
        })
    }

    /// Executes an [`OutboxBatchReq`] (`outbox.flush_batch().do` / `actors.send_batch(&mut outbox).do`),
    /// delivering all buffered outbound messages in FIFO order in one bulk step.
    pub fn exec_send_batch<M, const CAP: usize>(
        &mut self,
        #[blaze::consumes] req: OutboxBatchReq<'_, M, CAP>,
    ) -> Result<usize, ActorError>
    where
        E: From<M>,
    {
        let mut sent = 0usize;
        for entry in req.into_drain() {
            self.exec_send(entry.target.send(entry.msg))?;
            sent += 1;
        }
        Ok(sent)
    }

    /// Executes a loop-top [`HotSafepoint`] for `caller`: swaps the actor's active `code_gen`
    /// atomically when a new generation is staged, leaving all owned sockets open and state intact.
    pub fn exec_hot_safepoint(
        &mut self,
        caller: ActorId,
        #[blaze::consumes] req: HotSafepoint,
    ) -> Result<Option<HotSwapInfo>, ActorError> {
        req.consume();
        let slot = self.find_actor_mut(caller)?;
        let swap = slot.staged_swap.take();
        if let Some(info) = swap {
            slot.code_gen = info.to_gen;
        }
        Ok(swap)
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

impl<
    'rt,
    E,
    M,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<RecvNeed<M>> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: TryInto<M>,
{
    type Error = ActorError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: RecvNeed<M>,
        deliver: impl FnOnce(Perform<<RecvNeed<M> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        request.consume();
        let msg = self.runtime.exec_recv_by_id::<M>(self.caller)?;
        Ok(deliver(Perform::Answered(msg)))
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
> Handler<TryRecvReq<M>> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: TryInto<M>,
{
    type Error = ActorError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: TryRecvReq<M>,
        deliver: impl FnOnce(Perform<<TryRecvReq<M> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        request.consume();
        let ans = match self.runtime.exec_recv_by_id::<M>(self.caller) {
            Ok(msg) => Some(msg),
            Err(ActorError::MailboxEmpty { .. }) => None,
            Err(err) => return Err(err),
        };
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
> Handler<WaitAny2Req> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = WaitError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: WaitAny2Req,
        deliver: impl FnOnce(Perform<<WaitAny2Req as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ready = self.runtime.exec_wait_any2(self.caller, request)?;
        Ok(deliver(Perform::Answered(ready)))
    }
}

impl<
    'rt,
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<WaitAny3Req> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = WaitError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: WaitAny3Req,
        deliver: impl FnOnce(Perform<<WaitAny3Req as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ready = self.runtime.exec_wait_any3(self.caller, request)?;
        Ok(deliver(Perform::Answered(ready)))
    }
}

impl<
    'rt,
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<TimerTickReq> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = WaitError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: TimerTickReq,
        deliver: impl FnOnce(Perform<<TimerTickReq as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let now = self.runtime.exec_timer_tick(self.caller, request)?;
        Ok(deliver(Perform::Answered(now)))
    }
}

impl<
    'rt,
    E,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<HotSafepoint> for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = ActorError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: HotSafepoint,
        deliver: impl FnOnce(Perform<<HotSafepoint as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let swap = self.runtime.exec_hot_safepoint(self.caller, request)?;
        Ok(deliver(Perform::Answered(swap)))
    }
}

impl<
    'rt,
    'a,
    E,
    M,
    const CAP: usize,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<DrainBatchReq<'a, M, CAP>>
    for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: TryInto<M>,
{
    type Error = ActorError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: DrainBatchReq<'a, M, CAP>,
        deliver: impl FnOnce(Perform<<DrainBatchReq<'a, M, CAP> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let drained = self.runtime.exec_drain_batch(self.caller, request)?;
        Ok(deliver(Perform::Answered(drained)))
    }
}

impl<
    'rt,
    'a,
    E,
    const CAP: usize,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<DrainTimersReq<'a, CAP>>
    for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
{
    type Error = ActorError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: DrainTimersReq<'a, CAP>,
        deliver: impl FnOnce(Perform<<DrainTimersReq<'a, CAP> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let drained = self.runtime.exec_drain_timers(self.caller, request)?;
        Ok(deliver(Perform::Answered(drained)))
    }
}

impl<
    'rt,
    'ev,
    'tm,
    E,
    M,
    const EV_CAP: usize,
    const TM_CAP: usize,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<WaitBatchReq<'ev, 'tm, M, EV_CAP, TM_CAP>>
    for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: TryInto<M>,
{
    type Error = WaitError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: WaitBatchReq<'ev, 'tm, M, EV_CAP, TM_CAP>,
        deliver: impl FnOnce(Perform<BatchWake<'ev, 'tm, M>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let wake = self.runtime.exec_wait_batch(self.caller, request)?;
        Ok(deliver(Perform::Answered(wake)))
    }
}

impl<
    'rt,
    'a,
    E,
    M,
    const CAP: usize,
    const MAX_ACTORS: usize,
    const MAILBOX_CAP: usize,
    const MAX_CONNS: usize,
    const BUF_CAP: usize,
> Handler<OutboxBatchReq<'a, M, CAP>>
    for SimActorContext<'rt, E, MAX_ACTORS, MAILBOX_CAP, MAX_CONNS, BUF_CAP>
where
    E: From<M>,
{
    type Error = core::convert::Infallible;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: OutboxBatchReq<'a, M, CAP>,
        deliver: impl FnOnce(Perform<<OutboxBatchReq<'a, M, CAP> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ans = self.runtime.exec_send_batch(request);
        Ok(deliver(Perform::Answered(ans)))
    }
}

// ---------------------------------------------------------------------------
// 6. Zero-Heap Deterministic Unit Tests (`actors::tests`)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use core::{fmt, mem::size_of};

    use blaze_machine::{DriveOpts, Handler, Machine, Perform, Request, Turn, drive};

    use super::{
        AcceptReq, ActorError, ActorId, ActorRef, Actors, ConnHandle, DueBatch, DueTimer,
        EventBatch, EventQueue, HotSafepoint, HotSwapInfo, Inbox, Outbox, QueueFull, Ready2,
        Ready3, RebindConnReq, RecvNeed, SendReq, SimActorRuntime, SpawnReq, Tcp, TcpCloseReq,
        TcpError, TcpListen, TcpRecvReq, TcpSendReq, Timer, TimerError, TimerId, TimerQueue,
        WaitError, WaitSource, Waitable, hot_safepoint, wait_any2, wait_any3, wait_batch,
    };

    impl fmt::Debug for ActorId {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl<M> fmt::Debug for ActorRef<M> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for ConnHandle {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for ActorError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for TcpError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for WaitError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for HotSwapInfo {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl<M> fmt::Debug for Inbox<M> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("Inbox")
        }
    }

    impl fmt::Debug for WaitSource {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                WaitSource::TcpAccept { port } => f.debug_struct("TcpAccept").field("port", &port).finish(),
                WaitSource::TcpReadable { conn } => f.debug_struct("TcpReadable").field("conn", &conn).finish(),
                WaitSource::Inbox => f.write_str("Inbox"),
                WaitSource::Timer { timer_id, period_ms, repeating } => f
                    .debug_struct("Timer")
                    .field("timer_id", &timer_id)
                    .field("period_ms", &period_ms)
                    .field("repeating", &repeating)
                    .finish(),
            }
        }
    }

    impl fmt::Debug for Ready2 {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(match *self {
                Ready2::First => "Ready2::First",
                Ready2::Second => "Ready2::Second",
            })
        }
    }

    impl fmt::Debug for Ready3 {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(match *self {
                Ready3::First => "Ready3::First",
                Ready3::Second => "Ready3::Second",
                Ready3::Third => "Ready3::Third",
            })
        }
    }

    impl<M: fmt::Debug> fmt::Debug for QueueFull<M> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("QueueFull")
                .field("value", &self.value)
                .field("capacity", &self.capacity)
                .finish()
        }
    }

    impl fmt::Debug for TimerId {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_tuple("TimerId").field(&self.0).finish()
        }
    }

    impl fmt::Debug for TimerError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                TimerError::TableFull { max_timers } => {
                    f.debug_struct("TableFull").field("max_timers", &max_timers).finish()
                }
                TimerError::ZeroPeriod => f.write_str("ZeroPeriod"),
                TimerError::UnknownTimer(id) => f.debug_tuple("UnknownTimer").field(&id).finish(),
                TimerError::UnknownActor(actor) => f.debug_tuple("UnknownActor").field(&actor).finish(),
            }
        }
    }

    impl fmt::Debug for DueTimer {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("DueTimer")
                .field("id", &self.id)
                .field("scheduled_ms", &self.scheduled_ms)
                .field("fired_at_ms", &self.fired_at_ms)
                .field("missed_ticks", &self.missed_ticks)
                .finish()
        }
    }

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

    #[test]
    fn inbox_passive_wait_any_and_timer_non_cancelling_multiplex() {
        assert_eq!(size_of::<Inbox<PlayerEntity>>(), 0);
        let inbox: Inbox<PlayerMsg> = Inbox::grant_for_driver();
        let inbox_copy = inbox;
        assert_eq!(inbox, inbox_copy);
        assert_eq!(inbox.try_recv(), None);

        let one_shot = Timer::after_ms(25).with_id(7);
        assert_eq!(one_shot.timer_id(), 7);
        assert_eq!(one_shot.period_ms(), 25);
        assert!(!one_shot.is_repeating());

        let heartbeat = Timer::interval_ms(50).with_id(1);
        assert!(heartbeat.is_repeating());
        assert_eq!(
            heartbeat.wait_source(),
            WaitSource::Timer { timer_id: 1, period_ms: 50, repeating: true }
        );

        let mut rt: SimActorRuntime<WorldEnvelope> = SimActorRuntime::new(4);
        let tcp_listen = rt.tcp_listen::<WORLD_PORT>();
        let tcp = rt.tcp();
        let inbox = rt.inbox::<PlayerMsg>();

        let coord: ActorRef<PlayerMsg> =
            rt.register_actor(WORLD_COORDINATOR_PROGRAM).expect("register coord");
        let player: ActorRef<PlayerMsg> =
            rt.register_actor(PLAYER_CONN_PROGRAM).expect("register player");
        let shard: ActorRef<ShardMsg> =
            rt.register_actor(REGION_SHARD_PROGRAM).expect("register shard");

        // 1. Passive 2-way wait (`wait_any2(&tcp_listen, &inbox)`): nothing ready yet.
        assert_eq!(
            rt.exec_wait_any2(coord.raw_id(), wait_any2(&tcp_listen, &inbox)),
            Err(WaitError::NoneReady)
        );

        // Inbound TCP connect makes `First` ready without accepting/mutating anything yet.
        let conn = rt.inject_tcp_connect(WORLD_PORT).expect("connect");
        assert_eq!(
            rt.exec_wait_any2(coord.raw_id(), wait_any2(&tcp_listen, &inbox)),
            Ok(Ready2::First)
        );
        let accepted = rt.exec_accept(coord.raw_id(), tcp_listen.accept()).expect("accept");
        assert_eq!(accepted, conn);
        rt.exec_rebind(coord.raw_id(), tcp_listen.rebind(conn, player)).expect("rebind");

        // 2. Passive 3-way wait (`wait_any3(&inbox, &conn, &heartbeat)`) for `player`.
        rt.arm_timer(player.raw_id(), heartbeat).expect("arm heartbeat");
        assert_eq!(
            rt.exec_wait_any3(player.raw_id(), wait_any3(&inbox, &conn, &heartbeat)),
            Err(WaitError::NoneReady)
        );

        // Advance virtual clock by 50 ms -> `Third` (heartbeat timer) becomes ready without
        // touching `inbox` or `conn`.
        assert_eq!(rt.advance_clock_ms(50), 50);
        assert_eq!(
            rt.exec_wait_any3(player.raw_id(), wait_any3(&inbox, &conn, &heartbeat)),
            Ok(Ready3::Third)
        );
        assert_eq!(rt.exec_timer_tick(player.raw_id(), heartbeat.tick_wait()), Ok(50));
        // Repeating interval timer re-armed for t=100 ms.
        assert_eq!(
            rt.exec_timer_tick(player.raw_id(), heartbeat.tick_wait()),
            Err(WaitError::TimerNotElapsed { timer_id: 1, now_ms: 50, due_ms: 100 })
        );

        // Client writes bytes -> `Second` becomes ready; bytes remain completely intact until
        // explicitly read by `tcp.recv(conn)`.
        rt.inject_client_bytes(conn, b"move!").expect("client bytes");
        assert_eq!(
            rt.exec_wait_any3(player.raw_id(), wait_any3(&inbox, &conn, &heartbeat)),
            Ok(Ready3::Second)
        );
        let mut scratch = [0u8; 8];
        let got = rt
            .exec_tcp_recv(player.raw_id(), tcp.recv(conn), &mut scratch)
            .expect("tcp recv");
        assert_eq!(got, b"move!");

        // Enqueue 2 typed messages -> `First` becomes ready; `RecvNeed<M>` yields `M` directly
        // and `try_recv_req` drains the remaining message non-blockingly.
        rt.exec_send(player.send(PlayerMsg::Attach { conn, shard })).expect("send 1");
        rt.exec_send(player.send(PlayerMsg::Ack { shard_coords: (1, 0), x: 18, y: 0 }))
            .expect("send 2");

        {
            let mut pctx = rt.context_for(player.raw_id());
            let ready = pctx
                .perform(wait_any3(&inbox, &conn, &heartbeat), |p| match p {
                    Perform::Answered(r) => r,
                    Perform::Stopped(_) => unreachable!(),
                })
                .expect("wait_any3 ready");
            assert_eq!(ready, Ready3::First);

            let recv_need: RecvNeed<PlayerMsg> = inbox.recv();
            let first_msg = pctx
                .perform(recv_need, |p| match p {
                    Perform::Answered(m) => m,
                    Perform::Stopped(_) => unreachable!(),
                })
                .expect("recv_need ok");
            assert_eq!(first_msg, PlayerMsg::Attach { conn, shard });

            let drained = pctx
                .perform(inbox.try_recv_req(), |p| match p {
                    Perform::Answered(m) => m,
                    Perform::Stopped(_) => unreachable!(),
                })
                .expect("try_recv ok");
            assert_eq!(drained, Some(PlayerMsg::Ack { shard_coords: (1, 0), x: 18, y: 0 }));

            let empty = pctx
                .perform(inbox.try_recv_req(), |p| match p {
                    Perform::Answered(m) => m,
                    Perform::Stopped(_) => unreachable!(),
                })
                .expect("try_recv empty ok");
            assert_eq!(empty, None);
        }
    }

    #[test]
    fn hot_reload_loop_top_safepoint_preserves_state_and_sockets() {
        let mut local_world_x: i32 = 18;
        // Outside a staged swap, `hot_safepoint` is a zero-overhead no-op returning `None`.
        assert_eq!(hot_safepoint(&mut local_world_x), None);
        assert_eq!(local_world_x, 18);

        let mut rt: SimActorRuntime<WorldEnvelope> = SimActorRuntime::new(5);
        let tcp_listen = rt.tcp_listen::<WORLD_PORT>();
        let tcp = rt.tcp();
        let coord: ActorRef<PlayerMsg> =
            rt.register_actor(WORLD_COORDINATOR_PROGRAM).expect("register coord");
        let player: ActorRef<PlayerMsg> =
            rt.register_actor(PLAYER_CONN_PROGRAM).expect("register player");

        let conn = rt.inject_tcp_connect(WORLD_PORT).expect("connect");
        rt.exec_accept(coord.raw_id(), tcp_listen.accept()).expect("accept");
        rt.exec_rebind(coord.raw_id(), tcp_listen.rebind(conn, player)).expect("rebind");
        rt.exec_tcp_send(player.raw_id(), tcp.send(conn, b"gen1")).expect("send gen1");

        // No reload staged yet -> safepoint returns `None` and generation stays 1.
        assert_eq!(rt.actor_code_gen(player.raw_id()), Ok(1));
        assert_eq!(rt.exec_hot_safepoint(player.raw_id(), HotSafepoint::new()), Ok(None));

        // Stage zero-copy code-only live hot-reload from generation 1 -> 2 (`migrated_bytes == 0`).
        let staged = rt
            .stage_hot_reload(player.raw_id(), 2, 420)
            .expect("stage hot reload");
        assert_eq!(
            staged,
            HotSwapInfo { from_gen: 1, to_gen: 2, swap_ns: 420, migrated_bytes: 0 }
        );
        assert!(staged.is_zero_copy());

        // Hit loop-top `HotSafepoint` through `blaze_machine::Handler`: swaps cleanly to gen 2
        // without disconnecting `conn` or touching `local_world_x`.
        let swapped = {
            let mut pctx = rt.context_for(player.raw_id());
            pctx.perform(HotSafepoint::new(), |p| match p {
                Perform::Answered(info) => info,
                Perform::Stopped(_) => unreachable!(),
            })
            .expect("hot safepoint ok")
        };
        assert_eq!(
            swapped,
            Some(HotSwapInfo { from_gen: 1, to_gen: 2, swap_ns: 420, migrated_bytes: 0 })
        );
        assert_eq!(rt.actor_code_gen(player.raw_id()), Ok(2));
        assert_eq!(local_world_x, 18);
        assert!(rt.conn_is_open(conn));
        assert_eq!(rt.conn_disconnect_count(conn), 0);

        // Next iteration continues writing on the exact same open TCP connection under gen 2!
        rt.exec_tcp_send(player.raw_id(), tcp.send(conn, b"+gen2")).expect("send gen2");
        assert_eq!(rt.sent_to_client(conn), Ok(&b"gen1+gen2"[..]));
    }

    #[test]
    fn ecs_bulk_event_and_repeating_timer_batch_tick() {
        const ENTITY_COUNT: usize = 32;
        const ECS_WORLD_PROGRAM: u64 = 10;
        const OBSERVER_PROGRAM: u64 = 11;

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        struct EntityMove {
            entity_idx: u8,
            dx: i16,
            dy: i16,
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        struct PosSync {
            entity_idx: u8,
            x: i16,
            y: i16,
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum EcsEnvelope {
            Move(EntityMove),
            Sync(PosSync),
        }

        impl From<EntityMove> for EcsEnvelope {
            fn from(m: EntityMove) -> Self {
                EcsEnvelope::Move(m)
            }
        }

        impl From<PosSync> for EcsEnvelope {
            fn from(s: PosSync) -> Self {
                EcsEnvelope::Sync(s)
            }
        }

        impl TryFrom<EcsEnvelope> for EntityMove {
            type Error = EcsEnvelope;

            fn try_from(env: EcsEnvelope) -> Result<Self, Self::Error> {
                match env {
                    EcsEnvelope::Move(m) => Ok(m),
                    other => Err(other),
                }
            }
        }

        impl TryFrom<EcsEnvelope> for PosSync {
            type Error = EcsEnvelope;

            fn try_from(env: EcsEnvelope) -> Result<Self, Self::Error> {
                match env {
                    EcsEnvelope::Sync(s) => Ok(s),
                    other => Err(other),
                }
            }
        }

        // Pure SoA ECS world state (0 heap allocations, flat bounded slabs).
        struct EcsWorldSoa {
            pos_x: [i16; ENTITY_COUNT],
            pos_y: [i16; ENTITY_COUNT],
            mana: [u16; ENTITY_COUNT],
            cooldown_active: [bool; ENTITY_COUNT],
            world_ticks: u32,
        }

        impl EcsWorldSoa {
            fn new() -> Self {
                let mut cooldown_active = [false; ENTITY_COUNT];
                cooldown_active[0] = true;
                Self {
                    pos_x: [0; ENTITY_COUNT],
                    pos_y: [0; ENTITY_COUNT],
                    mana: [10; ENTITY_COUNT],
                    cooldown_active,
                    world_ticks: 0,
                }
            }
        }

        // 1. Standalone `EventQueue` + linear-safe `QueueFull<M>` + narrow `BatchSink` /
        //    `BatchDrain` and `TimerQueue` (`TimerError`) checks.
        let mut q: EventQueue<u16, 4> = EventQueue::new();
        assert_eq!(q.push(1), Ok(()));
        assert_eq!(q.push(2), Ok(()));
        assert_eq!(q.push(3), Ok(()));
        assert_eq!(q.push(4), Ok(()));
        let full_err = q.push(5).expect_err("bounded queue returns ownership on full");
        assert_eq!(full_err, QueueFull { value: 5, capacity: 4 });
        assert_eq!(full_err.into_inner(), 5);

        let mut local_batch: EventBatch<u16, 4> = EventBatch::new();
        {
            let mut sink = local_batch.sink();
            assert_eq!(q.drain_into(&mut sink), 4);
            assert_eq!(sink.pushed(), 4);
            assert!(sink.is_full());
        }
        assert_eq!(local_batch.as_slice(), &[1, 2, 3, 4]);
        let mut sum: u16 = 0;
        for val in local_batch.drain() {
            sum += val;
        }
        assert_eq!(sum, 10);
        assert!(local_batch.is_empty());

        let mut tq: TimerQueue<1> = TimerQueue::new();
        assert_eq!(tq.arm_repeating(0, 0), Err(TimerError::ZeroPeriod));
        let cancelled_id = tq.arm_once(20).expect("arm cancelled");
        assert_eq!(tq.arm_once(30), Err(TimerError::TableFull { max_timers: 1 }));
        assert_eq!(tq.cancel(cancelled_id), Ok(()));
        assert_eq!(tq.cancel(cancelled_id), Err(TimerError::UnknownTimer(cancelled_id)));
        assert!(tq.is_empty());

        // Verify linear-safe `QueueFull<M>` ownership return on `OutboxWriter::push`.
        let mut small_outbox: Outbox<PosSync, 1> = Outbox::new();
        let dummy_target = ActorRef::<PosSync>::new(OBSERVER_PROGRAM, 99);
        {
            let mut w = small_outbox.writer();
            assert_eq!(w.push(dummy_target, PosSync { entity_idx: 0, x: 1, y: 2 }), Ok(()));
            let overflow = PosSync { entity_idx: 1, x: 3, y: 4 };
            let err = w.push(dummy_target, overflow).expect_err("outbox full returns M");
            assert_eq!(err, QueueFull { value: overflow, capacity: 1 });
            assert_eq!(err.into_inner(), overflow);
        }

        // 2. Full ECS bulk-tick simulation over `SimActorRuntime`:
        //    32 entity move events + repeating 50ms 20Hz world tick + one-shot spell cooldown.
        let mut rt: SimActorRuntime<EcsEnvelope, 8, 64, 8, 256> = SimActorRuntime::new(7);
        let actors = rt.actors();
        let inbox = rt.inbox::<EntityMove>();
        let observer_inbox = rt.inbox::<PosSync>();
        let tcp_listen = rt.tcp_listen::<WORLD_PORT>();
        let tcp = rt.tcp();
        let timer = Timer::interval_ms(50);

        let world_ref: ActorRef<EntityMove> =
            rt.register_actor(ECS_WORLD_PROGRAM).expect("register world");
        let observer_ref: ActorRef<PosSync> =
            rt.register_actor(OBSERVER_PROGRAM).expect("register observer");

        // Attach a live TCP connection to the world actor so we verify zero disconnects across
        // hot-reload between bulk ticks.
        let conn = rt.inject_tcp_connect(WORLD_PORT).expect("connect");
        rt.exec_accept(world_ref.raw_id(), tcp_listen.accept()).expect("accept");
        rt.exec_tcp_send(world_ref.raw_id(), tcp.send(conn, b"t0")).expect("send t0");

        let tick_id: TimerId =
            rt.arm_repeating_timer(world_ref.raw_id(), 50).expect("arm 50ms tick");
        let spell_id: TimerId =
            rt.arm_once_timer(world_ref.raw_id(), 50).expect("arm 50ms spell cooldown");
        let bogus_id: TimerId =
            rt.arm_once_timer(world_ref.raw_id(), 40).expect("arm cancelled timer");
        assert_eq!(rt.cancel_timer(world_ref.raw_id(), bogus_id), Ok(()));
        assert_eq!(rt.next_timer_deadline_ms(world_ref.raw_id()), Ok(Some(50)));

        // Enqueue a burst of 32 entity movement events.
        for idx in 0..ENTITY_COUNT {
            let entity_idx = u8::try_from(idx).expect("idx < 32");
            let delta = i16::try_from(idx + 1).expect("delta fits i16");
            rt.exec_send(world_ref.send(EntityMove {
                entity_idx,
                dx: delta,
                dy: -delta,
            }))
            .expect("enqueue move");
        }
        assert_eq!(rt.mailbox_len(world_ref.raw_id()), ENTITY_COUNT);

        // Advance virtual clock to 50ms so BOTH timers and all 32 events are ready together.
        assert_eq!(rt.advance_clock_ms(50), 50);

        let mut ecs = EcsWorldSoa::new();
        let mut ev_buf: EventBatch<EntityMove, 64> = EventBatch::new();
        let mut tm_buf: DueBatch<16> = DueBatch::new();
        let mut outbox: Outbox<PosSync, 64> = Outbox::new();

        // Bulk Tick #1: ONE `wait_batch` drains all 32 events + both due timers together!
        {
            let wake = rt
                .exec_wait_batch(
                    world_ref.raw_id(),
                    wait_batch(&inbox, &timer, &mut ev_buf, &mut tm_buf),
                )
                .expect("bulk wake #1");
            assert_eq!(wake.batch_seq, 1);
            assert_eq!(wake.now_ms, 50);
            assert_eq!(wake.events_len, ENTITY_COUNT);
            assert_eq!(wake.timers_len, 2);
            assert_eq!(wake.remaining_events, 0);
            assert_eq!(wake.remaining_timers, 0);
            assert!(!wake.has_backlog());

            // Apply all 32 events in one tight SoA loop and buffer replies in narrow `OutboxWriter`.
            let mut reply_writer = outbox.writer();
            for ev in wake.events() {
                let idx = usize::from(ev.entity_idx);
                ecs.pos_x[idx] += ev.dx;
                ecs.pos_y[idx] += ev.dy;
                reply_writer
                    .push(
                        observer_ref,
                        PosSync {
                            entity_idx: ev.entity_idx,
                            x: ecs.pos_x[idx],
                            y: ecs.pos_y[idx],
                        },
                    )
                    .expect("outbox has room");
            }
            assert_eq!(reply_writer.pushed(), ENTITY_COUNT);

            // Process all due timers in bulk: repeating 20Hz tick + one-shot spell cooldown.
            assert_eq!(
                wake.timers(),
                &[
                    DueTimer { id: tick_id, scheduled_ms: 50, fired_at_ms: 50, missed_ticks: 0 },
                    DueTimer { id: spell_id, scheduled_ms: 50, fired_at_ms: 50, missed_ticks: 0 },
                ]
            );
            for due in wake.timers() {
                if due.id == tick_id {
                    let ticks = due.missed_ticks.saturating_add(1);
                    ecs.world_ticks += ticks;
                    let regen = u16::try_from(ticks).unwrap_or(u16::MAX);
                    for mana in &mut ecs.mana {
                        *mana = mana.saturating_add(regen);
                    }
                } else if due.id == spell_id {
                    ecs.cooldown_active[0] = false;
                }
            }
        }

        // Flush ALL 32 outbound position syncs in ONE sans-IO batch (`actors.send_batch`).
        assert_eq!(outbox.len(), ENTITY_COUNT);
        let flushed = rt
            .exec_send_batch(actors.send_batch(&mut outbox))
            .expect("flush outbox batch");
        assert_eq!(flushed, ENTITY_COUNT);
        assert!(outbox.is_empty());
        assert_eq!(rt.mailbox_len(observer_ref.raw_id()), ENTITY_COUNT);

        // Observer drains all 32 replies in ONE bulk `inbox.drain_into` step.
        let mut sync_buf: EventBatch<PosSync, 64> = EventBatch::new();
        let obs_drained = rt
            .exec_drain_batch(observer_ref.raw_id(), observer_inbox.drain_into(&mut sync_buf))
            .expect("observer drain batch");
        assert_eq!(obs_drained, ENTITY_COUNT);
        assert_eq!(sync_buf.len(), ENTITY_COUNT);
        assert_eq!(sync_buf.as_slice()[0], PosSync { entity_idx: 0, x: 1, y: -1 });
        assert_eq!(sync_buf.as_slice()[31], PosSync { entity_idx: 31, x: 32, y: -32 });
        assert_eq!(ecs.world_ticks, 1);
        assert!(!ecs.cooldown_active[0]);
        assert_eq!(ecs.mana[0], 11);

        // 3. Hot-reload cleanly at loop-top safepoint between bulk ticks (zero-copy, zero TCP
        //    disconnects!).
        rt.stage_hot_reload(world_ref.raw_id(), 2, 180).expect("stage hot reload");
        let swap = rt
            .exec_hot_safepoint(world_ref.raw_id(), HotSafepoint::new())
            .expect("hot safepoint");
        assert_eq!(
            swap,
            Some(HotSwapInfo { from_gen: 1, to_gen: 2, swap_ns: 180, migrated_bytes: 0 })
        );
        assert!(swap.expect("swapped").is_zero_copy());
        assert_eq!(rt.actor_code_gen(world_ref.raw_id()), Ok(2));
        assert!(rt.conn_is_open(conn));
        assert_eq!(rt.conn_disconnect_count(conn), 0);

        // 4. Advance virtual clock by 175ms (50 -> 225ms): spans ticks at 100, 150, 200ms!
        //    Verify drift-free `missed_ticks == 2` coalescing, monotonic `batch_seq == 2`,
        //    phase-locked next deadline at 250ms, and one-shot `spell_id` NOT firing again.
        assert_eq!(rt.advance_clock_ms(175), 225);
        {
            let mut wctx = rt.context_for(world_ref.raw_id());
            let timers_seen = wctx
                .perform(wait_batch(&inbox, &timer, &mut ev_buf, &mut tm_buf), |p| match p {
                    Perform::Answered(wake) => {
                        assert_eq!(wake.batch_seq, 2);
                        assert_eq!(wake.now_ms, 225);
                        assert_eq!(wake.events_len, 0);
                        assert_eq!(wake.timers_len, 1);
                        assert_eq!(wake.remaining_events, 0);
                        assert_eq!(wake.remaining_timers, 0);
                        let due = wake.timers()[0];
                        assert_eq!(
                            due,
                            DueTimer {
                                id: tick_id,
                                scheduled_ms: 100,
                                fired_at_ms: 225,
                                missed_ticks: 2,
                            }
                        );
                        let ticks = due.missed_ticks.saturating_add(1);
                        ecs.world_ticks += ticks;
                        wake.timers_len
                    }
                    Perform::Stopped(_) => unreachable!(),
                })
                .expect("bulk wake #2 via Handler");
            assert_eq!(timers_seen, 1);
        }

        // Verify backpressure metadata (`remaining_events > 0`) when event buffer is smaller than
        // the queued burst.
        for idx in 0..5u8 {
            rt.exec_send(world_ref.send(EntityMove { entity_idx: idx, dx: 1, dy: 0 }))
                .expect("enqueue burst");
        }
        let mut tiny_ev: EventBatch<EntityMove, 2> = EventBatch::new();
        {
            let wake = rt
                .exec_wait_batch(
                    world_ref.raw_id(),
                    wait_batch(&inbox, &timer, &mut tiny_ev, &mut tm_buf),
                )
                .expect("backpressure wake");
            assert_eq!(wake.batch_seq, 3);
            assert_eq!(wake.events_len, 2);
            assert_eq!(wake.remaining_events, 3);
            assert!(wake.has_backlog());
        }
        // Drain remaining 3 events so inbox is clean.
        assert_eq!(
            rt.exec_drain_batch(world_ref.raw_id(), inbox.drain_into(&mut ev_buf)),
            Ok(3)
        );

        // Total ticks = 1 (at 50ms) + 3 (at 100, 150, 200ms) = 4, and next deadline is 250ms!
        assert_eq!(ecs.world_ticks, 4);
        assert_eq!(rt.next_timer_deadline_ms(world_ref.raw_id()), Ok(Some(250)));

        // Advance to 250ms and verify `timer.drain_due(&mut tm_buf)` via `Handler<DrainTimersReq>`.
        assert_eq!(rt.advance_clock_ms(25), 250);
        let drained_timers = {
            let mut wctx = rt.context_for(world_ref.raw_id());
            wctx.perform(timer.drain_due(&mut tm_buf), |p| match p {
                Perform::Answered(n) => n,
                Perform::Stopped(_) => unreachable!(),
            })
            .expect("drain_due via Handler")
        };
        assert_eq!(drained_timers, 1);
        assert_eq!(
            tm_buf.as_slice(),
            &[DueTimer { id: tick_id, scheduled_ms: 250, fired_at_ms: 250, missed_ticks: 0 }]
        );

        // Open TCP socket remains live after hot-reload and multiple bulk ticks.
        rt.exec_tcp_send(world_ref.raw_id(), tcp.send(conn, b"+t5")).expect("send t5");
        assert_eq!(rt.sent_to_client(conn), Ok(&b"t0+t5"[..]));
        assert_eq!(rt.conn_disconnect_count(conn), 0);
    }
}
