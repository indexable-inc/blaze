//! Zero-socket 1-process JIT execution driver (`run_in_process`) backed by an in-process
//! [`InProcessBridge`] and lock-free [`ShmPromoteRing`].
//!
//! Replaces the 2-process `UnixStream` `socketpair` (`BLAZE_LAUNCH_FD=3` + `read_socket` thread +
//! blocking `poll`/`read`/`write` syscalls) on Blaze's default JIT execution path:
//!
//! - **1 process, 0 sockets:** `blaze-cli`'s compiler coordinator and `blaze-launch-rt`'s
//!   `NativeMemory` + `RunMode` control loop execute inside the same process.
//! - **Direct `BZEX01` / `DirectMmap` boot:** warm boot images are passed directly as typed slices
//!   (zero `setenv`/`getenv` races) and mapped into `NativeMemory` with `CodePatchBatch` (one
//!   coalesced icache invalidation).
//! - **Lock-free hot promotion (`ShmPromoteRing`):** hot-function counters push [`PromoteReq`]
//!   non-blockingly into `InProcessBridge::promote_ring()` with zero socket I/O; background
//!   compiler workers pop directly from the ring and publish promoted `CodeRecord`s back for
//!   atomic `Release`/`Acquire` slot swap via `CodePatchBatch`.
//! - **Zero `read_socket` thread:** the parent delivers frames directly into `Shared::send`
//!   (waking `control_in_process` via futex/ulock in microseconds), and `control_in_process` uses
//!   `Shared::wait_timeout(TICK_MS)` for periodic hot-counter and eager-native checks.

use core::alloc::Allocator;
use core::ffi::{c_char, c_int};
use core::fmt::Write as _;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use core::time::Duration;
use std::collections::{BTreeMap, VecDeque};
use std::ffi::CString;
use std::sync::{Arc, Condvar, Mutex};
use std::thread;

pub(super) mod entry_thread;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_launch::wire::RecordId;
use blaze_launch::wire::run::Symbol as WireSymbol;
use blaze_launch::wire::tier_up::{TierUpRequest, TierUpUp};
use blaze_launch::Slot;
use blaze_own::{Vec as OwnVec, cap};
use blaze_run::{SlotId, Why};

use crate::guarded::guard;
use crate::native_lib::RecordFiles;
use crate::shm_jit_ring::{PromoteReq, ShmPromoteRing, ShmRingConfig, ShmRingError};
use crate::stub_wait::Answer;
use crate::table::{Event as Queued, Shared};

use super::{
    Act, Bind, EagerOpenGate, EntryExit, Event, Handed, HostTableAt, JIT_ENTRY_STACK_BYTES,
    MOST_SLOTS, Memory as _, NativeExpect, NativeMemory, NativeStart,
    Plant, Ready, ReadyGuard, RecordSource, RunMode, RunModeError, Stop, TICK_MS, WhyText, boot_image_rt,
    call_entry_with, load_eager_native, load_lazy_native, now, open_native_for_boot_image, personality,
};

/// Result of an in-process JIT execution run.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum InProcessExit {
    /// Guest entry returned cleanly with exit code `status`.
    Returned(i32),
    /// Guest entry unwound via an uncaught guest panic (equivalent to `SIGABRT`).
    Unwound,
    /// Runtime failed to start or execute guest code.
    Failed(String),
}

/// Safe entry-form handoff for [`run_in_process`].
///
/// The launcher must pair each trusted entry with its matching ABI. This crate
/// erases the hosted table type to avoid a dependency on bstd.
pub enum InProcessHanded<F> {
    /// `fn main()` (unit entry, exit status 0).
    Unit,
    /// `extern "C-unwind" fn(argc, argv) -> i32` receiving explicit guest arguments.
    CMain,
    /// One checked test entry. The parent must send the pinned SEH v1
    /// personality before the first Need. Unit tests return no status.
    #[cfg(all(windows, target_arch = "aarch64"))]
    WindowsTest { personality: CodeSymbol, unit: bool },
    /// For bstd's hosted entry, `make` runs on the guest thread and must return
    /// a stable owner of the host (the CLI uses `Box<Hosting>`) and that host's
    /// `bstd::wire::HostTable`. Moving the pair must preserve the table's pointers.
    Hosted(F),
}

/// Outcome of reading from [`InProcessBridge::recv_into`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InProcessRecv {
    /// Appended `bytes` (> 0) into the caller's inbox buffer.
    Bytes(usize),
    /// Timeout elapsed before any new guest bytes or promotion requests arrived.
    TimedOut,
    /// Guest closed its side cleanly and no unread bytes remain.
    Closed,
}

struct ParentInbox {
    bytes: VecDeque<u8>,
    guest_closed: bool,
}

struct GuestLink {
    shared: Option<Arc<Shared>>,
    pending_down: VecDeque<Box<[u8]>>,
    parent_closed: bool,
    guest_closed: bool,
}

/// Lock-free promotion ring + zero-socket in-process frame transport connecting the compiler
/// coordinator (`blaze-cli`) and [`run_in_process`] inside a single process.
///
/// Lock hierarchy invariant: `guest_link`, `slot_symbols`, and `parent_inbox` are NEVER nested.
pub struct InProcessBridge {
    promote_ring: ShmPromoteRing,
    promote_msg_id: AtomicU64,
    slot_symbols: Mutex<BTreeMap<u32, [u8; 32]>>,
    parent_inbox: Mutex<ParentInbox>,
    parent_wake: Condvar,
    guest_link: Mutex<GuestLink>,
    stop_requested: AtomicBool,
    runtime_error: Mutex<Option<String>>,
}

impl InProcessBridge {
    /// Creates a new zero-socket in-process bridge with an anonymous [`ShmPromoteRing`] sized to
    /// cover the full [`MOST_SLOTS`] slot range (`128 KiB` demand-paged pending bitset).
    pub fn new() -> Result<Arc<Self>, ShmRingError> {
        Self::with_ring_config(ShmRingConfig {
            req_capacity: 256,
            done_capacity: 256,
            slot_count: MOST_SLOTS,
        })
    }

    /// Creates a new zero-socket in-process bridge with an explicit [`ShmRingConfig`].
    pub fn with_ring_config(config: ShmRingConfig) -> Result<Arc<Self>, ShmRingError> {
        let promote_ring = ShmPromoteRing::create_anonymous(config)?;
        Ok(Arc::new(Self {
            promote_ring,
            promote_msg_id: AtomicU64::new(1),
            slot_symbols: Mutex::new(BTreeMap::new()),
            parent_inbox: Mutex::new(ParentInbox {
                bytes: VecDeque::new(),
                guest_closed: false,
            }),
            parent_wake: Condvar::new(),
            guest_link: Mutex::new(GuestLink {
                shared: None,
                pending_down: VecDeque::new(),
                parent_closed: false,
                guest_closed: false,
            }),
            stop_requested: AtomicBool::new(false),
            runtime_error: Mutex::new(None),
        }))
    }

    /// Borrows the live lock-free [`ShmPromoteRing`] shared between guest hot counters and the
    /// parent compiler coordinator.
    #[inline]
    #[must_use]
    pub fn promote_ring(&self) -> &ShmPromoteRing {
        &self.promote_ring
    }

    /// Records `wire_slot -> symbol` before enqueuing a [`PromoteReq`] into [`Self::promote_ring`].
    pub(crate) fn record_slot_symbol(&self, wire_slot: u32, symbol: [u8; 32]) {
        if let Ok(mut map) = self.slot_symbols.lock() {
            map.insert(wire_slot, symbol);
        }
    }

    /// Looks up the full 32-byte symbol previously recorded for `wire_slot`.
    #[must_use]
    pub fn slot_symbol(&self, wire_slot: u32) -> Option<[u8; 32]> {
        self.slot_symbols.lock().ok().and_then(|map| map.get(&wire_slot).copied())
    }

    /// Sends downbound wire frames from the parent coordinator directly to the in-process guest
    /// control thread (zero sockets, zero kernel copies). Returns `false` if the guest closed.
    pub fn send_to_guest(&self, bytes: &[u8]) -> bool {
        if bytes.is_empty() {
            return true;
        }
        let chunk = Box::<[u8]>::from(bytes);
        let Ok(mut link) = self.guest_link.lock() else {
            return false;
        };
        if link.guest_closed {
            return false;
        }
        if let Some(shared) = link.shared.as_ref() {
            shared.send(Queued::Frame(chunk));
        } else {
            link.pending_down.push_back(chunk);
        }
        true
    }

    /// Marks the parent end closed and requests the in-process guest control thread to stop.
    pub fn request_stop(&self) {
        self.stop_requested.store(true, Ordering::Release);
        if let Ok(mut link) = self.guest_link.lock() {
            link.parent_closed = true;
            if let Some(shared) = link.shared.as_ref() {
                shared.stop();
            }
        }
    }

    /// Returns whether the guest side has unread bytes, queued [`ShmPromoteRing`] requests, or has
    /// closed (so a caller should call [`Self::recv_into`] without blocking).
    #[must_use]
    pub fn has_parent_readable(&self) -> bool {
        if self.promote_ring.has_ready_request() {
            return true;
        }
        match self.parent_inbox.lock() {
            Ok(inbox) => !inbox.bytes.is_empty() || inbox.guest_closed,
            Err(_) => true,
        }
    }

    /// Returns any fatal runtime diagnostic captured by the in-process control thread.
    #[must_use]
    pub fn take_runtime_error(&self) -> Option<String> {
        self.runtime_error.lock().ok().and_then(|mut slot| slot.take())
    }

    /// Drains any pending [`PromoteReq`] entries from [`Self::promote_ring`] and appends their
    /// in-memory `TierUpUp::Request` frames directly into `out`, returning the number of bytes
    /// appended. On encoding failure, roll back this batch, record the fault and stop the guest.
    fn drain_promote_reqs_into(&self, out: &mut impl blaze_launch::sink::Bytes) -> Option<usize> {
        let mut popped: [Option<PromoteReq>; 32] = [None; 32];
        let mut count = 0usize;
        for dest in &mut popped {
            let Some(req) = self.promote_ring.try_pop_request() else {
                break;
            };
            *dest = Some(req);
            count += 1;
        }
        if count == 0 {
            return Some(0);
        }
        // Look up full 32-byte symbols under `slot_symbols` (never nested with `parent_inbox`).
        let mut resolved: [Option<(u32, [u8; 32])>; 32] = [None; 32];
        if let Ok(map) = self.slot_symbols.lock() {
            for (dest, req) in resolved.iter_mut().zip(popped.iter().flatten()) {
                *dest = map.get(&req.slot_idx).map(|&sym| (req.slot_idx, sym));
            }
        }
        let before = out.as_mut_slice().len();
        for entry in resolved.iter().take(count) {
            let Some((slot_idx, sym)) = *entry else {
                continue;
            };
            let msg_id = self.promote_msg_id.fetch_add(1, Ordering::Relaxed);
            let req_msg = TierUpUp::Request(TierUpRequest {
                slot: Slot(slot_idx),
                symbol: WireSymbol(sym),
            });
            if let Err(why) = req_msg.encode_into(msg_id, out) {
                out.truncate(before);
                self.record_runtime_error(format!("encoding tier-up request for slot {slot_idx} failed: {why:?}"));
                self.request_stop();
                return None;
            }
        }
        Some(out.as_mut_slice().len() - before)
    }

    /// Waits up to `timeout` until guest bytes, a [`ShmPromoteRing`] hot-promotion request, or
    /// guest close is observed, then appends all available bytes into `into`.
    pub fn recv_into<A: Allocator>(
        &self,
        into: &mut OwnVec<u8, A>,
        timeout: Duration,
    ) -> InProcessRecv {
        self.recv_into_sink(into, timeout)
    }

    fn recv_into_sink(&self, into: &mut impl blaze_launch::sink::Bytes, timeout: Duration) -> InProcessRecv {
        let Some(promoted_bytes) = self.drain_promote_reqs_into(into) else { return InProcessRecv::Closed };
        if promoted_bytes > 0 {
            // Also sweep any immediately queued inbox bytes so a single turn sees both.
            if let Ok(mut inbox) = self.parent_inbox.lock() {
                let extra = drain_deque_into(&mut inbox.bytes, into);
                return InProcessRecv::Bytes(promoted_bytes + extra);
            }
            return InProcessRecv::Bytes(promoted_bytes);
        }

        let Ok(mut inbox) = self.parent_inbox.lock() else {
            return InProcessRecv::Closed;
        };
        if !inbox.bytes.is_empty() {
            let n = drain_deque_into(&mut inbox.bytes, into);
            return InProcessRecv::Bytes(n);
        }
        // Re-check `ShmPromoteRing` under `parent_inbox` BEFORE sleeping: `notify_parent_promote`
        // acquires and releases `parent_inbox` AFTER `try_enqueue_nonblocking`, preventing any
        // lost wakeup between the initial drain and entering `wait_timeout`.
        if self.promote_ring.has_ready_request() {
            drop(inbox);
            let Some(extra) = self.drain_promote_reqs_into(into) else { return InProcessRecv::Closed };
            if extra > 0 {
                return InProcessRecv::Bytes(extra);
            }
            return InProcessRecv::TimedOut;
        }
        if inbox.guest_closed {
            return InProcessRecv::Closed;
        }
        if timeout.is_zero() {
            return InProcessRecv::TimedOut;
        }
        let wait_res = self.parent_wake.wait_timeout(inbox, timeout);
        let Ok((mut inbox, _)) = wait_res else {
            return InProcessRecv::Closed;
        };
        let from_inbox = drain_deque_into(&mut inbox.bytes, into);
        let closed = inbox.guest_closed;
        drop(inbox);

        // Drain any `ShmPromoteRing` requests that triggered the wakeup (strict lock hierarchy).
        let Some(promoted_after) = self.drain_promote_reqs_into(into) else {
            return if from_inbox == 0 { InProcessRecv::Closed } else { InProcessRecv::Bytes(from_inbox) };
        };
        let total = from_inbox + promoted_after;
        if total > 0 {
            InProcessRecv::Bytes(total)
        } else if closed {
            InProcessRecv::Closed
        } else {
            InProcessRecv::TimedOut
        }
    }

    /// Waits up to `timeout` for guest readability (`has_parent_readable()`), returning `true`
    /// if guest bytes, a [`ShmPromoteRing`] request, or guest close is ready.
    #[must_use]
    pub fn wait_parent_readable(&self, timeout: Duration) -> bool {
        if self.has_parent_readable() {
            return true;
        }
        if timeout.is_zero() {
            return false;
        }
        let Ok(inbox) = self.parent_inbox.lock() else {
            return true;
        };
        // Re-check the head cell under `parent_inbox` so a `notify_parent_promote`
        // racing with lock acquisition can never be missed.
        if !inbox.bytes.is_empty() || inbox.guest_closed || self.promote_ring.has_ready_request() {
            return true;
        }
        let wait_res = self.parent_wake.wait_timeout(inbox, timeout);
        match wait_res {
            Ok((inbox, _)) => {
                !inbox.bytes.is_empty() || inbox.guest_closed || self.promote_ring.has_ready_request()
            }
            Err(_) => true,
        }
    }

    fn send_to_parent(&self, bytes: &[u8]) {
        if bytes.is_empty() {
            return;
        }
        if let Ok(mut inbox) = self.parent_inbox.lock() {
            inbox.bytes.extend(bytes.iter().copied());
            self.parent_wake.notify_all();
        }
    }

    fn notify_parent_promote(&self) {
        if let Ok(_inbox) = self.parent_inbox.lock() {
            self.parent_wake.notify_all();
        }
    }

    fn close_guest(&self) {
        if let Ok(mut link) = self.guest_link.lock() {
            link.guest_closed = true;
            link.shared = None;
            link.pending_down.clear();
        }
        if let Ok(mut inbox) = self.parent_inbox.lock() {
            inbox.guest_closed = true;
            self.parent_wake.notify_all();
        }
    }

    fn attach_guest_shared(&self, shared: Arc<Shared>) {
        if let Ok(mut link) = self.guest_link.lock() {
            while let Some(chunk) = link.pending_down.pop_front() {
                shared.send(Queued::Frame(chunk));
            }
            if link.parent_closed {
                shared.send(Queued::Closed("in-process parent closed channel".to_owned()));
            }
            if self.stop_requested.load(Ordering::Acquire) {
                shared.stop();
            }
            link.shared = Some(shared);
        }
    }

    fn record_runtime_error(&self, msg: String) {
        if let Ok(mut slot) = self.runtime_error.lock() {
            slot.get_or_insert(msg);
        }
    }
}

fn drain_deque_into(src: &mut VecDeque<u8>, dst: &mut impl blaze_launch::sink::Bytes) -> usize {
    let n = src.len();
    if n == 0 {
        return 0;
    }
    let (front, back) = src.as_slices();
    dst.extend_from_slice(front);
    dst.extend_from_slice(back);
    src.clear();
    n
}

struct GuestCloseGuard<'a> {
    bridge: &'a InProcessBridge,
}

impl Drop for GuestCloseGuard<'_> {
    fn drop(&mut self) {
        self.bridge.close_guest();
    }
}

/// Builds process-lifetime `(argc, argv)` from explicit guest arguments (avoiding host `blaze`
/// CLI `argv` leakage into `Handed::CMain` guest programs).
pub(super) fn build_guest_args(guest_args: &[&str]) -> Result<(c_int, *const *const c_char), RunModeError> {
    let argc = c_int::try_from(guest_args.len())
        .map_err(|_| RunModeError::BootImage { why: "guest argument count exceeds C int" })?;
    // No process-lifetime allocation until even the last argument is valid.
    if guest_args.iter().any(|arg| arg.as_bytes().contains(&0)) {
        return Err(RunModeError::BootImage { why: "guest argument contains a NUL byte" });
    }
    let alloc = super::PROCESS_ALLOC.handle();
    let mut args = guard(with alloc = alloc { cap::Vec::with_capacity(guest_args.len() + 1) }, alloc);
    for arg in guest_args {
        let cstr = CString::new(arg.as_bytes())
            .map_err(|_| RunModeError::BootImage { why: "guest argument contains a NUL byte" })?;
        with alloc = alloc { args.get_mut().0.push(cstr.into_raw().cast_const()); }
    }
    with alloc = alloc { args.get_mut().0.push(core::ptr::null()); }
    let (args, _) = args.dismiss();
    let (argv, _, _) = args.into_raw_parts();
    Ok((argc, argv.as_ptr().cast_const()))
}

/// Native initializers may have armed guest TLS before hosted setup fails.
/// Transfer the registration on every exit, including host unwinding.
#[cfg(unix)]
struct EntryAdoption(Option<crate::threads::AdoptedMain>);

#[cfg(unix)]
impl Drop for EntryAdoption {
    fn drop(&mut self) {
        if let Some(adopted) = self.0.take() {
            adopted.defer_until_thread_exit();
        }
    }
}

/// Runs a JIT program directly inside the current process with **zero Unix sockets** (`0`
/// `socketpair`, `0` `fork`, `0` `execve`, `0` `read_socket` thread).
///
/// - Maps `NativeMemory` and optional warm `BZEX01` boot image directly via `CodePatchBatch`.
/// - Runs `control_in_process` over [`InProcessBridge`] + lock-free [`ShmPromoteRing`].
/// - Executes guest `entry` on a dedicated 64 MiB thread and joins it through TLS destruction
///   before flushing final call counts to `bridge` and stopping `control_in_process`. Returns
///   `Ok(status)` (or `Err(RunModeError::Unwound)` on uncaught guest panic).
#[expect(clippy::too_many_arguments, reason = "in-process JIT runtime entry edge: each argument one handle or boot parameter")]
pub fn run_in_process<S, B, F, O, T>(
    bridge: &InProcessBridge,
    source: &S,
    entry: CodeSymbol,
    native: Option<NativeStart>,
    boot_image: Option<(&[u8], Option<&[u8]>)>,
    guest_args: &[&str],
    handed: InProcessHanded<F>,
    bind: B,
    alloc: blaze_own::SharedAlloc<'static>,
) -> Result<i32, RunModeError>
where
    S: RecordSource + RecordFiles + Sync,
    B: Bind + Send,
    F: FnOnce() -> Result<(O, T), &'static str> + Send,
{
    if cfg!(not(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
        all(target_os = "windows", any(target_arch = "x86_64", target_arch = "aarch64")),
    ))) {
        return Err(RunModeError::NotBuilt {
            what: "in-process run mode on this target (supported: macOS arm64, Linux x86_64/arm64, Windows x86_64/arm64)",
        });
    }
    let _close_guard = GuestCloseGuard { bridge };

    #[cfg(all(windows, target_arch = "aarch64"))]
    let test = match &handed {
        InProcessHanded::WindowsTest { personality, unit } => {
            if native.is_some() || boot_image.is_some() || *personality == entry {
                return Err(RunModeError::NotBuilt { what: "Windows tests need distinct entry and personality slots and no native or boot image" });
            }
            Some((*personality, *unit))
        }
        InProcessHanded::Unit | InProcessHanded::CMain | InProcessHanded::Hosted(_) => None,
    };
    let (argc, argv) = match &handed {
        InProcessHanded::CMain => build_guest_args(guest_args)?,
        #[cfg(all(windows, target_arch = "aarch64"))]
        InProcessHanded::WindowsTest { .. } => build_guest_args(guest_args)?,
        InProcessHanded::Unit | InProcessHanded::Hosted(_) => {
            if cfg!(any(target_os = "linux", target_os = "macos")) {
                build_guest_args(guest_args)?
            } else {
                (0, core::ptr::null())
            }
        }
    };

    // The control thread installs the same process-lifetime argv for Darwin's accessors.
    #[cfg(target_os = "macos")]
    let darwin_args = (argc, argv.expose_provenance());

    crate::table::register_exit_quiesce();

    let eager_native = matches!(native, Some(NativeStart::Eager(_)));
    let open_ask: crate::sys::Handoff<Option<RecordId>> = crate::sys::Handoff::new();
    let open_ans: crate::sys::Handoff<Result<crate::native_lib::DlNatives, RunModeError>> =
        crate::sys::Handoff::new();
    let ready: crate::sys::Handoff<Ready> = crate::sys::Handoff::new();
    let open_bridge = eager_native.then_some((&open_ask, &open_ans));

    // A stop request or control failure can precede the guest's last frame. Keep its
    // entries until the scope has joined both threads, including guest TLS destruction.
    let registry = personality::run_registry(alloc)?;
    thread::scope(|scope| {
        let control = thread::Builder::new()
            .name("blaze-run-inproc-control".to_owned())
            .spawn_scoped(scope, || {
                control_in_process(
                    &registry,
                    bridge,
                    source,
                    entry,
                    native,
                    boot_image,
                    bind,
                    #[cfg(target_os = "macos")]
                    darwin_args,
                    #[cfg(all(windows, target_arch = "aarch64"))]
                    test,
                    alloc,
                    open_bridge,
                    &ready,
                );
            });
        let Ok(control) = control else {
            return Err(RunModeError::Thread { what: "in-process control" });
        };

        if eager_native {
            if let Some(record) = open_ask.take() {
                open_ans.put(crate::native_lib::DlNatives::open_record(source.folder(), record));
            }
        }

        let (thunk, shared, loaded) = ready.take()?;

        struct SendEntry<F> {
            handed: InProcessHanded<F>,
            argv: *const *const c_char,
        }
        // SAFETY: the only construction below transfers F: Send and either a null
        // sentinel for native setup or build_guest_args' retained array and strings.
        // The spawning thread never accesses them again. Darwin publishes the
        // same addresses to guest accessors before entry.
        unsafe impl<F: Send> Send for SendEntry<F> {}

        let shared_ref = &shared;
        #[cfg(unix)]
        let entry_registry = std::sync::Arc::clone(&registry);
        let run_entry = move |entry_args: SendEntry<F>| -> Result<EntryExit, RunModeError> {
            let adopted = match crate::threads::adopt_scoped(shared_ref) {
                Ok(adopted) => adopted,
                Err(_) => {
                    return Err(RunModeError::Thread {
                        what: "in-process entry (thread adoption failed)",
                    });
                }
            };
            // Transfer adoption while the exit guard is still armed, including on setup errors.
            let _exit_quiesce = shared_ref.arm_exit_quiesce();
            #[cfg(unix)]
            let _adoption = EntryAdoption(Some(adopted.with_run(entry_registry)));
            #[cfg(not(unix))]
            let _adoption = adopted;
            if let Some(loaded) = loaded {
                crate::native_lib::run_inits_with(loaded, argc, entry_args.argv)?;
            }

            let mut host_owner: Option<O> = None;
            let mut host_table: Option<T> = None;
            let resolved_handed = match entry_args.handed {
                InProcessHanded::Unit => Handed::Unit,
                InProcessHanded::CMain => Handed::CMain,
                #[cfg(all(windows, target_arch = "aarch64"))]
                InProcessHanded::WindowsTest { .. } => Handed::CMain,
                InProcessHanded::Hosted(make) => {
                    let (owner, table) = make().map_err(|what| RunModeError::Thread { what })?;
                    host_owner = Some(owner);
                    let table_ref = host_table.insert(table);
                    // SAFETY: the trusted Hosted factory supplies the matching bstd
                    // table and stable host. Both locals remain in place through
                    // call_entry_with. bstd's guest::Entered clears the thread's Run
                    // on return or unwind, before either local is dropped.
                    let at = unsafe { HostTableAt::new(core::ptr::NonNull::from(table_ref).cast()) };
                    Handed::Hosted(at)
                }
            };

            // Join guest descendants and release guest std's Windows FLS key.
            // Keep adoption, the host table and lazy dispatch live through
            // the last thread destructor and synchronous exit callback.
            #[cfg(all(windows, target_arch = "aarch64"))]
            let exit = super::thread_locals::windows::with_exit_callbacks(shared_ref, || {
                if test.is_some() {
                    // SAFETY: for tests control sends Ready only after the SEH
                    // wrapper has been registered. The guest argv remains live.
                    return Ok(unsafe { super::arm64_seh::call_test(thunk, argc, entry_args.argv) });
                }
                call_entry_with(thunk, resolved_handed, argc, entry_args.argv)
            });
            #[cfg(not(all(windows, target_arch = "aarch64")))]
            let exit = call_entry_with(thunk, resolved_handed, argc, entry_args.argv);
            drop(host_table);
            drop(host_owner);

            exit
        };

        let entry_args = SendEntry { handed, argv };
        let outcome = run_entry_and_stop(&shared, move || run_entry(entry_args));
        if control.join().is_err() {
            return Err(RunModeError::Thread {
                what: "in-process control (panicked while stopping)",
            });
        }
        match outcome? {
            EntryExit::Returned(status) => Ok(status),
            EntryExit::Unwound => Err(RunModeError::Unwound),
        }
    })
}

/// Even on a large caller stack, a guest TLS destructor can make a first call after
/// entry returns. Explicitly join the OS thread (including TLS cleanup) while control
/// still serves stubs. Stop it on every outcome, including failure to spawn.
fn run_entry_and_stop(
    shared: &Shared,
    entry: impl FnOnce() -> Result<EntryExit, RunModeError> + Send,
) -> Result<EntryExit, RunModeError> {
    #[cfg(all(windows, target_arch = "aarch64"))]
    use super::thread_locals::windows::run;
    #[cfg(not(all(windows, target_arch = "aarch64")))]
    use self::entry_thread::run;
    let outcome = run(JIT_ENTRY_STACK_BYTES, entry)
        .map_err(|what| RunModeError::Thread { what })
        .flatten();
    if matches!(outcome, Ok(EntryExit::Returned(_))) {
        shared.flush_and_wait(Duration::from_millis(50));
    }
    shared.stop();
    outcome
}

fn fail_in_process_control(
    bridge: &InProcessBridge,
    shared: &Shared,
    waiting: &mut super::WaitRows,
    ready: &mut ReadyGuard<'_>,
    why: String,
) {
    if !waiting.is_empty() {
        // `Answer::Lost` causes waiting guest stubs to call `stub_wait::stop_said()` (`_exit(101)`)
        // immediately before the parent can print `bridge.take_runtime_error()`, so say `why` on
        // stderr first (Rule 3: never silently exit 101 without naming the failure).
        let mut line = crate::stub_wait::Line::new();
        line.text("blaze: ").text(&why).text("\n");
        line.say();
    }
    bridge.record_runtime_error(why);
    ready.send(Err(RunModeError::Thread {
        what: "in-process control (stopped before entry became ready)",
    }));
    waiting.lose_all(shared);
    shared.stop();
}

#[expect(clippy::too_many_arguments, reason = "zero-socket control loop receives handoffs, bridge, optional boot image, and eager native bridge")]
fn control_in_process<S: RecordSource + RecordFiles, B: Bind>(
    registry: &Arc<crate::unwind_reg::RunRegistry>,
    bridge: &InProcessBridge,
    source: &S,
    entry: CodeSymbol,
    native: Option<NativeStart>,
    boot_image: Option<(&[u8], Option<&[u8]>)>,
    bind: B,
    #[cfg(target_os = "macos")] darwin_args: (c_int, usize),
    #[cfg(all(windows, target_arch = "aarch64"))] test: Option<(CodeSymbol, bool)>,
    alloc: blaze_own::SharedAlloc<'static>,
    open_bridge: Option<(
        &crate::sys::Handoff<Option<RecordId>>,
        &crate::sys::Handoff<Result<crate::native_lib::DlNatives, RunModeError>>,
    )>,
    ready: &crate::sys::Handoff<Ready>,
) {
    let mut _exit_guard: Option<crate::table::ControlExitGuard> = None;
    let mut open_gate = EagerOpenGate { bridge: open_bridge };
    let mut ready = ReadyGuard::new(ready);

    let unwind = match registry.writer() {
        Ok(unwind) => unwind,
        Err(why) => return ready.send(Err(RunModeError::Unwinder(why))),
    };
    let queue = alloc;
    let alloc = alloc.local();
    #[cfg(target_os = "macos")]
    let bind = super::DarwinArgs { inner: bind, getters: None };
    let mut memory = match NativeMemory::new(bind, alloc, queue, unwind) {
        Ok(memory) => memory,
        Err(why) => return ready.send(Err(why)),
    };
    #[cfg(target_os = "macos")]
    if let Err(why) = memory.install_arg_getters(darwin_args.0, core::ptr::with_exposed_provenance(darwin_args.1)) {
        return ready.send(Err(why));
    }
    let shared = Arc::clone(&memory.shared);
    _exit_guard = Some(shared.enter_control_thread());
    bridge.attach_guest_shared(Arc::clone(&shared));

    let mut mode = RunMode::new(alloc);
    let mut acts = guard(cap::Vec::new(), alloc);
    let entry_symbol = entry;
    let entry = match mode.start(entry_symbol, &mut acts) {
        Ok(entry) => entry,
        Err(why) => return ready.send(Err(why)),
    };
    if let Some((image_path, image_digest)) = boot_image {
        acts.get_mut().0.clear();
        if let Err(why) = boot_image_rt::load_repeated_boot_image(
            source, image_path, image_digest, entry_symbol, &mut mode, &mut memory, |memory| {
                if let Some(start) = native {
                    open_native_for_boot_image(start, source, &mut open_gate, memory)?;
                }
                Ok(())
            },
        ) {
            return ready.send(Err(why));
        }
    } else {
        memory.begin_code_batch();
        for &act in acts.as_slice() {
            let Act::Stub { slot } = act else { continue };
            if let Err(why) = memory.stub(slot) {
                drop(memory.finish_code_batch());
                return ready.send(Err(why));
            }
        }
        if let Err(why) = memory.finish_code_batch() {
            return ready.send(Err(why));
        }
        acts.get_mut().0.clear();
    }

    let mut expect = match native {
        Some(NativeStart::Eager(_))
            if cfg!(not(any(target_os = "macos", target_os = "linux", target_os = "windows"))) =>
        {
            return ready.send(Err(RunModeError::NotBuilt {
                what: "a program's native library on this platform (NATIVE.md W5)",
            }));
        }
        Some(NativeStart::Eager(record)) => NativeExpect::Eager { record, since: now() },
        None => NativeExpect::None,
        Some(NativeStart::Lazy(record)) => {
            memory.lazy_native_pending = true;
            NativeExpect::Lazy { record }
        }
    };
    #[cfg(all(windows, target_arch = "aarch64"))]
    let wait_for_test_personality = test.is_some();
    #[cfg(not(all(windows, target_arch = "aarch64")))]
    let wait_for_test_personality = false;
    if !wait_for_test_personality && !matches!(expect, NativeExpect::Eager { .. }) {
        ready.send(Ok((memory.thunk(entry), Arc::clone(&shared), None)));
    }

    let tick = Duration::from_millis(u64::try_from(TICK_MS).unwrap_or(5));
    let mut waiting = super::WaitRows::default();
    loop {
        if shared.is_stopping() {
            return;
        }
        let event = match shared.wait_timeout(tick) {
            Some(ev) => ev,
            None => Queued::Frame(Box::default()),
        };
        if shared.is_stopping() {
            return;
        }
        let now = now();
        let told = match event {
            Queued::Need { slot, thread, row } => {
                waiting.push(SlotId(slot.0), thread, row);
                mode.on(Event::Tick(now), &mut acts)
                    .and_then(|()| mode.on(Event::Fired { thread, slot: SlotId(slot.0) }, &mut acts))
            }
            Queued::Frame(bytes) if bytes.is_empty() => mode.on(Event::Tick(now), &mut acts),
            Queued::Frame(bytes) => mode.on(Event::Frame(&bytes), &mut acts),
            Queued::Closed(_) => mode.on(Event::Closed, &mut acts),
            Queued::Thread(_) => {
                super::THREAD_EVENTS.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }
            Queued::Flush => {
                drop(mode.flush_exit_counters(&mut memory));
                if !mode.outbox().is_empty() {
                    bridge.send_to_parent(mode.outbox());
                    mode.sent();
                }
                shared.mark_flushed();
                continue;
            }
            Queued::Stop => return,
        };
        if let Err(why) = told {
            let mut msg = String::new();
            drop(write!(&mut msg, "in-process JIT runtime stopped: its code could not come: {why}"));
            fail_in_process_control(bridge, &shared, &mut waiting, &mut ready, msg);
            return;
        }
        mode.drain_cleared_promote_slots(|wire| bridge.promote_ring().clear_pending(wire.0));

        let mut next = 0;
        while let Some(&act) = acts.as_slice().get(next) {
            if shared.is_stopping() {
                return;
            }
            next += 1;
            let carried = match act {
                Act::Stub { slot } => memory.stub(slot),
                Act::Place { slot, record } => {
                    mode.place(slot, record, source, &mut memory, Plant::None, &mut acts)
                }
                Act::Promote { slot, record } => mode.promote(slot, record, source, &mut memory, Plant::None),
                Act::InstallOsr { slot, header, record } => {
                    mode.install_osr(slot, header, record, source, &mut memory)
                }
                Act::Statics => mode.place_statics(source, &mut memory),
                Act::ThreadLocals => mode.make_thread_locals(&mut memory),
                Act::Hook { slot, kind } => mode.hook(slot, kind, &mut memory),
                Act::HotPatch => mode.apply_hot_patch(source, &mut memory, Plant::None),
                Act::UpdateBlob => mode.apply_update_blob(&mut memory),
                Act::Wake { thread, slot } => {
                    if !waiting.wake(slot, thread, |row| shared.waiters.answer(row, Answer::Bound)) {
                        let mut msg = String::new();
                        drop(write!(
                            &mut msg,
                            "in-process run mode woke thread {} in slot {}, which waits there no more",
                            thread.0, slot.0
                        ));
                        fail_in_process_control(bridge, &shared, &mut waiting, &mut ready, msg);
                        return;
                    }
                    Ok(())
                }
                Act::Stop(Stop::Failed { slot, symbol, why }) => {
                    let mut msg = String::new();
                    match why {
                        Why::NotBuilt { .. } => {
                            drop(write!(
                                &mut msg,
                                "the program called function {symbol} (slot {}), which blaze cannot build yet: {}",
                                slot.0,
                                mode.parent_said()
                            ));
                        }
                        Why::Refused(_) | Why::Panicked | Why::Overran { .. } | Why::Unresolved { .. } => {
                            drop(write!(
                                &mut msg,
                                "the program called function {symbol} (slot {}), which has no code: {}",
                                slot.0,
                                WhyText(why)
                            ));
                        }
                    }
                    fail_in_process_control(bridge, &shared, &mut waiting, &mut ready, msg);
                    return;
                }
                Act::Stop(Stop::ParentGone { waiting: count }) => {
                    let mut msg = String::new();
                    drop(write!(
                        &mut msg,
                        "in-process JIT coordinator closed while {count} thread(s) waited for code"
                    ));
                    fail_in_process_control(bridge, &shared, &mut waiting, &mut ready, msg);
                    return;
                }
                Act::Native { record } => match core::mem::replace(&mut expect, NativeExpect::None) {
                    NativeExpect::Eager { record: named, .. } if named == record => {
                        match load_eager_native(record, &mut mode, &mut open_gate, &mut memory) {
                            Ok(loaded) => {
                                ready.send(Ok((
                                    memory.thunk(entry),
                                    Arc::clone(&shared),
                                    Some(loaded),
                                )));
                                Ok(())
                            }
                            Err(why) => return ready.send(Err(why)),
                        }
                    }
                    NativeExpect::Lazy { record: named } if named == record => {
                        load_lazy_native(&mut mode, source, &mut memory)
                            .and_then(|loaded| shared.publish_lazy_inits(loaded).map_err(RunModeError::Native))
                    }
                    NativeExpect::None | NativeExpect::Eager { .. } | NativeExpect::Lazy { .. } => {
                        let mut msg = String::new();
                        drop(write!(
                            &mut msg,
                            "in-process parent sent unexpected native library {record:?}"
                        ));
                        fail_in_process_control(bridge, &shared, &mut waiting, &mut ready, msg);
                        return;
                    }
                },
            };
            if let Err(why) = carried {
                let mut msg = String::new();
                drop(write!(
                    &mut msg,
                    "in-process JIT runtime stopped: its code could not come: {why}"
                ));
                fail_in_process_control(bridge, &shared, &mut waiting, &mut ready, msg);
                return;
            }
            if matches!(act, Act::Promote { .. } | Act::HotPatch) {
                mode.drain_cleared_promote_slots(|wire| bridge.promote_ring().clear_pending(wire.0));
            }
        }

        // A test cannot start until its private SEH catch frame is registered.
        // The parent sends the personality declaration as startup data, before
        // waiting for an entry Need. Reject a different or unversioned guest.
        #[cfg(all(windows, target_arch = "aarch64"))]
        if ready.ready.is_some() && let Some((expected, unit)) = test
            && let Some(slot) = mode.personality
        {
            if !mode.rust_arm64_seh || mode.symbol(slot) != expected {
                return ready.send(Err(RunModeError::NotBuilt { what: "Windows test personality does not match Rust ARM64 SEH v1" }));
            }
            let cookie = memory.thunk(slot);
            match super::arm64_seh::test_entry(&mut memory, entry, cookie, unit, alloc) {
                Ok(wrapper) => ready.send(Ok((wrapper, Arc::clone(&shared), None))),
                Err(why) => return ready.send(Err(why)),
            }
        }

        if let Err(why) = expect.check_ready(now, mode.closed) {
            return ready.send(Err(why));
        }
        if wait_for_test_personality && ready.ready.is_some() && mode.closed {
            return ready.send(Err(RunModeError::NotBuilt { what: "Windows test channel closed before its personality" }));
        }
        acts.get_mut().0.clear();
        if shared.is_stopping() {
            return;
        }
        // Push hot-function promotion requests lock-free into `ShmPromoteRing` (zero socket I/O).
        mode.drain_cleared_promote_slots(|wire| bridge.promote_ring().clear_pending(wire.0));
        match mode.poll_hot_counters_into_ring(&mut memory, bridge.promote_ring(), |wire_slot, sym| {
            bridge.record_slot_symbol(wire_slot.0, sym.0);
        }) {
            Ok(queued) if queued > 0 => bridge.notify_parent_promote(),
            Ok(_) => {}
            Err(why) => {
                let mut msg = String::new();
                drop(write!(&mut msg, "in-process tier-up counter poll failed: {why}"));
                fail_in_process_control(bridge, &shared, &mut waiting, &mut ready, msg);
                return;
            }
        }
        if !mode.outbox().is_empty() {
            bridge.send_to_parent(mode.outbox());
            mode.sent();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shm_jit_ring::PromoteKind;

    #[cfg(not(blaze_check))]
    #[test]
    fn invalid_last_guest_arg_aborts_before_handoff() {
        assert!(blaze_alloc_count::installed());
        let result = blaze_alloc_count::assert_at_most(0, "invalid guest arguments", || {
            build_guest_args(&["guest", "first", "bad\0last"])
        });
        assert!(matches!(
            result,
            Err(RunModeError::BootImage { why: "guest argument contains a NUL byte" })
        ));
    }

    #[cfg(all(unix, not(blaze_check)))]
    #[test]
    fn hosted_setup_error_defers_mutator_end_until_tls_cleanup() {
        use crate::table::Told;
        crate::stub_wait::tests::direct();
        let heap = blaze_own::testing::heap();
        let waiters = crate::stub_wait::Waiters::reserve(core::num::NonZeroU32::MIN).expect("reserve");
        let shared = Arc::new(Shared::new(0, 0, 0, 0, 0..0, waiters, heap.shared()));
        let thread = entry_thread::run(JIT_ENTRY_STACK_BYTES, || {
            let setup = || -> Result<(), &'static str> {
                let adopted = crate::threads::adopt_scoped(&shared).expect("adopt");
                let _adoption = EntryAdoption(Some(adopted));
                Err("host setup failed")
            };
            assert_eq!(setup(), Err("host setup failed"));
            let Some(Queued::Thread(Told::Began { thread, .. })) = shared.wait_timeout(Duration::from_millis(1)) else {
                panic!("missing guest adoption");
            };
            assert!(shared.wait_timeout(Duration::from_millis(1)).is_none(), "mutator ended before guest TLS teardown");
            thread
        }).expect("joined guest");
        assert!(matches!(shared.wait_timeout(Duration::from_millis(1)), Some(Queued::Thread(Told::Ended { thread: id })) if id == thread));
    }

    #[cfg(not(blaze_check))]
    #[test]
    fn in_process_serves_tls_first_call_before_stop() {
        use blaze_core::wait::{Clock, Deadline, Monotonic};
        use core::cell::OnceCell;
        use core::num::NonZeroU32;

        const BOUND: Duration = Duration::from_secs(2);
        struct FirstCall {
            shared: Arc<Shared>,
            bound: Arc<AtomicBool>,
        }
        impl Drop for FirstCall {
            fn drop(&mut self) {
                let shared = &self.shared;
                let clock = Monotonic::new();
                let row = shared.waiters.claim(64, 0).expect("one free row");
                shared.ring();
                if shared.waiters.wait(row, Deadline::after(clock.now(), BOUND), &clock) == Ok(Answer::Bound) {
                    shared.waiters.release(row);
                    self.bound.store(true, Ordering::Release);
                }
            }
        }
        std::thread_local! {
            static LAST_CALL: OnceCell<FirstCall> = const { OnceCell::new() };
        }

        crate::stub_wait::tests::direct();
        let heap = blaze_own::testing::heap();
        for exit in [EntryExit::Returned(7), EntryExit::Unwound] {
            let waiters = crate::stub_wait::Waiters::reserve(NonZeroU32::new(2).expect("two rows")).expect("reserve");
            let shared = Arc::new(Shared::new(0, 0, 0, 0, 0..0, waiters, heap.shared()));
            let bound = Arc::new(AtomicBool::new(false));
            thread::scope(|scope| {
                let control = scope.spawn(|| {
                    let Some(Queued::Need { slot: Slot(64), row, .. }) = shared.wait_timeout(BOUND) else {
                        panic!("expected a TLS first call before shutdown");
                    };
                    assert!(!shared.is_stopping());
                    shared.waiters.answer(row, Answer::Bound);
                    if matches!(exit, EntryExit::Returned(_)) {
                        assert!(matches!(shared.wait_timeout(BOUND), Some(Queued::Flush)));
                        shared.mark_flushed();
                    }
                    assert!(matches!(shared.wait_timeout(BOUND), Some(Queued::Stop)));
                });
                // Match the CLI runner, whose stack was large enough to skip the old spawn.
                let caller = thread::Builder::new()
                    .stack_size(JIT_ENTRY_STACK_BYTES)
                    .spawn_scoped(scope, || run_entry_and_stop(&shared, || {
                        let call = FirstCall { shared: Arc::clone(&shared), bound: Arc::clone(&bound) };
                        LAST_CALL.with(|cell| assert!(cell.set(call).is_ok()));
                        Ok(exit)
                    }))
                    .expect("large caller");
                let outcome = caller.join().expect("caller");
                control.join().expect("control served the destructor");
                assert!(bound.load(Ordering::Acquire), "destructor received its code");
                assert_eq!(outcome.expect("entry"), exit);
            });
        }
    }

    #[test]
    fn in_process_bridge_delivers_promote_ring_requests_with_zero_sockets() {
        let bridge = InProcessBridge::with_ring_config(ShmRingConfig {
            req_capacity: 8,
            done_capacity: 8,
            slot_count: 64,
        })
        .expect("bridge");

        let sym = [0xABu8; 32];
        let mut item_key = [0u8; 16];
        item_key.copy_from_slice(&sym[..16]);
        bridge.record_slot_symbol(7, sym);
        assert_eq!(
            bridge.promote_ring().try_enqueue_nonblocking(PromoteReq {
                slot_idx: 7,
                item_key,
                priority_hits: 64,
                kind: PromoteKind::HotCall,
            }),
            crate::EnqueueStatus::Queued
        );
        bridge.notify_parent_promote();
        assert!(bridge.has_parent_readable());

        let alloc = blaze_own::testing::heap().alloc();
        let mut inbox = guard(cap::Vec::new(), alloc);
        let recv = bridge.recv_into_sink(&mut (&mut inbox.get_mut().0, alloc), Duration::from_millis(50));
        assert!(matches!(recv, InProcessRecv::Bytes(n) if n > 0));
        let (item, consumed) = blaze_launch::wire::split(inbox.as_slice())
            .expect("valid frame")
            .expect("whole frame");
        assert_eq!(consumed, inbox.as_slice().len());
        let (_, up) = TierUpUp::decode(item).expect("decode TierUpUp");
        assert_eq!(
            up,
            TierUpUp::Request(TierUpRequest { slot: Slot(7), symbol: WireSymbol(sym) })
        );
        assert_eq!(bridge.promote_ring().stats().req_popped_total, 1);
    }

    #[test]
    fn in_process_bridge_closes_cleanly_and_wakes_parent() {
        let bridge = InProcessBridge::with_ring_config(ShmRingConfig {
            req_capacity: 4,
            done_capacity: 4,
            slot_count: 16,
        })
        .expect("bridge");

        let alloc = blaze_own::testing::heap().alloc();
        let mut inbox = guard(cap::Vec::new(), alloc);
        assert_eq!(bridge.recv_into_sink(&mut (&mut inbox.get_mut().0, alloc), Duration::ZERO), InProcessRecv::TimedOut);

        bridge.close_guest();
        assert!(!bridge.send_to_guest(b"after-close"));
        assert_eq!(bridge.recv_into_sink(&mut (&mut inbox.get_mut().0, alloc), Duration::from_millis(50)), InProcessRecv::Closed);
    }

    #[test]
    fn in_process_bridge_repeated_parent_inbox_locks_and_runtime_error() {
        let bridge = InProcessBridge::with_ring_config(ShmRingConfig {
            req_capacity: 4,
            done_capacity: 4,
            slot_count: 16,
        })
        .expect("bridge");

        assert!(!bridge.has_parent_readable());
        assert!(!bridge.wait_parent_readable(Duration::ZERO));
        assert!(!bridge.has_parent_readable());

        bridge.send_to_parent(b"ping");
        assert!(bridge.has_parent_readable());
        assert!(bridge.wait_parent_readable(Duration::from_millis(10)));

        let alloc = blaze_own::testing::heap().alloc();
        let mut inbox = guard(cap::Vec::new(), alloc);
        assert_eq!(bridge.recv_into_sink(&mut (&mut inbox.get_mut().0, alloc), Duration::from_millis(10)), InProcessRecv::Bytes(4));
        assert_eq!(inbox.as_slice(), b"ping");
        assert!(!bridge.has_parent_readable());

        bridge.record_runtime_error("adrp out of reach".to_owned());
        assert_eq!(bridge.take_runtime_error().as_deref(), Some("adrp out of reach"));
        assert_eq!(bridge.take_runtime_error(), None);
    }

    #[cfg(not(blaze_check))]
    #[test]
    fn in_process_teardown_serves_need_before_flush_completes() {
        use blaze_core::wait::{Clock as _, Deadline, Monotonic};

        crate::stub_wait::tests::direct();

        let shared = Arc::new(Shared::new(
            16,
            0,
            0,
            0,
            0..0,
            crate::stub_wait::Waiters::reserve(core::num::NonZeroU32::new(16).expect("non-zero"))
                .expect("waiters"),
            blaze_own::testing::heap().shared(),
        ));
        let control_shared = Arc::clone(&shared);
        let control = thread::spawn(move || {
            let mut saw_need_before_flush = false;
            loop {
                match control_shared.wait_timeout(Duration::from_millis(50)) {
                    Some(Queued::Need { slot, row, .. }) => {
                        assert_eq!(slot, blaze_launch::Slot(7));
                        saw_need_before_flush = true;
                        control_shared.waiters.answer(row, Answer::Bound);
                    }
                    Some(Queued::Flush) => {
                        control_shared.mark_flushed();
                        break;
                    }
                    Some(Queued::Stop) => break,
                    None | Some(Queued::Thread(_) | Queued::Frame(_) | Queued::Closed(_)) => {}
                }
            }
            saw_need_before_flush
        });

        let entry_shared = Arc::clone(&shared);
        thread::scope(|scope| {
            let entry = scope.spawn(move || {
                // Simulate a guest TLS destructor (`ender`) firing a `Need` before thread exit.
                let row = entry_shared.waiters.claim(7, 1).expect("claim waiter");
                entry_shared.ring();
                let clock = Monotonic::new();
                let deadline = Deadline::after(clock.now(), Duration::from_secs(1));
                let ans = entry_shared.waiters.wait(row, deadline, &clock).expect("bound answer");
                entry_shared.waiters.release(row);
                assert_eq!(ans, Answer::Bound);
            });
            entry.join().expect("entry join");
        });

        // Mirrors `run_in_process`: PGO counters flush strictly AFTER `entry_thread.join()`.
        shared.flush_and_wait(Duration::from_millis(200));
        shared.stop();
        assert!(control.join().expect("control join"));
    }
}
