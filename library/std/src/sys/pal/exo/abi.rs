//! C-compatible 3-gate Exokernel runtime ABI types, constants, and deterministic helpers.
//!
//! This module is pure `core` so the exact same `#[repr(C)]` layout is shared across
//! `target_os = "exo"` PAL bindings and host-side [`crate::os::exo`] bridges on Unix/macOS/Linux.

#![forbid(unsafe_op_in_unsafe_fn)]

use core::ffi::c_void;

/// Current Exokernel ABI version.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_ABI_VERSION: u32 = 1;

// ---- Wait flags for `ExoHostTable::enter` ----

/// Poll completions without blocking.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_ENTER_POLL: u32 = 0;
/// Wait until at least `min_cq` completions arrive or `deadline_ms` elapses.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_ENTER_WAIT: u32 = 1;
/// Yield the current turn cooperatively to the host scheduler.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_ENTER_YIELD: u32 = 2;

// ---- Persist modes for `ExoHostTable::exit` ----

/// Exit without persisting state.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_PERSIST_NONE: u32 = 0;
/// Exit while retaining `State` memory across restart or handover.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_PERSIST_STATE: u32 = 1;

// ---- Memory operations for `ExoHostTable::mem` ----

/// Allocate a memory region in the requested class.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_ALLOC: u32 = 0;
/// Resize an existing memory region.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_RESIZE: u32 = 1;
/// Free a memory region by capability handle.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_FREE: u32 = 2;
/// Provide residency or prefetch hints for a memory region.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_ADVISE: u32 = 3;
/// Freeze a mutable region into an immutable content-addressed blob.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_FREEZE: u32 = 4;
/// Map an existing immutable content-addressed blob read-only.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_MAP_CAS: u32 = 5;
/// Create a copy-on-write snapshot capability of a memory region.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_CLONE_COW: u32 = 6;

// ---- Memory classes for `ExoHostTable::mem` ----

/// Sticky working RAM (preserved across reload and migration).
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_STATE: u32 = 0;
/// Elastic reclaimable cache memory.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_CACHE: u32 = 1;
/// Immutable content-addressed memory blob.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_MEM_CAS: u32 = 2;

// ---- Submission Queue opcodes ----

/// Send a message or byte payload over a capability handle.
#[stable(feature = "rust1", since = "1.0.0")]
pub const EXO_OP_SEND: u16 = 7;

/// 3-gate Exokernel hostcall vtable (24 bytes on 64-bit targets).
#[stable(feature = "rust1", since = "1.0.0")]
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ExoHostTable {
    /// Flush submitted SQEs, harvest CQEs, and refresh the turn-boundary [`ExoEnv`] header.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub enter: extern "C" fn(
        ctx: *mut c_void,
        sq_tail: u32,
        wait_flags: u32,
        min_cq: u32,
        deadline_ms: u64,
    ) -> i64,
    /// Allocate, resize, free, advise, freeze, map, or clone memory across explicit memory classes.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub mem: extern "C" fn(
        ctx: *mut c_void,
        op: u32,
        mem_class: u32,
        min_bytes: u64,
        pref_bytes: u64,
        max_bytes: u64,
        handle_or_hint: u64,
    ) -> i64,
    /// Terminate, hibernate, or hand over execution cleanly.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub exit: extern "C" fn(ctx: *mut c_void, code: i32, persist_mode: u32),
}

/// Submission Queue Entry (64 bytes).
#[stable(feature = "rust1", since = "1.0.0")]
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExoSqe {
    /// Operation code.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub op: u16,
    /// Operation-specific flags.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub flags: u16,
    /// Primary capability handle.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub cap: u32,
    /// Caller-supplied correlation tag echoed in [`ExoCqe::user_data`].
    #[stable(feature = "rust1", since = "1.0.0")]
    pub user_data: u64,
    /// Argument 0.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub arg0: u64,
    /// Argument 1.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub arg1: u64,
    /// Argument 2.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub arg2: u64,
    /// Argument 3.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub arg3: u64,
    /// Argument 4.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub arg4: u64,
    /// Argument 5.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub arg5: u64,
}

/// Completion Queue Entry (32 bytes).
#[stable(feature = "rust1", since = "1.0.0")]
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExoCqe {
    /// Correlation tag from the originating [`ExoSqe`].
    #[stable(feature = "rust1", since = "1.0.0")]
    pub user_data: u64,
    /// Completion event kind.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub kind: u16,
    /// Event-specific flags.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub flags: u16,
    /// Status code (`0` on success, negative error code on failure).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub status: i32,
    /// Result payload word 0.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub val0: u64,
    /// Result payload word 1.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub val1: u64,
}

/// Turn-boundary read-only Exokernel observation header (256 bytes on 64-bit targets).
#[stable(feature = "rust1", since = "1.0.0")]
#[repr(C)]
#[derive(Debug)]
pub struct ExoEnv {
    /// Opaque host context pointer passed as the first argument to [`ExoHostTable`] gates.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub host_ctx: *mut c_void,
    /// Coarse deterministic monotonic/wall timestamp in milliseconds, updated at turn boundaries.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub now_ms: u64,
    /// Monotonic fencing epoch for linearizable state ownership.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fencing_epoch: u64,
    /// Remaining execution fuel budget for the current turn.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fuel_remaining: u64,
    /// Capability handle identifying this instance.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub self_cap: u32,
    /// Capability handle identifying the parent instance (or `0` if root).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub parent_cap: u32,
    /// Local CPU pressure in basis points (`0..=10000`).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub cpu_pressure_bps: u32,
    /// Local memory pressure in basis points (`0..=10000`).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub mem_pressure_bps: u32,
    /// Requested cache reclaim target in bytes.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub mem_reclaim_req: u64,
    /// Total elastic cache bytes currently granted.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub cache_bytes_granted: u64,
    /// Published fuel price per million units.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub price_fuel_per_m: u64,
    /// Published memory price per GiB-second.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub price_mem_gb_sec: u64,
    /// Published network egress price per GiB.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub price_net_gb: u64,
    /// Interruptible discount / ratio in basis points.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub price_interruptible_bps: u64,
    /// Base pointer to the submission queue ring.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub sq_entries: *mut ExoSqe,
    /// Base pointer to the completion queue ring.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub cq_entries: *const ExoCqe,
    /// Host-maintained submission queue head index.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub sq_head: u32,
    /// Guest-maintained submission queue tail index.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub sq_tail: u32,
    /// Power-of-two minus one mask for indexing `sq_entries`.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub sq_mask: u32,
    /// Guest-maintained completion queue head index.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub cq_head: u32,
    /// Host-maintained completion queue tail index.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub cq_tail: u32,
    /// Power-of-two minus one mask for indexing `cq_entries`.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub cq_mask: u32,
    /// Base pointer returned by the most recent successful `mem` operation.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub last_mem_ptr: u64,
    /// Byte length returned by the most recent successful `mem` operation.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub last_mem_len: u64,
    /// Capability handle returned by the most recent successful `mem` operation.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub last_mem_cap: u32,
    /// Reserved padding (zero).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub reserved0: u32,
    /// 32-byte digest returned by the most recent `EXO_MEM_FREEZE` operation.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub last_cas_hash: [u8; 32],
    /// Base pointer to the host-provided message inbox buffer.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub inbox_ptr: *mut u8,
    /// Capacity of the message inbox buffer in bytes.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub inbox_cap: u32,
    /// Reserved padding (zero).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub reserved1: u32,
    /// Optional user-defined state pointer preserved across handover.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub user_state_ptr: u64,
    /// Capability handle of `user_state_ptr`.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub user_state_cap: u32,
    /// Reserved padding (zero).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub reserved2: u32,
    /// 256-bit cryptographic entropy seed populated by the host OS CSPRNG (or replay/DST seed).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub rng_seed: [u8; 32],
}

const _: () = {
    assert!(core::mem::size_of::<ExoSqe>() == 64);
    assert!(core::mem::size_of::<ExoCqe>() == 32);
    #[cfg(target_pointer_width = "64")]
    {
        assert!(core::mem::size_of::<ExoHostTable>() == 24);
        assert!(core::mem::size_of::<ExoEnv>() == 256);
    }
};

#[inline]
fn chacha20_qr(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(7);
}

/// Computes one 64-byte RFC 8439 ChaCha20 keystream block.
#[allow(dead_code)]
pub(crate) fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut init = [0u32; 16];
    init[0] = 0x6170_7865;
    init[1] = 0x3320_646e;
    init[2] = 0x7962_2d32;
    init[3] = 0x6b20_6574;
    let mut i = 0;
    while i < 8 {
        let o = i * 4;
        init[4 + i] = u32::from_le_bytes([key[o], key[o + 1], key[o + 2], key[o + 3]]);
        i += 1;
    }
    init[12] = counter;
    init[13] = u32::from_le_bytes([nonce[0], nonce[1], nonce[2], nonce[3]]);
    init[14] = u32::from_le_bytes([nonce[4], nonce[5], nonce[6], nonce[7]]);
    init[15] = u32::from_le_bytes([nonce[8], nonce[9], nonce[10], nonce[11]]);

    let mut x = init;
    let mut round = 0;
    while round < 10 {
        chacha20_qr(&mut x, 0, 4, 8, 12);
        chacha20_qr(&mut x, 1, 5, 9, 13);
        chacha20_qr(&mut x, 2, 6, 10, 14);
        chacha20_qr(&mut x, 3, 7, 11, 15);
        chacha20_qr(&mut x, 0, 5, 10, 15);
        chacha20_qr(&mut x, 1, 6, 11, 12);
        chacha20_qr(&mut x, 2, 7, 8, 13);
        chacha20_qr(&mut x, 3, 4, 9, 14);
        round += 1;
    }

    let mut out = [0u8; 64];
    let mut w = 0;
    while w < 16 {
        let v = x[w].wrapping_add(init[w]).to_le_bytes();
        let o = w * 4;
        out[o] = v[0];
        out[o + 1] = v[1];
        out[o + 2] = v[2];
        out[o + 3] = v[3];
        w += 1;
    }
    out
}

/// Cryptographically secure RFC 8439 ChaCha20 CSPRNG keyed by the host-provided
/// 256-bit `ExoEnv.rng_seed` (with `(self_cap, fencing_epoch)` domain-separated 96-bit nonce).
#[allow(dead_code)]
pub(crate) struct ChaCha20Rng {
    key: [u8; 32],
    nonce: [u8; 12],
    counter: u32,
    buf: [u8; 64],
    pos: usize,
}

#[allow(dead_code)]
impl ChaCha20Rng {
    pub(crate) const fn zeroed() -> Self {
        Self {
            key: [0u8; 32],
            nonce: [0u8; 12],
            counter: 1,
            buf: [0u8; 64],
            pos: 64,
        }
    }

    /// Initializes a ChaCha20 CSPRNG from `ExoEnv` fields.
    ///
    /// In production, the host populates `rng_seed` from its OS CSPRNG (e.g. `getentropy`),
    /// or from a recorded Flight-Recorder / DST seed during deterministic replay.
    /// If `rng_seed` is all-zero (e.g. a zero-initialized local fixture), derives a
    /// non-zero deterministic fallback key from `(self_cap, fencing_epoch, now_ms)`.
    pub(crate) fn from_env_fields(
        rng_seed: [u8; 32],
        self_cap: u32,
        fencing_epoch: u64,
        now_ms: u64,
    ) -> Self {
        let mut nonce = [0u8; 12];
        nonce[0..4].copy_from_slice(&self_cap.to_le_bytes());
        nonce[4..12].copy_from_slice(&fencing_epoch.to_le_bytes());

        let all_zero = {
            let mut acc = 0u8;
            let mut i = 0;
            while i < 32 {
                acc |= rng_seed[i];
                i += 1;
            }
            acc == 0
        };
        let key = if !all_zero {
            rng_seed
        } else {
            let mut raw = [0u8; 32];
            raw[0..4].copy_from_slice(&self_cap.to_le_bytes());
            raw[4..12].copy_from_slice(&fencing_epoch.to_le_bytes());
            raw[12..20].copy_from_slice(&now_ms.to_le_bytes());
            raw[20..32].copy_from_slice(b"exo-fallback");
            let blk = chacha20_block(&raw, 0, &nonce);
            let mut k = [0u8; 32];
            k.copy_from_slice(&blk[0..32]);
            k
        };
        Self {
            key,
            nonce,
            counter: 1,
            buf: [0u8; 64],
            pos: 64,
        }
    }

    fn refill(&mut self) {
        if self.counter == u32::MAX {
            // Rekey before 32-bit block counter wraps (after 256 GiB generated).
            let next = chacha20_block(&self.key, u32::MAX, &self.nonce);
            self.key.copy_from_slice(&next[0..32]);
            self.nonce.copy_from_slice(&next[32..44]);
            self.counter = 1;
        }
        self.buf = chacha20_block(&self.key, self.counter, &self.nonce);
        self.counter = self.counter.wrapping_add(1);
        self.pos = 0;
    }

    /// Fills `dest` with cryptographically strong ChaCha20 keystream bytes.
    pub(crate) fn fill_bytes(&mut self, mut dest: &mut [u8]) {
        while !dest.is_empty() {
            if self.pos >= 64 {
                self.refill();
            }
            let avail = 64 - self.pos;
            let take = if dest.len() < avail { dest.len() } else { avail };
            dest[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            dest = &mut dest[take..];
        }
    }
}

#[cfg(target_os = "exo")]
mod active {
    use core::ptr;
    use core::sync::atomic::{AtomicPtr, Ordering};

    use super::{EXO_ENTER_POLL, EXO_OP_SEND, ExoEnv, ExoHostTable, ExoSqe};

    static ACTIVE_ENV: AtomicPtr<ExoEnv> = AtomicPtr::new(ptr::null_mut());
    static ACTIVE_HOST: AtomicPtr<ExoHostTable> = AtomicPtr::new(ptr::null_mut());
    static STDIO_SINK: AtomicPtr<()> = AtomicPtr::new(ptr::null_mut());

    /// Callback signature for direct Exokernel stdio capture (`stream`: `1` = stdout, `2` = stderr).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub type ExoStdioSink = fn(stream: u32, data: &[u8]);

    /// Binds the active Exokernel environment header for the current guest.
    ///
    /// # Safety
    /// `env` must either be null or point to a valid [`ExoEnv`] that outlives all subsequent
    /// `std` calls until rebound or cleared.
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub unsafe fn set_active_env(env: *mut ExoEnv) {
        ACTIVE_ENV.store(env, Ordering::Release);
    }

    /// Returns the currently bound [`ExoEnv`] pointer, or null if unbound.
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn active_env() -> *mut ExoEnv {
        ACTIVE_ENV.load(Ordering::Acquire)
    }

    /// Binds the active Exokernel hostcall vtable for the current guest.
    ///
    /// # Safety
    /// `host` must either be null or point to a valid [`ExoHostTable`] that outlives all
    /// subsequent `std` calls until rebound or cleared.
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub unsafe fn set_active_host(host: *const ExoHostTable) {
        ACTIVE_HOST.store(host.cast_mut(), Ordering::Release);
    }

    /// Returns the currently bound [`ExoHostTable`] pointer, or null if unbound.
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn active_host() -> *const ExoHostTable {
        ACTIVE_HOST.load(Ordering::Acquire).cast_const()
    }

    /// Binds both the active [`ExoEnv`] header and [`ExoHostTable`] vtable.
    ///
    /// # Safety
    /// Both pointers must satisfy the requirements of [`set_active_env`] and [`set_active_host`].
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub unsafe fn set_active_runtime(env: *mut ExoEnv, host: *const ExoHostTable) {
        ACTIVE_HOST.store(host.cast_mut(), Ordering::Release);
        ACTIVE_ENV.store(env, Ordering::Release);
    }

    /// Installs or clears an optional direct stdio sink callback (`None` falls back to SQ `SEND`).
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn set_stdio_sink(sink: Option<ExoStdioSink>) {
        let ptr = match sink {
            Some(f) => (f as *const ()).cast_mut(),
            None => ptr::null_mut(),
        };
        STDIO_SINK.store(ptr, Ordering::Release);
    }

    /// Reads the deterministic millisecond clock from the active [`ExoEnv`], or `0` if unbound.
    #[inline]
    pub(crate) fn now_ms() -> u64 {
        let env = active_env();
        if env.is_null() {
            return 0;
        }
        // SAFETY: `set_active_env` requires `env` to remain valid while bound.
        unsafe { (*env).now_ms }
    }

    /// Reads `(rng_seed, self_cap, fencing_epoch, now_ms)` from the active [`ExoEnv`].
    #[inline]
    pub(crate) fn entropy_seed() -> ([u8; 32], u32, u64, u64) {
        let env = active_env();
        if env.is_null() {
            return ([0u8; 32], 0, 0, 0);
        }
        // SAFETY: `set_active_env` requires `env` to remain valid while bound.
        unsafe { ((*env).rng_seed, (*env).self_cap, (*env).fencing_epoch, (*env).now_ms) }
    }

    /// Invokes the Exokernel `enter` gate if both `env` and `host` are bound.
    #[inline]
    pub(crate) unsafe fn enter(
        sq_tail: u32,
        wait_flags: u32,
        min_cq: u32,
        deadline_ms: u64,
    ) -> i64 {
        let env = active_env();
        let host = active_host();
        if env.is_null() || host.is_null() {
            return -1;
        }
        // SAFETY: Both `env` and `host` were bound by the runtime entrypoint.
        unsafe { ((*host).enter)((*env).host_ctx, sq_tail, wait_flags, min_cq, deadline_ms) }
    }

    /// Invokes the Exokernel `mem` gate if both `env` and `host` are bound.
    #[inline]
    pub(crate) unsafe fn mem(
        op: u32,
        mem_class: u32,
        min_bytes: u64,
        pref_bytes: u64,
        max_bytes: u64,
        handle_or_hint: u64,
    ) -> i64 {
        let env = active_env();
        let host = active_host();
        if env.is_null() || host.is_null() {
            return -1;
        }
        // SAFETY: Both `env` and `host` were bound by the runtime entrypoint.
        unsafe {
            ((*host).mem)(
                (*env).host_ctx,
                op,
                mem_class,
                min_bytes,
                pref_bytes,
                max_bytes,
                handle_or_hint,
            )
        }
    }

    /// Invokes the Exokernel `exit` gate and never returns.
    pub(crate) fn exit(code: i32, persist_mode: u32) -> ! {
        let env = active_env();
        let host = active_host();
        if !env.is_null() && !host.is_null() {
            // SAFETY: Both `env` and `host` were bound by the runtime entrypoint.
            unsafe {
                ((*host).exit)((*env).host_ctx, code, persist_mode);
            }
        }
        core::intrinsics::abort_immediate();
    }

    /// Writes `data` to the host stdio stream (`1` = stdout, `2` = stderr) via the registered
    /// callback sink or an `EXO_OP_SEND` submission on capability `0`.
    pub(crate) fn write_stream(stream: u32, data: &[u8]) -> usize {
        if data.is_empty() {
            return 0;
        }
        let sink_ptr = STDIO_SINK.load(Ordering::Acquire);
        if !sink_ptr.is_null() {
            // SAFETY: `STDIO_SINK` only stores pointers cast from `ExoStdioSink`.
            let sink: ExoStdioSink = unsafe { core::mem::transmute(sink_ptr) };
            sink(stream, data);
            return data.len();
        }
        let env = active_env();
        let host = active_host();
        if env.is_null() || host.is_null() {
            return data.len();
        }
        // SAFETY: `env` and `host` are valid while bound; SQ ring indexing uses `sq_mask`.
        unsafe {
            let sq = (*env).sq_entries;
            if sq.is_null() {
                return data.len();
            }
            let tail = (*env).sq_tail;
            let mask = (*env).sq_mask;
            let slot = (tail & mask) as usize;
            ptr::write(
                sq.add(slot),
                ExoSqe {
                    op: EXO_OP_SEND,
                    flags: 0,
                    cap: 0,
                    user_data: 0,
                    arg0: data.as_ptr().expose_provenance() as u64,
                    arg1: data.len() as u64,
                    arg2: stream as u64,
                    arg3: 0,
                    arg4: 0,
                    arg5: 0,
                },
            );
            let next_tail = tail.wrapping_add(1);
            (*env).sq_tail = next_tail;
            let _ = enter(next_tail, EXO_ENTER_POLL, 0, 0);
        }
        data.len()
    }
}

#[cfg(target_os = "exo")]
#[stable(feature = "rust1", since = "1.0.0")]
pub use active::{
    ExoStdioSink, active_env, active_host, set_active_env, set_active_host, set_active_runtime,
    set_stdio_sink,
};

#[cfg(target_os = "exo")]
pub(crate) use active::{enter, entropy_tuple, exit, mem, now_ms, write_stream};
