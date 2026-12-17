//! Per-key kernel locks for compilers sharing a local CAS. Lock files stay in place so every
//! opener of a key contends on the same inode or Windows file.

use core::cell::RefCell;
use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};
use std::io;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use bstd::procs::CancelToken;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum FlightKind {
    CodeKey = 0,
    ScriptKey = 1,
    ProcMacroKey = 2,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FlightKey {
    pub kind: FlightKind,
    pub digest: [u8; 32],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<FlightKey>() == 33);

fn inflight_lock_rel_path(key: FlightKey) -> String {
    let kind = match key.kind {
        FlightKind::CodeKey => "code",
        FlightKind::ScriptKey => "script",
        FlightKind::ProcMacroKey => "proc-macro",
    };
    let digest = blaze_ids::ContentId(key.digest);
    let dir = blaze_paths::home::names::INFLIGHT;
    format!("{dir}/{:02x}/{kind}-{digest:x}.lock", key.digest[0])
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SingleFlightStats {
    pub single_flight_waited: u64,
    pub single_flight_saved_compiles: u64,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SingleFlightStats>() == 16);

static WAITED: AtomicU64 = AtomicU64::new(0);
static SAVED: AtomicU64 = AtomicU64::new(0);
static HANDOFF_TEMP: AtomicU64 = AtomicU64::new(0);
const HANDOFF_MAGIC: &[u8; 6] = b"BZSF01";

impl FlightKey {
    pub fn code(digest: [u8; 32]) -> Self {
        Self { kind: FlightKind::CodeKey, digest }
    }

    fn handoff_digest(self, payload: &[u8]) -> [u8; 32] {
        let mut hash = blaze_blake3::Hasher::new();
        hash.update(HANDOFF_MAGIC);
        hash.update(&[match self.kind {
            FlightKind::CodeKey => 0,
            FlightKind::ScriptKey => 1,
            FlightKind::ProcMacroKey => 2,
        }]);
        hash.update(&self.digest);
        hash.update(payload);
        hash.finalize()
    }
}

fn record_waited() {
    WAITED.fetch_add(1, Ordering::Relaxed);
}

fn record_saved_compile() {
    SAVED.fetch_add(1, Ordering::Relaxed);
}

pub fn snapshot_telemetry() -> SingleFlightStats {
    SingleFlightStats {
        single_flight_waited: WAITED.load(Ordering::Relaxed),
        single_flight_saved_compiles: SAVED.load(Ordering::Relaxed),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LockAttempt {
    Acquired,
    Contended,
}

#[derive(Debug)]
pub enum FlightError {
    Cancelled,
    WaitLimit { polls: u32 },
    Io { path: PathBuf, source: io::Error },
}

impl fmt::Display for FlightError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => out.write_str("single-flight request cancelled"),
            Self::WaitLimit { polls } => {
                write!(out, "single-flight wait limit after {polls} polls")
            }
            Self::Io { path, source } => {
                write!(out, "single-flight {}: {source}", path.display())
            }
        }
    }
}

impl core::error::Error for FlightError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::Cancelled | Self::WaitLimit { .. } => None,
        }
    }
}

pub trait FlightBackend {
    fn is_committed(&self, key: FlightKey) -> bool;
    /// Contention and errors leave ownership unchanged.
    fn try_lock_exclusive(&mut self, key: FlightKey) -> Result<LockAttempt, FlightError>;
    fn unlock(&mut self, key: FlightKey);
    fn now_ms(&self) -> u64;
    fn sleep_step(&mut self, ms: u64);
    fn is_cancelled(&self) -> bool;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SingleFlightPlant {
    None,
    SkipSingleFlightLock,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SingleFlightLimits {
    pub max_wait_ms: u64,
    pub poll_interval_ms: u64,
    /// Maximum number of retries after the initial lock attempt.
    pub max_polls: u32,
}

impl Default for SingleFlightLimits {
    fn default() -> Self {
        Self { max_wait_ms: 300_000, poll_interval_ms: 20, max_polls: 15_000 }
    }
}

#[must_use]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FlightDecision {
    CacheHit,
    SavedAfterWait,
    CompileAsLeader { waited: bool },
}

/// A leader inherits the backend's lock and must retain it until CAS publication completes.
/// Other outcomes leave no lock held.
pub fn negotiate_flight(
    backend: &mut impl FlightBackend,
    key: FlightKey,
    limits: SingleFlightLimits,
    plant: SingleFlightPlant,
) -> Result<FlightDecision, FlightError> {
    let mut flight = Negotiation::new(backend.now_ms(), limits);
    loop {
        match flight.step(backend, key, limits, plant)? {
            FlightStep::Done(decision) => return Ok(decision),
            FlightStep::Sleep(ms) => backend.sleep_step(ms),
        }
    }
}

struct Negotiation {
    deadline_ms: u64,
    polls: u32,
}

enum FlightStep {
    Done(FlightDecision),
    Sleep(u64),
}

impl Negotiation {
    fn new(now_ms: u64, limits: SingleFlightLimits) -> Self {
        Self { deadline_ms: now_ms.saturating_add(limits.max_wait_ms), polls: 0 }
    }

    fn step(
        &mut self,
        backend: &mut impl FlightBackend,
        key: FlightKey,
        limits: SingleFlightLimits,
        plant: SingleFlightPlant,
    ) -> Result<FlightStep, FlightError> {
        let waited = self.polls != 0;
        if backend.is_cancelled() {
            return Err(FlightError::Cancelled);
        }
        if waited && backend.now_ms() > self.deadline_ms {
            return Err(FlightError::WaitLimit { polls: self.polls });
        }
        let hit = if waited { FlightDecision::SavedAfterWait } else { FlightDecision::CacheHit };
        let committed = backend.is_committed(key);
        if backend.is_cancelled() {
            return Err(FlightError::Cancelled);
        }
        if committed {
            return Ok(FlightStep::Done(hit));
        }
        if plant == SingleFlightPlant::SkipSingleFlightLock {
            return Ok(FlightStep::Done(FlightDecision::CompileAsLeader { waited }));
        }
        if backend.try_lock_exclusive(key)? == LockAttempt::Acquired {
            if backend.is_cancelled() {
                backend.unlock(key);
                return Err(FlightError::Cancelled);
            }
            let committed = backend.is_committed(key);
            if backend.is_cancelled() {
                backend.unlock(key);
                return Err(FlightError::Cancelled);
            }
            if committed {
                backend.unlock(key);
                return Ok(FlightStep::Done(hit));
            }
            return Ok(FlightStep::Done(FlightDecision::CompileAsLeader { waited }));
        }
        let remaining = self.deadline_ms.saturating_sub(backend.now_ms());
        if self.polls == limits.max_polls || remaining == 0 {
            return Err(FlightError::WaitLimit { polls: self.polls });
        }
        self.polls += 1;
        Ok(FlightStep::Sleep(limits.poll_interval_ms.max(1).min(remaining)))
    }
}

#[derive(Debug)]
pub enum FlightRunError<E> {
    Flight(FlightError),
    Compile(E),
}

impl<E: fmt::Display> fmt::Display for FlightRunError<E> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Flight(error) => fmt::Display::fmt(error, out),
            Self::Compile(error) => fmt::Display::fmt(error, out),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for FlightRunError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Flight(error) => Some(error),
            Self::Compile(error) => Some(error),
        }
    }
}

pub struct OsSingleFlight {
    home_root: PathBuf,
    limits: SingleFlightLimits,
}

impl OsSingleFlight {
    pub fn new(home_root: PathBuf, limits: SingleFlightLimits) -> Self {
        Self { home_root, limits }
    }

    pub fn handoff_path(&self, key: FlightKey) -> PathBuf {
        self.home_root
            .join(blaze_paths::home::names::STORE)
            .join(inflight_lock_rel_path(key))
            .with_extension("bin")
    }

    pub fn store_handoff_bytes(&self, key: FlightKey, payload: &[u8]) -> io::Result<()> {
        let path = self.handoff_path(key);
        let parent = path.parent().ok_or_else(|| io::Error::from(io::ErrorKind::InvalidInput))?;
        std::fs::create_dir_all(parent)?;
        let mut options = std::fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
        let mut staging = None;
        for _ in 0..32 {
            let id = HANDOFF_TEMP.fetch_add(1, Ordering::Relaxed);
            let temp = parent.join(format!(".handoff-{}-{id}.tmp", std::process::id()));
            match options.open(&temp) {
                Ok(file) => {
                    staging = Some((temp, file));
                    break;
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }
        let (temp, mut file) = staging.ok_or_else(|| {
            io::Error::new(io::ErrorKind::AlreadyExists, "single-flight staging names occupied")
        })?;
        let written = file
            .write_all(HANDOFF_MAGIC)
            .and_then(|()| file.write_all(&key.handoff_digest(payload)))
            .and_then(|()| file.write_all(payload));
        drop(file);
        let published = written.and_then(|()| std::fs::rename(&temp, &path));
        published.map_err(|publish| match std::fs::remove_file(&temp) {
            Ok(()) => publish,
            Err(cleanup) if cleanup.kind() == io::ErrorKind::NotFound => publish,
            Err(cleanup) => io::Error::new(publish.kind(), format!(
                "publishing handoff failed ({publish}); removing {} also failed ({cleanup})", temp.display()
            )),
        })
    }

    pub fn load_handoff_bytes(
        &self,
        key: FlightKey,
    ) -> io::Result<Option<std::vec::Vec<u8>>> {
        let mut options = std::fs::OpenOptions::new();
        options.read(true);
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            use blaze_sys::posix::io::OpenFlags;
            use std::os::unix::fs::OpenOptionsExt;
            let bits = (OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK).bits();
            options.custom_flags(i32::from_ne_bytes(bits.to_ne_bytes()));
        }
        let mut file = match options.open(self.handoff_path(key)) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error),
        };
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "single-flight handoff is not a regular file",
            ));
        }
        let mut bytes = std::vec::Vec::new();
        file.read_to_end(&mut bytes)?;
        let start = HANDOFF_MAGIC.len() + 32;
        if bytes.len() < start
            || !bytes.starts_with(HANDOFF_MAGIC)
            || bytes[HANDOFF_MAGIC.len()..start] != key.handoff_digest(&bytes[start..])
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid single-flight handoff",
            ));
        }
        drop(bytes.drain(..start));
        Ok(Some(bytes))
    }

    /// `probe` returns only committed CAS values or verified atomic handoffs. A successful
    /// `compile` publishes its value before returning so a peer can observe it before or after
    /// acquiring the released lock.
    pub fn execute_or_wait<T, E, FProbe, FCompile>(
        &self,
        key: FlightKey,
        mut probe: FProbe,
        compile: FCompile,
    ) -> Result<T, FlightRunError<E>>
    where
        FProbe: FnMut() -> Result<Option<T>, FlightRunError<E>>,
        FCompile: FnOnce() -> Result<T, FlightRunError<E>>,
    {
        let mut backend = OsBackend {
            path: self.home_root.join(inflight_lock_rel_path(key)),
            lease: None,
            started: Instant::now(),
            cancel: CancelToken::active(),
            waited: false,
            probe: RefCell::new((
                || match probe() {
                    Ok(value) => value.map(Ok),
                    Err(error) => Some(Err(error)),
                },
                None,
            )),
        };
        let decision = negotiate_flight(&mut backend, key, self.limits, SingleFlightPlant::None)
            .map_err(FlightRunError::Flight)?;
        match decision {
            FlightDecision::CacheHit | FlightDecision::SavedAfterWait => {
                let value = backend
                    .probe
                    .into_inner()
                    .1
                    .ok_or_else(|| FlightRunError::Flight(FlightError::Io {
                        path: backend.path,
                        source: io::Error::new(io::ErrorKind::InvalidData, "single-flight hit without a cached result"),
                    }))??;
                if decision == FlightDecision::SavedAfterWait {
                    record_saved_compile();
                }
                Ok(value)
            }
            FlightDecision::CompileAsLeader { .. } => {
                let result = compile();
                backend.unlock(key);
                result
            }
        }
    }
}

struct OsBackend<P, T> {
    path: PathBuf,
    lease: Option<FlightLease>,
    started: Instant,
    cancel: CancelToken,
    waited: bool,
    probe: RefCell<(P, Option<T>)>,
}

impl<P: FnMut() -> Option<T>, T> FlightBackend for OsBackend<P, T> {
    fn is_committed(&self, _key: FlightKey) -> bool {
        let (probe, value) = &mut *self.probe.borrow_mut();
        *value = probe();
        value.is_some()
    }

    fn try_lock_exclusive(&mut self, _key: FlightKey) -> Result<LockAttempt, FlightError> {
        self.lease = FlightLease::try_acquire(&self.path)
            .map_err(|source| FlightError::Io { path: self.path.clone(), source })?;
        if self.lease.is_some() {
            return Ok(LockAttempt::Acquired);
        }
        Ok(LockAttempt::Contended)
    }

    fn unlock(&mut self, _key: FlightKey) {
        self.lease = None;
    }

    fn now_ms(&self) -> u64 {
        bstd::int::Cast::<u128, u64>::saturate(self.started.elapsed().as_millis())
    }

    fn sleep_step(&mut self, ms: u64) {
        if !self.waited {
            self.waited = true;
            record_waited();
        }
        blaze_core::busy::wait(ms.saturating_mul(1_000_000));
    }

    fn is_cancelled(&self) -> bool {
        self.cancel.is_cancelled()
    }
}

/// An owned, exclusive lease that unlocks and closes on drop. A process kill closes the
/// descriptor in the kernel. POSIX opens the descriptor with close-on-exec.
#[must_use = "retain the lease through CAS publication"]
struct FlightLease {
    file: LockFile,
}

impl FlightLease {
    fn try_acquire(path: &Path) -> io::Result<Option<Self>> {
        let parent = path.parent().ok_or_else(|| io::Error::from(io::ErrorKind::InvalidInput))?;
        std::fs::create_dir_all(parent)?;
        Ok(try_lock(path)?.map(|file| Self { file }))
    }
}

impl Drop for FlightLease {
    fn drop(&mut self) {
        unlock_file(&self.file);
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
type LockFile = blaze_sys::posix::io::OwnedFd;

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn try_lock(path: &Path) -> io::Result<Option<LockFile>> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::{LockOp, OpenFlags, flock, open};
    use blaze_sys::posix::proc::{S_IFMT, S_IFREG, stat_fd};
    use std::os::unix::ffi::OsStrExt;

    let path = std::ffi::CString::new(path.as_os_str().as_bytes())
        .map_err(|_| io::Error::from(io::ErrorKind::InvalidInput))?;
    let os_error = |error: Errno| io::Error::from_raw_os_error(i32::from(error.raw()));
    let flags = OpenFlags::READ_WRITE
        | OpenFlags::CREATE
        | OpenFlags::CLOSE_ON_EXEC
        | OpenFlags::NO_FOLLOW
        | OpenFlags::NONBLOCK;
    let file = open(blaze_sys::Path::new(path.as_c_str()), flags, 0o600).map_err(os_error)?;
    if stat_fd(file.fd()).map_err(os_error)?.st_mode & S_IFMT != S_IFREG {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "single-flight lock is not a regular file",
        ));
    }
    match flock(file.fd(), LockOp::EXCLUSIVE | LockOp::NONBLOCK) {
        Ok(()) => Ok(Some(file)),
        Err(Errno::Again) => Ok(None),
        Err(error) => Err(os_error(error)),
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn unlock_file(file: &LockFile) {
    use blaze_sys::posix::io::{LockOp, flock};

    let _ = flock(file.fd(), LockOp::UNLOCK);
}

#[cfg(windows)]
type LockFile = std::fs::File;

#[cfg(windows)]
fn try_lock(path: &Path) -> io::Result<Option<LockFile>> {
    use blaze_sys::windows::{Handle, foundation::ERROR_LOCK_VIOLATION, fs::lock_file_range};
    use std::os::windows::io::AsRawHandle;

    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)?;
    match lock_file_range(Handle::from_raw(file.as_raw_handle()), 0, 1, true, true) {
        Ok(()) => Ok(Some(file)),
        Err(error) if error.code() == ERROR_LOCK_VIOLATION => Ok(None),
        Err(error) => Err(io::Error::from_raw_os_error(i32::from_ne_bytes(error.code().to_ne_bytes()))),
    }
}

#[cfg(windows)]
fn unlock_file(file: &LockFile) {
    use blaze_sys::windows::{Handle, fs::unlock_file_range};
    use std::os::windows::io::AsRawHandle;

    let _ = unlock_file_range(Handle::from_raw(file.as_raw_handle()), 0, 1);
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
type LockFile = core::convert::Infallible;

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn try_lock(_path: &Path) -> io::Result<Option<LockFile>> {
    Err(io::Error::from(io::ErrorKind::Unsupported))
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn unlock_file(file: &LockFile) {
    match *file {}
}

#[cfg(test)]
mod tests {
    use super::{
        FlightBackend, FlightDecision, FlightError, FlightKey, FlightKind, FlightStep, LockAttempt,
        Negotiation, SingleFlightLimits, SingleFlightPlant, SingleFlightStats, negotiate_flight,
    };
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    use super::{FlightLease, FlightRunError, OsSingleFlight, inflight_lock_rel_path};
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    use std::io;
    use blaze_sim::{Broke, Config, Tape, check, control};

    const KEY: FlightKey = FlightKey { kind: FlightKind::CodeKey, digest: [0xab; 32] };
    const PEERS: usize = 4;
    const DUPLICATE: &str = "multiple peers entered compilation for one cold key";

    #[derive(Default)]
    struct Kernel {
        holder: Option<usize>,
        committed: bool,
    }

    struct Peer<'a> {
        kernel: &'a mut Kernel,
        id: usize,
        time_ms: &'a mut u64,
    }

    impl FlightBackend for Peer<'_> {
        fn is_committed(&self, _key: FlightKey) -> bool {
            self.kernel.committed
        }

        fn try_lock_exclusive(&mut self, _key: FlightKey) -> Result<LockAttempt, FlightError> {
            if self.kernel.holder.is_some() {
                return Ok(LockAttempt::Contended);
            }
            self.kernel.holder = Some(self.id);
            Ok(LockAttempt::Acquired)
        }

        fn unlock(&mut self, _key: FlightKey) {
            assert_eq!(self.kernel.holder.take(), Some(self.id));
        }

        fn now_ms(&self) -> u64 {
            *self.time_ms
        }

        fn sleep_step(&mut self, ms: u64) {
            *self.time_ms += ms;
        }

        fn is_cancelled(&self) -> bool {
            false
        }
    }

    fn run(tape: &Tape, plant: SingleFlightPlant, kill_holder: bool) -> Result<(), Broke> {
        let limits = SingleFlightLimits {
            max_wait_ms: tape.tiny_cap(1u64, 4, "wait milliseconds"),
            poll_interval_ms: tape.tiny_cap(1u64, 3, "poll interval"),
            max_polls: tape.tiny_cap(1u32, 3, "poll count"),
        };
        let mut order = [0, 1, 2, 3];
        for left in (1..PEERS).rev() {
            order.swap(left, tape.index(left + 1, "peer schedule"));
        }
        let mut kernel = Kernel::default();
        let mut planner = std::array::from_fn::<_, PEERS, _>(|_| Negotiation::new(0, limits));
        let mut clock = [0; PEERS];
        let mut compiling = None;
        let mut attempts = 0;
        let mut total_compiles = 0;
        let mut stats = SingleFlightStats::default();

        for poll in 0..=1 {
            for id in order {
                if compiling == Some(id) || (kill_holder && id == order[0] && poll != 0) {
                    continue;
                }
                let mut peer = Peer { kernel: &mut kernel, id, time_ms: &mut clock[id] };
                match planner[id]
                    .step(&mut peer, KEY, limits, plant)
                    .map_err(|error| Broke::Harness(format!("{error:?}")))?
                {
                    FlightStep::Done(FlightDecision::CompileAsLeader { waited }) => {
                        if compiling.replace(id).is_some() {
                            return Err(Broke::oracle(DUPLICATE));
                        }
                        attempts += 1;
                        assert_eq!(waited, poll != 0);
                        if poll != 0 {
                            assert_eq!(peer.kernel.holder, Some(id));
                            peer.kernel.committed = true;
                            total_compiles += 1;
                            peer.unlock(KEY);
                        }
                    }
                    FlightStep::Sleep(ms) => {
                        stats.single_flight_waited += 1;
                        peer.sleep_step(ms);
                    }
                    FlightStep::Done(FlightDecision::SavedAfterWait) => {
                        stats.single_flight_saved_compiles += 1;
                    }
                    FlightStep::Done(FlightDecision::CacheHit) => {
                        return Err(Broke::oracle("a cold peer skipped contention"));
                    }
                }
            }
            if poll == 0 {
                assert_eq!(kernel.holder, compiling);
                if kill_holder {
                    // SIGKILL closes the holder's descriptor without its unlock method. The
                    // first survivor's next bounded poll must be enough to take leadership.
                    compiling = None;
                    kernel.holder = None;
                } else {
                    kernel.committed = true;
                    total_compiles += 1;
                    kernel.holder = None;
                }
            }
        }
        assert!(kernel.committed);
        assert_eq!(total_compiles, 1);
        assert_eq!(attempts, if kill_holder { 2 } else { 1 });
        assert_eq!(stats.single_flight_waited, 3);
        assert_eq!(stats.single_flight_saved_compiles, if kill_holder { 2 } else { 3 });
        Ok(())
    }

    #[test]
    fn four_cold_peers_compile_once() {
        check(Config::cases(128), |tape| run(tape, SingleFlightPlant::None, false));
    }

    #[test]
    fn waiting_peer_takes_over_after_sigkill() {
        check(Config::cases(128), |tape| run(tape, SingleFlightPlant::None, true));
    }

    #[test]
    fn the_oracle_catches_skip_single_flight_lock() {
        control(
            Config::cases(128),
            SingleFlightPlant::None,
            SingleFlightPlant::SkipSingleFlightLock,
            DUPLICATE,
            |tape, plant| run(tape, plant, tape.one_in(2, "SIGKILL holder")),
        );
    }

    #[test]
    fn contended_key_stops_at_poll_bound() {
        let mut kernel = Kernel { holder: Some(0), committed: false };
        let mut time_ms = 0;
        let mut peer = Peer { kernel: &mut kernel, id: 1, time_ms: &mut time_ms };
        let limits = SingleFlightLimits { max_wait_ms: 10, poll_interval_ms: 1, max_polls: 1 };
        let result = negotiate_flight(&mut peer, KEY, limits, SingleFlightPlant::None);
        assert!(matches!(result, Err(FlightError::WaitLimit { polls: 1 })));
        assert_eq!(peer.now_ms(), 1);
        assert_eq!(kernel.holder, Some(0));
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn separate_kernel_opens_exclude_and_release() -> io::Result<()> {
        let temp = blaze_core::temp::TempDir::for_test("blaze-single-flight-");
        let path = temp.path().join(inflight_lock_rel_path(KEY));
        let lease = FlightLease::try_acquire(&path)?
            .ok_or_else(|| io::Error::other("uncontended lease unavailable"))?;
        assert!(FlightLease::try_acquire(&path)?.is_none());
        drop(lease);
        let next_lease = FlightLease::try_acquire(&path)?;
        assert!(next_lease.is_some());
        assert_eq!(
            inflight_lock_rel_path(KEY),
            format!("inflight/ab/code-{}.lock", "ab".repeat(32)),
        );
        Ok(())
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn os_driver_double_checks_and_holds_lease_through_compile() -> Result<(), Box<dyn std::error::Error>> {
        let temp = blaze_core::temp::TempDir::for_test("blaze-single-flight-driver-");
        let limits = SingleFlightLimits { max_wait_ms: 0, poll_interval_ms: 1, max_polls: 0 };
        let driver = OsSingleFlight::new(temp.path().to_path_buf(), limits);
        let probes = core::cell::Cell::new(0);
        let appeared = driver.execute_or_wait(
            KEY,
            || {
                probes.set(probes.get() + 1);
                Ok((probes.get() == 2).then_some(42))
            },
            || -> Result<i32, FlightRunError<io::Error>> {
                panic!("a committed value should win the race")
            },
        );
        assert_eq!(appeared?, 42);
        assert_eq!(probes.get(), 2);

        assert!(driver.load_handoff_bytes(KEY)?.is_none());
        let compiled = driver.execute_or_wait(
            KEY,
            || Ok(None),
            || -> Result<i32, FlightRunError<io::Error>> {
                let path = temp.path().join(inflight_lock_rel_path(KEY));
                assert!(FlightLease::try_acquire(&path).map_err(FlightRunError::Compile)?.is_none());
                driver.store_handoff_bytes(KEY, b"compiled entry").map_err(FlightRunError::Compile)?;
                Ok(43)
            },
        );
        assert_eq!(compiled?, 43);

        assert_eq!(driver.load_handoff_bytes(KEY)?.as_deref(), Some(b"compiled entry".as_slice()));
        let different = FlightKey::code([0xba; 32]);
        let wrong_key = driver.handoff_path(different);
        std::fs::create_dir_all(wrong_key.parent().ok_or("missing handoff parent")?)?;
        std::fs::copy(driver.handoff_path(KEY), wrong_key)?;
        assert_eq!(
            driver.load_handoff_bytes(different).map_err(|err| err.kind()),
            Err(io::ErrorKind::InvalidData),
        );
        Ok(())
    }
}
