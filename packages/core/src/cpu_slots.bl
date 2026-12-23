//! Cooperative CPU slots. Processes sharing a Blaze home contend on the same lock files.
//! Keep the files in place so every process locks the same inode or Windows file.

use core::{fmt, num::NonZero};
use std::{
    fs::{self, File, OpenOptions},
    io,
    path::{Path, PathBuf},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlotLimits {
    /// Number of slots in the shared namespace, numbered from zero.
    pub max_slots: u32,
    /// Number of retries after the initial scan.
    pub max_poll_rounds: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotTry {
    Acquired,
    Contended,
}

#[derive(Debug)]
pub enum SlotBackendError {
    NoSlots,
    Busy { max_slots: u32, poll_rounds: u32 },
    Io { path: PathBuf, source: io::Error },
}

impl fmt::Display for SlotBackendError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoSlots => out.write_str("the CPU slot limit is zero"),
            Self::Busy { max_slots, poll_rounds } => {
                write!(out, "all {max_slots} CPU slots stayed busy after {poll_rounds} poll rounds")
            }
            Self::Io { path, source } => write!(out, "CPU slot path {}: {source}", path.display()),
        }
    }
}

impl core::error::Error for SlotBackendError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::Busy { .. } | Self::NoSlots => None,
        }
    }
}

/// One process's view of the shared locks. Start each acquisition with no locks held.
pub trait SlotBackend {
    /// Attempts the lock without waiting. Contention and errors leave ownership unchanged.
    fn try_lock_slot(&mut self, slot: u32) -> Result<SlotTry, SlotBackendError>;
    /// Releases the slot if held by this backend.
    fn unlock_slot(&mut self, slot: u32);
    /// Waits once before retrying. Poll rounds start at one.
    fn sleep_poll(&mut self, round: u32);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CpuSlotPlant {
    None,
    IgnoreLockContention,
}

/// Scans the shared slots through the backend. A successful scan takes every available slot
/// and returns its count. A scan that finds any work never waits for the remaining slots.
/// On error every lock taken by the scan is released.
#[cfg(test)]
fn acquire_slots_with_backend(
    backend: &mut impl SlotBackend,
    limits: SlotLimits,
    plant: CpuSlotPlant,
) -> Result<NonZero<u32>, SlotBackendError> {
    CpuSlotPlanner::new(limits, plant)?.acquire(backend)
}

/// One acquisition in progress. Each step performs at most one backend operation, except
/// rollback after an error. Discard the planner after it reports success or error.
struct CpuSlotPlanner {
    limits: SlotLimits,
    plant: CpuSlotPlant,
    round: u32,
    next_slot: u32,
    acquired: u32,
    requested: u32,
}

impl CpuSlotPlanner {
    fn new(limits: SlotLimits, plant: CpuSlotPlant) -> Result<Self, SlotBackendError> {
        if limits.max_slots == 0 {
            return Err(SlotBackendError::NoSlots);
        }
        Ok(Self { limits, plant, round: 0, next_slot: 0, acquired: 0, requested: limits.max_slots })
    }

    fn acquire(mut self, backend: &mut impl SlotBackend) -> Result<NonZero<u32>, SlotBackendError> {
        loop {
            if let Some(count) = self.step(backend)? {
                return Ok(count);
            }
        }
    }

    fn step(
        &mut self,
        backend: &mut impl SlotBackend,
    ) -> Result<Option<NonZero<u32>>, SlotBackendError> {
        if self.next_slot == self.limits.max_slots {
            if self.round == self.limits.max_poll_rounds {
                return Err(SlotBackendError::Busy {
                    max_slots: self.limits.max_slots,
                    poll_rounds: self.round,
                });
            }
            self.round += 1;
            backend.sleep_poll(self.round);
            self.next_slot = 0;
            return Ok(None);
        }

        match backend.try_lock_slot(self.next_slot) {
            Ok(SlotTry::Acquired) => self.acquired += 1,
            Ok(SlotTry::Contended) if self.plant == CpuSlotPlant::IgnoreLockContention => {
                self.acquired += 1;
            }
            Ok(SlotTry::Contended) => {}
            Err(error) => {
                for scanned in 0..self.next_slot {
                    backend.unlock_slot(scanned);
                }
                return Err(error);
            }
        }
        self.next_slot += 1;
        if self.acquired == self.requested || self.next_slot == self.limits.max_slots {
            return Ok(NonZero::new(self.acquired));
        }
        Ok(None)
    }
}

/// Retains the locks that back a process's worker budget. Dropping the guard unlocks and closes
/// the files. If the process is killed, the kernel releases its locks as it closes the handles.
#[must_use = "keep the CPU slot guard alive while its worker budget is in use"]
#[derive(Debug)]
pub struct MachineCpuSlots {
    count: NonZero<u32>,
    _held: Vec<(u32, LockedFile)>,
}

impl MachineCpuSlots {
    /// Acquires slots under `blaze_home`. Cooperating processes should use the same home and
    /// machine-wide cap. Size the worker pool to at most the returned slot count.
    #[cfg(all(test, any(target_os = "linux", target_os = "macos", windows)))]
    fn acquire(blaze_home: &Path, limits: SlotLimits) -> Result<Self, SlotBackendError> {
        let requested = NonZero::new(limits.max_slots).ok_or(SlotBackendError::NoSlots)?;
        Self::acquire_up_to(blaze_home, limits, requested)
    }

    /// Locks up to the process's budget while scanning the shared machine-wide namespace.
    pub fn acquire_up_to(
        blaze_home: &Path,
        limits: SlotLimits,
        requested: NonZero<u32>,
    ) -> Result<Self, SlotBackendError> {
        let mut planner = CpuSlotPlanner::new(limits, CpuSlotPlant::None)?;
        planner.requested = requested.get().min(limits.max_slots);
        let dir = blaze_home.join(blaze_paths::home::names::SLOTS);
        fs::create_dir_all(&dir)
            .map_err(|source| SlotBackendError::Io { path: dir.clone(), source })?;
        let mut backend = FileBackend { dir, held: Vec::new() };
        let count = planner.acquire(&mut backend)?;
        Ok(Self { count, _held: backend.held })
    }

    pub const fn count(&self) -> NonZero<u32> {
        self.count
    }
}

struct FileBackend {
    dir: PathBuf,
    held: Vec<(u32, LockedFile)>,
}

impl SlotBackend for FileBackend {
    fn try_lock_slot(&mut self, slot: u32) -> Result<SlotTry, SlotBackendError> {
        let path = self.dir.join(format!("{slot}.lock"));
        (|| -> io::Result<SlotTry> {
            let mut options = OpenOptions::new();
            options.read(true).write(true).create(true).truncate(false);
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            {
                use blaze_sys::posix::io::OpenFlags;
                use std::os::unix::fs::OpenOptionsExt;
                options.custom_flags(i32::from_ne_bytes((OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK).bits().to_ne_bytes()));
                options.mode(0o600);
            }
            let file = options.open(&path)?;
            if !file.metadata()?.is_file() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "CPU slot lock is not a regular file",
                ));
            }
            match try_lock(&file)? {
                SlotTry::Acquired => {
                    self.held.push((slot, LockedFile(file)));
                    Ok(SlotTry::Acquired)
                }
                SlotTry::Contended => Ok(SlotTry::Contended),
            }
        })()
        .map_err(|source| SlotBackendError::Io { path, source })
    }

    fn unlock_slot(&mut self, slot: u32) {
        if let Some(index) = self.held.iter().position(|(id, _)| *id == slot) {
            drop(self.held.swap_remove(index));
        }
    }

    fn sleep_poll(&mut self, _round: u32) {
        const POLL_INTERVAL_NS: u64 = 10_000_000;
        crate::busy::wait(POLL_INTERVAL_NS);
    }
}

#[derive(Debug)]
struct LockedFile(File);

impl Drop for LockedFile {
    fn drop(&mut self) {
        unlock(&self.0);
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn try_lock(file: &File) -> io::Result<SlotTry> {
    use std::os::fd::AsRawFd;

    use blaze_sys::posix::io::{LockOp, flock};
    use blaze_sys::{Errno, Fd};

    match crate::raw::retry_intr(|| flock(Fd::new(file.as_raw_fd()), LockOp::EXCLUSIVE | LockOp::NONBLOCK)) {
        Ok(()) => Ok(SlotTry::Acquired),
        Err(Errno::Again) => Ok(SlotTry::Contended),
        Err(error) => Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn unlock(file: &File) {
    use std::os::fd::AsRawFd;

    use blaze_sys::Fd;
    use blaze_sys::posix::io::{LockOp, flock};

    let _ = crate::raw::retry_intr(|| flock(Fd::new(file.as_raw_fd()), LockOp::UNLOCK));
}

#[cfg(windows)]
fn try_lock(file: &File) -> io::Result<SlotTry> {
    use std::os::windows::io::AsRawHandle;

    use blaze_sys::windows::{Handle, foundation::ERROR_LOCK_VIOLATION, fs::lock_file_range};

    match lock_file_range(Handle::from_raw(file.as_raw_handle()), 0, 1, true, true) {
        Ok(()) => Ok(SlotTry::Acquired),
        Err(error) if error.code() == ERROR_LOCK_VIOLATION => Ok(SlotTry::Contended),
        Err(error) => Err(io::Error::from_raw_os_error(i32::from_ne_bytes(error.code().to_ne_bytes()))),
    }
}

#[cfg(windows)]
fn unlock(file: &File) {
    use std::os::windows::io::AsRawHandle;

    use blaze_sys::windows::{Handle, fs::unlock_file_range};

    let _ = unlock_file_range(Handle::from_raw(file.as_raw_handle()), 0, 1);
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn try_lock(_file: &File) -> io::Result<SlotTry> {
    Err(io::Error::from(io::ErrorKind::Unsupported))
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn unlock(_file: &File) {}

#[cfg(test)]
mod tests {
    use blaze_sim::{Broke, Config, Tape, check, control, points};

    use super::{
        CpuSlotPlanner, CpuSlotPlant, SlotBackend, SlotBackendError, SlotLimits, SlotTry,
        acquire_slots_with_backend, io, PathBuf,
    };
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    use super::MachineCpuSlots;

    #[derive(Default)]
    struct Script {
        attempts: Vec<u32>,
        sleeps: Vec<u32>,
        held: Vec<u32>,
        ready_after: usize,
        fail_at: Option<u32>,
    }

    impl SlotBackend for Script {
        fn try_lock_slot(&mut self, slot: u32) -> Result<SlotTry, SlotBackendError> {
            self.attempts.push(slot);
            if self.fail_at == Some(slot) {
                return Err(SlotBackendError::Io {
                    path: PathBuf::from("scripted slot"),
                    source: io::Error::from(io::ErrorKind::PermissionDenied),
                });
            }
            if self.sleeps.len() < self.ready_after || slot == 1 {
                return Ok(SlotTry::Contended);
            }
            self.held.push(slot);
            Ok(SlotTry::Acquired)
        }

        fn unlock_slot(&mut self, slot: u32) {
            self.held.retain(|&held| held != slot);
        }

        fn sleep_poll(&mut self, round: u32) {
            self.sleeps.push(round);
        }
    }

    #[test]
    fn returns_partial_capacity_without_waiting_for_more() {
        let limits = SlotLimits { max_slots: 3, max_poll_rounds: 2 };
        let mut backend = Script::default();
        let count = crate::ok(acquire_slots_with_backend(&mut backend, limits, CpuSlotPlant::None));
        assert_eq!(count.get(), 2);
        assert_eq!(backend.held, [0, 2]);
        assert!(backend.sleeps.is_empty());
    }

    #[test]
    fn retries_only_when_empty_and_stops_at_the_bound() {
        let limits = SlotLimits { max_slots: 2, max_poll_rounds: 2 };
        let mut backend = Script { ready_after: 2, ..Script::default() };
        let count = crate::ok(acquire_slots_with_backend(&mut backend, limits, CpuSlotPlant::None));
        assert_eq!(count.get(), 1);
        assert_eq!(backend.attempts, [0, 1, 0, 1, 0, 1]);
        assert_eq!(backend.sleeps, [1, 2]);

        let mut backend = Script { ready_after: 3, ..Script::default() };
        let error = acquire_slots_with_backend(&mut backend, limits, CpuSlotPlant::None);
        assert!(matches!(error, Err(SlotBackendError::Busy { max_slots: 2, poll_rounds: 2 })));
        assert_eq!(backend.attempts, [0, 1, 0, 1, 0, 1]);
        assert_eq!(backend.sleeps, [1, 2]);
        assert!(backend.held.is_empty());
    }

    #[test]
    fn rejects_zero_slots_and_rolls_back_after_an_io_error() {
        let mut backend = Script { fail_at: Some(2), ..Script::default() };
        let empty = SlotLimits { max_slots: 0, max_poll_rounds: 2 };
        let error = acquire_slots_with_backend(&mut backend, empty, CpuSlotPlant::None);
        assert!(matches!(error, Err(SlotBackendError::NoSlots)));
        assert!(backend.attempts.is_empty());

        let limits = SlotLimits { max_slots: 4, max_poll_rounds: 2 };
        let error = acquire_slots_with_backend(&mut backend, limits, CpuSlotPlant::None);
        assert!(matches!(error, Err(SlotBackendError::Io { .. })));
        assert_eq!(backend.attempts, [0, 1, 2]);
        assert!(backend.held.is_empty());
        assert!(backend.sleeps.is_empty());
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn kernel_guard_excludes_separate_opens_and_releases_on_drop() {
        let home = crate::temp::TempDir::for_test("blaze-cpu-slots-");
        let limits = SlotLimits { max_slots: 2, max_poll_rounds: 0 };
        let guard = crate::ok(MachineCpuSlots::acquire(home.path(), limits));
        assert_eq!(guard.count().get(), 2);
        assert!(matches!(
            MachineCpuSlots::acquire(home.path(), limits),
            Err(SlotBackendError::Busy { max_slots: 2, poll_rounds: 0 }),
        ));
        drop(guard);
        assert_eq!(crate::ok(MachineCpuSlots::acquire(home.path(), limits)).count().get(), 2);
    }

    points! {
        enum SlotPoint {
            Contention,
            KilledHolder,
            PartialGrant,
        }
    }

    struct SimBackend<'a> {
        owners: &'a mut [Option<usize>],
        process: usize,
        tape: &'a Tape,
    }

    impl SlotBackend for SimBackend<'_> {
        fn try_lock_slot(&mut self, slot: u32) -> Result<SlotTry, SlotBackendError> {
            let owner = &mut self.owners[crate::ok(usize::try_from(slot))];
            if owner.is_some() {
                self.tape.reach(SlotPoint::Contention);
                return Ok(SlotTry::Contended);
            }
            *owner = Some(self.process);
            Ok(SlotTry::Acquired)
        }

        fn unlock_slot(&mut self, slot: u32) {
            let owner = &mut self.owners[crate::ok(usize::try_from(slot))];
            if *owner == Some(self.process) {
                *owner = None;
            }
        }

        fn sleep_poll(&mut self, _round: u32) {}
    }

    const PROCESSES: usize = 6;
    const OVER_CAP: &str = "granted more CPU slots than the machine cap";

    fn drawn_run(tape: &Tape, plant: CpuSlotPlant) -> Result<(), Broke> {
        let limits =
            SlotLimits { max_slots: tape.tiny_cap(1u32, 4, "machine slots"), max_poll_rounds: 2 };
        let mut owners = [None; 4];
        let owners = &mut owners[..crate::ok(usize::try_from(limits.max_slots))];
        let mut planners: [Option<CpuSlotPlanner>; PROCESSES] =
            core::array::from_fn(|_| Some(crate::ok(CpuSlotPlanner::new(limits, plant))));
        let mut grants = [0; PROCESSES];

        // Fill the machine and contend once before drawing an interleaved schedule. This
        // gives the control a contended acquisition even in a run with immediate crashes.
        let saturated = (0..2).flat_map(|process| (0..limits.max_slots).map(move |_| process));
        let schedule =
            saturated.map(|process| (process, false)).chain((0..180).map(|_| {
                (tape.index(PROCESSES, "process to schedule"), tape.one_in(5, "SIGKILL"))
            }));
        for (process, killed) in schedule {
            if killed {
                for owner in &mut *owners {
                    if *owner == Some(process) {
                        tape.reach(SlotPoint::KilledHolder);
                        *owner = None;
                    }
                }
                grants[process] = 0;
                planners[process] = Some(crate::ok(CpuSlotPlanner::new(limits, plant)));
            } else if let Some(planner) = &mut planners[process] {
                let mut backend = SimBackend { owners: &mut *owners, process, tape };
                match planner.step(&mut backend) {
                    Ok(Some(count)) => {
                        grants[process] = count.get();
                        planners[process] = None;
                    }
                    Ok(None) => {}
                    Err(SlotBackendError::Busy { .. }) => {
                        planners[process] = Some(crate::ok(CpuSlotPlanner::new(limits, plant)));
                    }
                    Err(error) => return Err(Broke::Harness(error.to_string())),
                }
            }
            if grants.iter().sum::<u32>() > limits.max_slots {
                return Err(Broke::oracle(OVER_CAP));
            }
            for (id, &grant) in grants.iter().enumerate() {
                let held = crate::ok(u32::try_from(owners.iter().filter(|&&owner| owner == Some(id)).count()));
                if grant > held {
                    return Err(Broke::oracle(
                        "granted a CPU slot without holding its kernel lock",
                    ));
                }
                if grant != 0 && grant < limits.max_slots {
                    tape.reach(SlotPoint::PartialGrant);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn six_processes_respect_tiny_caps_across_sigkill() {
        let config = Config::cases(256).must_reach_points(<SlotPoint as blaze_sim::Point>::IDS);
        check(config, |tape| drawn_run(tape, CpuSlotPlant::None));
    }

    #[test]
    fn the_oracle_catches_ignore_lock_contention() {
        control(
            Config::cases(256),
            CpuSlotPlant::None,
            CpuSlotPlant::IgnoreLockContention,
            OVER_CAP,
            drawn_run,
        );
    }
}
