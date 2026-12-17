//! The run mode's thread-locals by index (run.md, "Statics in the run", step 4; the forms are
//! blaze-code's `tls`, THREADS.md D2).
//!
//! **What the parent sends.** Each thread-local's TEMPLATE (its initial value) is a read-only
//! datum under the thread-local's own symbol (`Space::Tls`), sent in `Down::Data` before the
//! record naming it and placed as any static is. The descriptor is the child's own (a pthread
//! key and where a thread's table lives are facts of this process): the parent names its
//! symbol and the ender's once, in `Down::ThreadLocals`, before the first record naming it
//! ([`RunMode::tell_thread_locals`]).
//!
//! **The descriptor** ([`RunMode::make_thread_locals`], [`super::Act::ThreadLocals`]): the
//! ender's slot is numbered and stubbed (its body comes on its first call, a thread's exit),
//! the one pthread key of the run is made with the ender's entry thunk as its destructor
//! ([`super::Memory::thread_key`]), and the descriptor (`key`, `root`, `count` 0, `cap`
//! [`CAP`], `vars`) with room for [`CAP`] rows is published as the static under the
//! descriptor's symbol: a record's load of the descriptor reads its word, as for any static.
//!
//! **An index** ([`Made::index_word`]): a record's load site of thread-local `S` is bound on its
//! first placement: `S` gets the next index, its row (`size` and `align` of the template,
//! `init` its address, `init_len` its size) and its 8-byte index word are written before
//! `count` is raised. All of it through the write view before the record's
//! slot word is stored, so no thread reads a row or a word before both hold. The access path
//! (blaze-emit pass/tls_index.rs) takes no lock and asks the parent nothing: the table in line,
//! the getter on a miss.
//!
//! What stays refused by name: a second `ThreadLocals`; a record naming a thread-local before
//! `ThreadLocals` ([`RunModeError::ThreadLocalsUntold`]) or one whose template was not sent
//! (`StaticNotTold`); more than [`CAP`] thread-locals; a thread-local's address in a static's
//! value (`value` of `Space::Tls`: a thread-local has no one address).

use blaze_code::record::Symbol as CodeSymbol;
use blaze_code::tls::{CAP, DESC_BYTES, DESC_COUNT, ROW_BYTES, descriptor, var_row};
use blaze_launch::wire::RecordId;
use blaze_launch::wire::run::Symbol as WireSymbol;
use blaze_own::blaze_int::{Cast, idx};

use super::{Act, HashIndexMap, MOST_STATICS, Memory, RunMode, RunModeError, StaticAt};

// CAP is a wire u64. Ensure all rows fit the host reservation before narrowing.
const _: () = assert!(CAP <= crate::wide((usize::MAX - DESC_BYTES) / ROW_BYTES));
pub(super) const DESCRIPTOR_LEN: usize = DESC_BYTES + Cast::<u64, usize>::truncate(CAP) * ROW_BYTES;

/// Only the next unpublished row and its freshly reserved index may be filled.
/// A failed publication can restart that row with a new index word.
pub(super) struct TlsWrites {
    descriptor: u64,
    count: u64,
    next: WriteStep,
}

#[derive(Clone, Copy)]
enum WriteStep {
    Idle,
    Row(u64),
    Index(u64),
    Count,
}

impl TlsWrites {
    pub(super) fn new(descriptor: u64) -> Self {
        Self { descriptor, count: 0, next: WriteStep::Idle }
    }

    pub(super) fn begin(&mut self, word: u64) -> Result<(), RunModeError> {
        if self.count >= CAP {
            return Err(RunModeError::ThreadLocalsFull);
        }
        self.next = WriteStep::Row(word);
        Ok(())
    }

    pub(super) fn validate(&self, at: u64, bytes: &[u8]) -> Result<Self, RunModeError> {
        let bad = RunModeError::DataPast { at, len: crate::wide(bytes.len()) };
        if at % 8 != 0 {
            return Err(bad);
        }
        let descriptor = self.descriptor;
        let mut count = self.count;
        let next = match self.next {
            WriteStep::Idle => return Err(bad),
            WriteStep::Row(word) => {
                // The whole descriptor was reserved and begin bounded count by CAP.
                if at != descriptor + crate::wide(DESC_BYTES) + count * crate::wide(ROW_BYTES) || bytes.len() != ROW_BYTES {
                    return Err(bad);
                }
                WriteStep::Index(word)
            }
            WriteStep::Index(word) => {
                if at != word || bytes != &count.to_le_bytes() {
                    return Err(bad);
                }
                WriteStep::Count
            }
            WriteStep::Count => {
                count += 1;
                if at != descriptor + u64::from(DESC_COUNT.cast_unsigned()) || bytes != &count.to_le_bytes() {
                    return Err(bad);
                }
                WriteStep::Idle
            }
        };
        Ok(Self { descriptor, count, next })
    }
}

#[cfg(all(windows, target_arch = "aarch64"))]
pub(super) mod windows;

/// The run's thread-locals: not told yet, told (the two symbols), or made.
pub(super) enum ThreadLocals<'a> {
    Untold,
    Told { descriptor: CodeSymbol, ender: CodeSymbol },
    Made(Made<'a>),
}

/// The descriptor made: its address, and each thread-local's index word.
pub(super) struct Made<'a> {
    at: u64,
    /// Symbol to index word. Row numbers follow first use, independent of hash table growth.
    vars: HashIndexMap<'a, u64>,
}

impl<'a> ThreadLocals<'a> {
    pub(super) fn new() -> ThreadLocals<'a> {
        ThreadLocals::Untold
    }
}

impl Made<'_> {
    /// The word holding thread-local `symbol`'s index, numbering it on its first use: its row
    /// written from `template` (the static under the same symbol, placed before the record
    /// naming it, or why there is none), the word stored, then `count` raised.
    pub(super) fn index_word(
        &mut self,
        symbol: CodeSymbol,
        template: Result<StaticAt, RunModeError>,
        memory: &mut impl Memory,
    ) -> Result<u64, RunModeError> {
        if let Some(&word) = self.vars.get(&symbol.0) {
            return Ok(word);
        }
        let template = template?;
        let index = crate::wide(self.vars.len());
        if index >= CAP {
            return Err(RunModeError::ThreadLocalsFull);
        }
        let word = memory.reserve_tls_index()?;
        let row = var_row(template.len, template.align, template.at, template.len);
        memory.write(self.at + crate::wide(DESC_BYTES) + index * crate::wide(ROW_BYTES), &row)?;
        memory.write(word, &index.to_le_bytes())?;
        // A failed word write must not expose a row that the next symbol can reuse.
        memory.write(self.at + u64::from(DESC_COUNT.cast_unsigned()), &(index + 1).to_le_bytes())?;
        self.vars.insert(symbol.0, word);
        Ok(word)
    }
}

impl RunMode<'_> {
    /// `Down::ThreadLocals`: keeps the two symbols and asks the driver to make the descriptor
    /// before the acts after it. A second message is [`RunModeError::ThreadLocalsTwice`].
    pub(super) fn tell_thread_locals(
        &mut self,
        descriptor: WireSymbol,
        ender: WireSymbol,
        out: &mut impl blaze_launch::sink::Items<Act>,
    ) -> Result<(), RunModeError> {
        match self.thread_locals {
            ThreadLocals::Untold => {
                self.thread_locals =
                    ThreadLocals::Told { descriptor: CodeSymbol(descriptor.0), ender: CodeSymbol(ender.0) };
                out.push(Act::ThreadLocals);
                Ok(())
            }
            ThreadLocals::Told { .. } | ThreadLocals::Made(_) => Err(RunModeError::ThreadLocalsTwice),
        }
    }

    /// Carries [`Act::ThreadLocals`] (the module doc, "The descriptor").
    pub fn make_thread_locals(&mut self, memory: &mut impl Memory) -> Result<(), RunModeError> {
        let ThreadLocals::Told { descriptor: symbol, ender } = self.thread_locals else {
            return Err(RunModeError::NotBuilt { what: "a thread-local descriptor made twice or before it was told" });
        };
        if self.statics.contains_key(&symbol.0) || self.told.contains_key(&symbol.0) {
            return Err(RunModeError::StaticTwice { symbol: WireSymbol(symbol.0) });
        }
        if self.slots.bound_outside.contains_key(&symbol.0) {
            return Err(RunModeError::DefinedAfterBound { symbol });
        }
        let Ok(index) = u32::try_from(self.statics.len()) else {
            return Err(RunModeError::StaticsFull);
        };
        if self.told.len() >= idx(MOST_STATICS.saturating_sub(index)) {
            return Err(RunModeError::StaticsFull);
        }
        let ender_slot = if symbol == blaze_code::tls::windows_hosted_descriptor() {
            // Hosted Windows copies live through the OS join. No pthread ender slot.
            #[cfg(all(windows, target_arch = "aarch64"))]
            { None }
            #[cfg(not(all(windows, target_arch = "aarch64")))]
            return Err(RunModeError::NotBuilt { what: "Windows ARM64 hosted TLS on another platform" });
        } else {
            let (slot, new) = self.slots.number(ender)?;
            if new {
                memory.stub(slot)?;
            }
            Some(slot)
        };
        // Reserve before creating the process-lifetime key. Native publication now has
        // both a validated static word and room for the full descriptor.
        let at = memory.reserve_tls_descriptor()?;
        // Made::index_word can now address every row and the count without wrapping.
        if at == 0 || at % 16 != 0 || at.checked_add(crate::wide(DESCRIPTOR_LEN)).is_none() {
            return Err(RunModeError::NotBuilt { what: "invalid thread-local descriptor reservation" });
        }
        let pending = match ender_slot {
            Some(slot) => memory.pending_thread_key(memory.thunk(slot))?,
            #[cfg(all(windows, target_arch = "aarch64"))]
            None => PendingThreadKey { value: windows::key(), native: None },
            #[cfg(not(all(windows, target_arch = "aarch64")))]
            None => return Err(RunModeError::NotBuilt { what: "missing TLS ender slot" }),
        };
        let key = pending.value;
        // The header alone: the rows are written as indexes are given (zero until then, as the
        // reservation is).
        let header = descriptor(key.key, key.root, 0, CAP, at + crate::wide(DESC_BYTES));
        // In the code area: the program only reads the descriptor; its rows are written by the
        // control thread through the write view ([`super::Memory::write`]).
        memory.publish_static(index, at, &header, super::Room::Code)?;
        pending.release();
        self.statics.insert(symbol.0, StaticAt { index, at, len: crate::wide(DESC_BYTES), align: 16 });
        self.thread_locals = ThreadLocals::Made(Made { at, vars: HashIndexMap::new_in(self.alloc) });
        Ok(())
    }
}

/// The run's pthread key and its descriptor's `root` word ([`super::Memory::thread_key`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ThreadKey {
    pub key: u64,
    pub root: u64,
}

/// Owns an unpublished native key until its descriptor becomes visible.
pub struct PendingThreadKey {
    value: ThreadKey,
    #[cfg(target_os = "linux")]
    native: Option<blaze_sys::posix::thread::pthread_key_t>,
    #[cfg(not(target_os = "linux"))]
    native: Option<u64>,
}

impl PendingThreadKey {
    pub(super) fn simulated(value: ThreadKey) -> Self {
        Self { value, native: None }
    }

    pub(super) fn release(mut self) -> ThreadKey {
        self.native = None;
        self.value
    }
}

impl Drop for PendingThreadKey {
    fn drop(&mut self) {
        #[cfg(unix)]
        if let Some(key) = self.native.take() {
            // On failed root lookup or publication, pthread_key_delete
            // consumes the one cleanup attempt. Retrying could delete a recycled key,
            // and Drop has no error channel separate from the primary failure.
            #[cfg(target_os = "macos")]
            let _ = blaze_sys::posix::thread::key_delete(key);
            #[cfg(not(target_os = "macos"))]
            {
                // SAFETY: this is the unpublished key returned at creation, still owned here.
                let _ = unsafe { blaze_sys::posix::thread::pthread_key_delete(key) };
            }
        }
    }
}

/// The run's [`Made`], for `record`'s site naming thread-local `symbol`: refused before the
/// descriptor was made (the parent's `ThreadLocals` comes before any record naming one).
pub(super) fn made<'m, 'a>(state: &'m mut ThreadLocals<'a>, record: RecordId, symbol: CodeSymbol) -> Result<&'m mut Made<'a>, RunModeError> {
    match state {
        ThreadLocals::Made(made) => Ok(made),
        ThreadLocals::Untold | ThreadLocals::Told { .. } => Err(RunModeError::ThreadLocalsUntold { record, symbol }),
    }
}

/// The process's side: the key made with `ender` (the ender's entry thunk) as its destructor,
/// and the descriptor's `root` word.
#[cfg(unix)]
pub(super) fn native_thread_key(ender: u64) -> Result<PendingThreadKey, RunModeError> {
    let Ok(ender) = usize::try_from(ender) else { return Err(RunModeError::NotBuilt { what: "an ender past the address space" }) };
    if ender == 0 {
        return Err(RunModeError::NotBuilt { what: "a thread-local key with no ender" });
    }
    #[cfg(target_arch = "aarch64")]
    if ender % 4 != 0 {
        return Err(RunModeError::NotBuilt { what: "an unaligned AArch64 thread-local ender" });
    }
    let entry = core::ptr::with_exposed_provenance::<()>(ender);
    // SAFETY: Unix targets here use equal-width code and data pointers. The address
    // is non-null. NativeMemory supplies the process-lifetime entry thunk installed
    // before key creation, with the C ABI of tls::index::ender (one table pointer,
    // no result). The test supplies a static function of the same ABI.
    let destructor = unsafe { core::mem::transmute::<*const (), unsafe extern "C" fn(*mut core::ffi::c_void)>(entry) };
    #[cfg(target_os = "macos")]
    let key = blaze_sys::posix::thread::key_create(Some(destructor))
        .map_err(|error| RunModeError::ThreadKey { errno: i32::from(error.raw()) })?;
    #[cfg(not(target_os = "macos"))]
    let key = {
        let mut key: blaze_sys::posix::thread::pthread_key_t = 0;
        // SAFETY: `key` is a live local the call fills; the destructor lives as long as the
        // process (a thunk in the run's mapping, never unmapped).
        let errno = unsafe { blaze_sys::posix::thread::pthread_key_create(&mut key, Some(destructor)) };
        if errno != 0 {
            return Err(RunModeError::ThreadKey { errno });
        }
        key
    };
    let mut pending = PendingThreadKey { value: ThreadKey { key: u64::from(key), root: 0 }, native: Some(key) };
    pending.value.root = root_word(pending.value.key)?;
    Ok(pending)
}

#[cfg(not(unix))]
pub(super) fn native_thread_key(_ender: u64) -> Result<PendingThreadKey, RunModeError> {
    Err(RunModeError::NotBuilt { what: "thread-locals off AArch64 macOS/Linux and x86-64 Linux" })
}

/// Linux stage-0 rustc bootstrap only: under rustc, `#[thread_local] static ROOT` lives directly
/// in the executable's static `PT_TLS` block at a constant offset from the thread pointer on every
/// thread (`tpidr_el0` on AArch64, `fs:[0]` on x86-64). Under self-hosted blaze (both AArch64 and
/// x86-64), `#[thread_local]` lives on the heap inside the executable's own indexed-TLS table (NOT
/// in `PT_TLS`), so `linux_{aarch64,x86_64}_hosted_tls_root` instead uses slot 1 of
/// `blaze-export`'s static `PT_TLS` segment (`ELF_TLS_ROOT_SLOTS = 2`), read from `AT_PHDR`.
#[cfg(all(target_os = "linux", blaze_stage0_rustc, any(target_arch = "aarch64", target_arch = "x86_64")))]
#[thread_local]
static ROOT: core::cell::Cell<*mut u8> = core::cell::Cell::new(core::ptr::null_mut());

/// Computes the `%fs:0`-relative signed offset of slot 1 (the hosted JIT run's TLS table root)
/// from the executable's `PT_TLS` `(p_memsz, p_align)` on Linux x86-64 (ELF TLS Variant II).
///
/// `blaze-export` lays out `PT_TLS` with optional native C TLS `[0, c_memsz)` followed by
/// [`blaze_code::tls::ELF_TLS_ROOT_SLOTS`] 8-byte Rust slots (`[+0..+8)` = the executable's own
/// TLS root, `[+8..+16)` = the hosted JIT run's TLS root), with `p_align >= 16`. Under ELF TLS
/// Variant II (glibc & musl on x86-64), the static TLS block occupies `[tp - total, tp)` where
/// `total = align_up(p_memsz, max(16, p_align))`, so slot 1 sits at `tp - total + (p_memsz - 8)`.
///
/// Returns `None` if `p_memsz < ELF_TLS_ROOT_MEMSZ` (no hosted slot), `p_memsz` is not 8-byte
/// aligned, `p_align` is nonzero and not a power of two, `total` overflows, or the resulting
/// negative offset cannot round-trip through the x86-64 access sequence's signed 63-bit decode
/// (`shl 1; sar 1`).
pub const fn x86_64_hosted_root_offset_from_pt_tls(p_memsz: u64, p_align: u64) -> Option<u64> {
    const MIN_ALIGN: u64 = 16;
    if p_memsz < blaze_code::tls::ELF_TLS_ROOT_MEMSZ || p_memsz % 8 != 0 {
        return None;
    }
    let align = if p_align == 0 {
        MIN_ALIGN
    } else if !p_align.is_power_of_two() {
        return None;
    } else if p_align < MIN_ALIGN {
        MIN_ALIGN
    } else {
        p_align
    };
    let Some(padded) = p_memsz.checked_add(align - 1) else {
        return None;
    };
    let total = padded & !(align - 1);
    // Every offset in `[-total, 0)` must fit in signed 63-bit (required by `shl 1; sar 1`).
    if total == 0 || total >= (1u64 << 62) {
        return None;
    }
    let Some(slot1_in_block) = p_memsz.checked_sub(8) else {
        return None;
    };
    let offset = slot1_in_block.wrapping_sub(total);
    if ((offset << 1).cast_signed() >> 1).cast_unsigned() != offset {
        return None;
    }
    Some(offset)
}

/// Validates and tags an AArch64 Linux `tpidr_el0`-relative offset for `DESC_ROOT`: the access
/// sequence clears bit 63 (`and x10, x10, #0x7fff_ffff_ffff_ffff`), so an offset using bit 63
/// (such as a negative heap-below-`tpidr_el0` underflow) is refused by returning `Err(offset)`.
#[cfg(any(test, all(target_os = "linux", target_arch = "aarch64")))]
const fn encode_aarch64_root_offset(offset: u64) -> Result<u64, u64> {
    if offset & blaze_code::tls::ROOT_OWN != 0 {
        return Err(offset);
    }
    Ok(offset | blaze_code::tls::ROOT_OWN)
}

/// Validates and tags an x86-64 Linux `%fs:0`-relative offset for `DESC_ROOT`: the access
/// sequence sign-extends bit 62 over bit 63 (`shl 1; sar 1`), so the offset must be representable
/// as a signed 63-bit integer.
#[cfg(any(test, all(target_os = "linux", target_arch = "x86_64")))]
const fn encode_x86_64_root_offset(offset: u64) -> Result<u64, u64> {
    if ((offset << 1).cast_signed() >> 1).cast_unsigned() != offset {
        return Err(offset);
    }
    Ok(offset | blaze_code::tls::ROOT_OWN)
}

/// Which Linux auxiliary-vector source the zero-length `prctl(PR_GET_AUXV)` probe selected.
#[cfg(all(target_os = "linux", any(test, all(not(blaze_stage0_rustc), any(target_arch = "aarch64", target_arch = "x86_64")))))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum AuxvSource {
    Prctl,
    Proc,
}

/// Selects the Linux auxiliary-vector source from a zero-length `prctl(PR_GET_AUXV)` probe.
///
/// Pre-6.4 kernels answer `EINVAL`; restricted container seccomp filters (e.g. Docker) may refuse
/// `PR_GET_AUXV` with `EPERM`, `EACCES`, or `ENOSYS` (`blaze-sys` `linux/probe.rs`). Any other
/// errno is propagated loudly.
#[cfg(all(target_os = "linux", any(test, all(not(blaze_stage0_rustc), any(target_arch = "aarch64", target_arch = "x86_64")))))]
const fn select_auxv_source(probe: Result<usize, blaze_sys::Errno>) -> Result<AuxvSource, blaze_sys::Errno> {
    match probe {
        Ok(_) => Ok(AuxvSource::Prctl),
        Err(
            blaze_sys::Errno::Inval
            | blaze_sys::Errno::Perm
            | blaze_sys::Errno::Acces
            | blaze_sys::Errno::NoSys,
        ) => Ok(AuxvSource::Proc),
        Err(errno) => Err(errno),
    }
}

// The ladder API reports an offset (zero before PT_TLS is available). The runtime
// can additionally identify the failed kernel operation and preserve its errno.
#[cfg(all(target_os = "linux", not(blaze_stage0_rustc), any(target_arch = "aarch64", target_arch = "x86_64")))]
mod hosted {
    use super::{AuxvSource, RunModeError, select_auxv_source};
    use blaze_sys::facts::{Aux, AuxError};

    pub(super) enum Failure {
        Aux(AuxError),
        Offset(u64),
    }

    impl Failure {
        pub(super) fn offset(self) -> u64 {
            match self {
                Self::Aux(_) => 0,
                Self::Offset(offset) => offset,
            }
        }

        pub(super) fn runtime(self) -> RunModeError {
            let (call, errno) = match self {
                Self::Offset(offset) => return RunModeError::TlsRoot { offset },
                Self::Aux(AuxError::Prctl(errno)) => ("prctl(PR_GET_AUXV)", errno),
                Self::Aux(AuxError::Proc(errno)) => ("read /proc/self/auxv", errno),
                Self::Aux(AuxError::TooLong) => return RunModeError::NotBuilt { what: "oversized Linux auxiliary vector" },
                Self::Aux(AuxError::Malformed) => return RunModeError::NotBuilt { what: "malformed Linux auxiliary vector" },
                Self::Aux(AuxError::Missing { key }) => return RunModeError::NotBuilt { what: key },
                Self::Aux(AuxError::Invalid { field }) => return RunModeError::NotBuilt { what: field },
                Self::Aux(AuxError::Length { .. } | AuxError::Version { .. }) => {
                    return RunModeError::NotBuilt { what: "invalid Linux auxiliary vector encoding" };
                }
            };
            RunModeError::Sys(crate::sys::SysError { call, errno: i32::from(errno.raw()), at: 0, len: 0 })
        }
    }

    pub(super) fn root() -> Result<u64, Failure> {
        #[cfg(target_arch = "aarch64")]
        use blaze_code::tls::aarch64_hosted_root_offset_from_pt_tls as root_offset;
        #[cfg(target_arch = "aarch64")]
        use super::encode_aarch64_root_offset as encode;
        #[cfg(target_arch = "x86_64")]
        use super::{encode_x86_64_root_offset as encode, x86_64_hosted_root_offset_from_pt_tls as root_offset};

        let source = select_auxv_source(blaze_sys::linux::auxv::prctl_get_auxv(&mut []))
            .map_err(|errno| Failure::Aux(AuxError::Prctl(errno)))?;
        let aux = match source {
            AuxvSource::Prctl => Aux::from_prctl(),
            AuxvSource::Proc => Aux::from_proc(),
        }.map_err(Failure::Aux)?;
        let (memsz, align) = aux.pt_tls().ok_or(Failure::Offset(0))?;
        let offset = root_offset(memsz, align).ok_or(Failure::Offset(memsz))?;
        encode(offset).map_err(Failure::Offset)
    }
}

/// Computes the Linux AArch64 descriptor `root` word (slot offset from `tpidr_el0` with
/// [`blaze_code::tls::ROOT_OWN`] set) for a hosted JIT run. One home shared by `blaze-launch-rt`
/// and `blaze-ladder`.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub fn linux_aarch64_hosted_tls_root() -> Result<u64, u64> {
    #[cfg(blaze_stage0_rustc)]
    {
        let tp: u64;
        // SAFETY: reading `tpidr_el0` has no effect; EL0 may read it on Linux, where it is the
        // thread pointer the static TLS block is addressed from.
        unsafe { core::arch::asm!("mrs {}, tpidr_el0", out(reg) tp, options(nomem, nostack, preserves_flags)) };
        // Generated code reconstructs the slot pointer from TP and this offset.
        let root_addr = crate::wide(ROOT.as_ptr().expose_provenance());
        encode_aarch64_root_offset(root_addr.wrapping_sub(tp))
    }
    #[cfg(not(blaze_stage0_rustc))]
    {
        hosted::root().map_err(hosted::Failure::offset)
    }
}

/// Computes the Linux x86-64 descriptor `root` word (signed `%fs:0`-relative slot offset with
/// [`blaze_code::tls::ROOT_OWN`] set) for a hosted JIT run. One home shared by `blaze-launch-rt`
/// and `blaze-ladder`.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn linux_x86_64_hosted_tls_root() -> Result<u64, u64> {
    #[cfg(blaze_stage0_rustc)]
    {
        let tp: u64;
        // SAFETY: `fs:[0]` holds the thread control block's own address on x86-64 Linux (the TCB's
        // first word, as the psABI's TLS layout requires): a read with no effect.
        unsafe { core::arch::asm!("mov {}, qword ptr fs:[0]", out(reg) tp, options(nostack, preserves_flags, readonly)) };
        // Generated code reconstructs the slot pointer from TP and this offset.
        let root_addr = crate::wide(ROOT.as_ptr().expose_provenance());
        encode_x86_64_root_offset(root_addr.wrapping_sub(tp))
    }
    #[cfg(not(blaze_stage0_rustc))]
    {
        hosted::root().map_err(hosted::Failure::offset)
    }
}

/// The descriptor's `root` word on macOS: `key * 8`, the key's TSD slot from `tpidrro_el0 & !7`
/// (rule 45: the private layout pthread_getspecific itself reads, pinned by blaze-emit's
/// `the_direct_tsd_read_equals_pthread_getspecific`).
#[cfg(target_os = "macos")]
fn root_word(key: u64) -> Result<u64, RunModeError> {
    match key.checked_mul(8) {
        Some(offset) if offset & blaze_code::tls::ROOT_OWN == 0 => Ok(offset),
        Some(_) | None => Err(RunModeError::TlsRoot { offset: key }),
    }
}

/// The descriptor's root word relative to the architecture's thread pointer.
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
fn root_word(_key: u64) -> Result<u64, RunModeError> {
    #[cfg(blaze_stage0_rustc)]
    {
        #[cfg(target_arch = "aarch64")]
        let root = linux_aarch64_hosted_tls_root();
        #[cfg(target_arch = "x86_64")]
        let root = linux_x86_64_hosted_tls_root();
        root.map_err(|offset| RunModeError::TlsRoot { offset })
    }
    #[cfg(not(blaze_stage0_rustc))]
    {
        hosted::root().map_err(hosted::Failure::runtime)
    }
}

/// Any other Unix system: the access sequence is AArch64's on macOS or Linux, and x86-64's on Linux.
#[cfg(all(unix, not(any(target_os = "macos", all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))))]
fn root_word(_key: u64) -> Result<u64, RunModeError> {
    Err(RunModeError::NotBuilt { what: "thread-locals off AArch64 macOS/Linux and x86-64 Linux" })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tls_writes_only_accept_the_next_row_word_and_count() {
        let descriptor = 0x1000;
        let row = descriptor + crate::wide(DESC_BYTES);
        let count = descriptor + u64::from(DESC_COUNT.cast_unsigned());
        let word = descriptor + crate::wide(DESCRIPTOR_LEN);
        let mut writes = TlsWrites::new(descriptor);
        let bytes = [0; ROW_BYTES];
        assert!(writes.validate(row, &bytes).is_err());
        writes.begin(word).expect("reserve index");
        assert!(writes.validate(descriptor, &bytes).is_err());
        assert!(writes.validate(row + 1, &bytes).is_err());
        assert!(writes.validate(row, &[0; 8]).is_err());
        assert!(writes.validate(count, &1u64.to_le_bytes()).is_err());
        writes = writes.validate(row, &bytes).expect("row");
        assert!(writes.validate(word + 8, &[0; 8]).is_err());
        writes = writes.validate(word, &[0; 8]).expect("index");
        assert!(writes.validate(count, &2u64.to_le_bytes()).is_err());
        writes = writes.validate(count, &1u64.to_le_bytes()).expect("count");
        writes.begin(word + 8).expect("second index");
        assert!(writes.validate(row, &bytes).is_err());
        writes = writes.validate(row + crate::wide(ROW_BYTES), &bytes).expect("second row");
        assert!(writes.validate(word, &1u64.to_le_bytes()).is_err());
    }

    #[test]
    fn x86_64_hosted_root_offset_matches_pt_tls_layout() {
        let neg = |n: i64| n.cast_unsigned();
        // Pure Rust executable: 0B C TLS + 16B Rust slots (align 16) -> total 16, slot 0 at -16, slot 1 at -8.
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(16, 16), Some(neg(-8)));
        // 16B C TLS + 16B Rust slots (align 16) -> total 32, slot 0 at -16, slot 1 at -8.
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(32, 16), Some(neg(-8)));
        // 16B C TLS + 16B Rust slots (align 32) -> total 32, slot 0 at -16, slot 1 at -8.
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(32, 32), Some(neg(-8)));
        // 8B C TLS + 16B Rust slots = 24B (align 16 or 32) -> total 32, slot 0 at -24, slot 1 at -16.
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(24, 16), Some(neg(-16)));
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(24, 32), Some(neg(-16)));
        // Small alignment clamps to 16.
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(16, 0), Some(neg(-8)));
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(16, 8), Some(neg(-8)));
        // Refusals: 1-slot legacy binary (memsz 8), empty, unaligned, non-power-of-two, overflow.
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(8, 16), None);
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(0, 16), None);
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(17, 16), None);
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(16, 24), None);
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(1u64 << 63, 16), None);
        assert_eq!(x86_64_hosted_root_offset_from_pt_tls(16, 1u64 << 63), None);
    }

    #[test]
    fn encode_root_offsets_refuse_bit63_underflow_issue_3161() {
        // Issue #3161 exact failure value: heap-allocated `ROOT` below `tpidr_el0` on Linux ARM64
        // produced `0xfffffffff9292150` (bit 63 set), which `and_clear_bit63` cannot represent.
        assert_eq!(encode_aarch64_root_offset(0xffff_ffff_f929_2150), Err(0xffff_ffff_f929_2150));
        assert_eq!(encode_aarch64_root_offset(blaze_code::tls::ROOT_OWN), Err(blaze_code::tls::ROOT_OWN));
        assert_eq!(encode_aarch64_root_offset(24), Ok(24 | blaze_code::tls::ROOT_OWN));

        // x86-64: valid negative PT_TLS offsets round-trip through `shl 1; sar 1`, while offsets
        // whose bit 62 != bit 63 are refused.
        let neg8 = (-8i64).cast_unsigned();
        let encoded = encode_x86_64_root_offset(neg8).expect("valid negative PT_TLS offset");
        assert_ne!(encoded & blaze_code::tls::ROOT_OWN, 0);
        assert_eq!(((encoded << 1).cast_signed() >> 1).cast_unsigned(), neg8);
        assert_eq!(encode_x86_64_root_offset(1u64 << 62), Err(1u64 << 62));
        assert_eq!(encode_x86_64_root_offset(blaze_code::tls::ROOT_OWN), Err(blaze_code::tls::ROOT_OWN));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn auxv_source_selection_handles_pre_6_4_and_docker_seccomp() {
        assert!(matches!(select_auxv_source(Ok(736)), Ok(AuxvSource::Prctl)));
        assert!(matches!(select_auxv_source(Err(blaze_sys::Errno::Inval)), Ok(AuxvSource::Proc)));
        assert!(matches!(select_auxv_source(Err(blaze_sys::Errno::Perm)), Ok(AuxvSource::Proc)));
        assert!(matches!(select_auxv_source(Err(blaze_sys::Errno::Acces)), Ok(AuxvSource::Proc)));
        assert!(matches!(select_auxv_source(Err(blaze_sys::Errno::NoSys)), Ok(AuxvSource::Proc)));
        assert!(matches!(select_auxv_source(Err(blaze_sys::Errno::Fault)), Err(blaze_sys::Errno::Fault)));
    }

    #[cfg(any(target_os = "macos", all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))]
    #[test]
    fn native_thread_key_gives_valid_per_thread_root_slot() {
        extern "C" fn noop_ender(_table: *mut core::ffi::c_void) {}
        let ender: extern "C" fn(*mut core::ffi::c_void) = noop_ender;
        // SAFETY: the test destructor is a thin C function pointer.
        let pending = native_thread_key(unsafe { crate::fn_address(ender) }).expect("native_thread_key succeeds");
        let tk = pending.release();

        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        let slot_addr = {
            assert_ne!(tk.root & blaze_code::tls::ROOT_OWN, 0, "Linux sets ROOT_OWN");
            let offset = tk.root & !blaze_code::tls::ROOT_OWN;
            assert_eq!(offset & blaze_code::tls::ROOT_OWN, 0, "cleared offset never uses bit 63");

            let tp: u64;
            // SAFETY: reading `tpidr_el0` has no effect on Linux AArch64.
            unsafe { core::arch::asm!("mrs {}, tpidr_el0", out(reg) tp, options(nomem, nostack, preserves_flags)) };
            tp.checked_add(offset).expect("AArch64 hosted slot address overflow")
        };

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        let slot_addr = {
            assert_ne!(tk.root & blaze_code::tls::ROOT_OWN, 0, "Linux sets ROOT_OWN");
            let offset = ((tk.root << 1).cast_signed() >> 1).cast_unsigned();
            let tp: u64;
            // SAFETY: `fs:[0]` holds the TCB self-pointer on Linux x86-64.
            unsafe { core::arch::asm!("mov {}, qword ptr fs:[0]", out(reg) tp, options(nostack, preserves_flags, readonly)) };
            tp.checked_add_signed(offset.cast_signed()).expect("x86-64 hosted slot address overflow")
        };

        #[cfg(target_os = "linux")]
        {
            let addr = usize::try_from(slot_addr).expect("64-bit address");
            assert_ne!(addr, 0);
            assert_eq!(addr % 8, 0);
            #[cfg(blaze_stage0_rustc)]
            let slot = {
                assert_eq!(addr, ROOT.as_ptr().addr());
                ROOT.as_ptr()
            };
            #[cfg(not(blaze_stage0_rustc))]
            let slot = core::ptr::with_exposed_provenance_mut::<*mut u8>(addr);
            let mut marker = 0u8;
            let probe = &raw mut marker;
            // SAFETY: stage 0 uses the Cell's own pointer. In a Blaze executable
            // the loader supplies the zero-initialized second PT_TLS root word,
            // located by the validated ELF layout and this thread's TP above.
            // Only this thread accesses its aligned slot. No calls into hosted
            // code or assertions intervene before the original pointer is restored.
            let observed = unsafe {
                let prev = slot.read_volatile();
                slot.write_volatile(probe);
                let read_back = slot.read_volatile();
                slot.write_volatile(prev);
                read_back
            };
            assert_eq!(observed, probe);
        }

        #[cfg(target_os = "macos")]
        {
            assert_eq!(tk.root, tk.key * 8);
            assert_eq!(tk.root & blaze_code::tls::ROOT_OWN, 0);
        }

        #[cfg(target_os = "macos")]
        blaze_sys::posix::thread::key_delete(tk.key).expect("delete test TLS key");
        #[cfg(target_os = "linux")]
        {
            let key = blaze_sys::posix::thread::pthread_key_t::try_from(tk.key).expect("native key round trip");
            // SAFETY: `tk.key` was created above and no thread holds a value under it.
            assert_eq!(unsafe { blaze_sys::posix::thread::pthread_key_delete(key) }, 0);
        }
    }
}
