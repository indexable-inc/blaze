//! Thread-locals by index on the run path (docs: /Volumes/Projects/blaze-int-1112-notes/port27/
//! tempo-run/THREADS.md, design D2; the getter, the ender and the access sequence are
//! blaze-build's `tls::index` and blaze-emit's `pass/tls_index.rs`).
//!
//! Why not one block per thread: under bottom.md 11 a function's code is placed on its first
//! call, so a thread-local first named by a record placed later would have no offset in a block
//! every running thread already allocated, and a block cannot move (`LocalKey::with` hands out
//! `&T` into it). So each thread-local gets an INDEX, numbered by the run ([`TlsVars::index_of`]):
//! a code word naming a thread-local holds its index, and a thread's table holds one pointer per
//! index to that thread's copy, made from the thread-local's row on first touch.
//!
//! What this file makes for a run:
//! - [`TlsVars`]: the numbering. The ladder's whole-program run numbers every thread-local in
//!   item-key order before any body is emitted (run.rs `static_image`), so the descriptor is
//!   written whole at load and the bodies only look indices up. The index is in no key and no
//!   record: a record names a thread-local by symbol (`Space::Tls`).
//! - [`TlsVars::image_parts`]: the descriptor static (D2's 40 bytes, then its rows) and each
//!   thread-local's template, an immutable static under a key derived from the thread-local's
//!   own ([`template_key`]); a row's `init` word is relocated to its template.
//! - [`create_key`]: the run's pthread key, with the ender (the LIR ender's slot thunk) as the
//!   key's destructor, and the descriptor's `root`.
//! - [`RecordRun::ender`]: the ender's code record for the record walk, beside the getter's.
//!
//! The rows are reserved as `cap = count` here, the form D2 gives `export`: a whole-program run
//! places every body before the entry runs, so no thread-local is numbered after the image is
//! written. The lazily placing run (D2's control thread) reserves `tls::index::CAP` rows instead.

#![blaze::host_glue]

use std::alloc::Global;

use blaze_build::data::{DataAlloc, DataError, DataRecord, DataReloc, DataTarget};
use blaze_build::tls::index;
use blaze_build::tls::{SelfPointer, TlsError};
use blaze_code::record::Symbol;
use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use blaze_typeck::ItemKey;

use crate::code_records::{Callee, CodeRecordError, EncodedRecord, InstanceNames, KeyParts, RecordRun, make_entry};
use crate::guarded::{Covariant, OwnedVec, guard};
use crate::place::PlaceError;
use crate::run::RunError;
use crate::seam::FrontEnd;

/// The domain of a thread-local's template key: stepped when the template's form changes.
const TEMPLATE_DOMAIN: &str = "blaze-ladder thread-local template static 1";

/// The domain of the ender's symbol: one ender a program.
const ENDER_SYMBOL_DOMAIN: &str = "blaze-ladder thread-local ender symbol 1";

/// The domain of the ender's body digest: stepped when blaze-build's `tls::index::ender`
/// changes, as the getter's `GETTER_DOMAIN` is for `tls::index::getter`.
const ENDER_DOMAIN: &str = "blaze-ladder thread-local ender body 1";

/// How a walk's [`crate::code_records::Met`] names the thread-local ender.
pub const ENDER_NAME: &str = "the thread-local ender";

/// The run's numbering of its thread-locals: `order[i]` is the thread-local of index `i`.
pub(crate) struct TlsVars {
    order: Covariant<'static, CapVec<ItemKey>>,
}

impl TlsVars {
    pub(crate) fn new() -> TlsVars {
        TlsVars { order: Covariant::new(CapVec::new(), Alloc::global()) }
    }

    /// How many thread-locals are numbered: the descriptor's `count` once
    /// [`image_parts`](TlsVars::image_parts) wrote it.
    pub(crate) fn len(&self) -> u32 {
        // Only index_of pushes, and it refuses the next key at CAP.
        const _: () = assert!(index::CAP <= (1u64 << u32::BITS) - 1);
        u32::try_from(self.order.len()).unwrap_or(u32::MAX)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    /// The index of thread-local `key`: the one it was given, else the next, numbered on this
    /// first ask. Past `tls::index::CAP` thread-locals a typed refusal naming `key`.
    pub(crate) fn index_of(&mut self, key: ItemKey) -> Result<u32, RunError> {
        let cap = RunError::TlsCap { thread_local: key, cap: index::CAP };
        if let Some(at) = self.order.iter().position(|&k| k == key) {
            return u32::try_from(at).map_err(|_| cap);
        }
        let next = u32::try_from(self.order.len()).map_err(|_| RunError::TlsCap { thread_local: key, cap: index::CAP })?;
        if u64::from(next) >= index::CAP {
            return Err(cap);
        }
        with alloc = self.order.get().1 {
            self.order.push(key);
        }
        Ok(next)
    }

    /// The descriptor static of the numbered thread-locals and their templates: each thread-local's
    /// evaluated record (from `values` or the front end's `static_records`) becomes a template
    /// static under [`template_key`], and the descriptor's row of index `i` points at the
    /// template of `order[i]`. Refused by name: a numbered thread-local with no record, one with
    /// two, a template that points into itself.
    pub(crate) fn image_parts<P: FrontEnd>(
        &self,
        program: &P,
        values: &[(ItemKey, DataRecord<Global>)],
    ) -> Result<(DataRecord<Global>, OwnedVec<'static, (ItemKey, DataRecord<Global>)>), RunError> {
        let alloc = Alloc::global();
        let mut found = guard(CapVec::new(), alloc);
        with alloc = alloc {
            for (key, record) in values.iter().chain(program.static_records()) {
                if program.static_item(*key).is_some_and(|s| s.thread_local) {
                    found.0.push((*key, record));
                }
            }
        }
        found.0.sort_unstable_by_key(|f| f.0);
        for (left, right) in found.0.iter().zip(found.0.iter().skip(1)) {
            if left.0 == right.0 {
                return Err(data_error(DataError::Twice { static_: left.0 }));
            }
        }
        self.parts_of(found.0.as_slice())
    }

    /// [`image_parts`](TlsVars::image_parts) over the thread-locals' records, sorted by key and
    /// each key once.
    fn parts_of(
        &self,
        found: &[(ItemKey, &DataRecord<Global>)],
    ) -> Result<(DataRecord<Global>, OwnedVec<'static, (ItemKey, DataRecord<Global>)>), RunError> {
        let count = u64::from(self.len());
        // index_of caps the table at 65,536 rows of 32 bytes, including the final init word.
        let row_bytes = index::ROW_BYTES;
        let mut head = DataAlloc { bytes: Default::default(), align: 3, mutable: true, relocs: Default::default() };
        // Placement relocates vars and create_key fills key and root.
        head.bytes.extend_from_slice(&blaze_code::tls::descriptor(0, 0, count, count, 0));
        let vars = u32::try_from(index::DESC_VARS).map_err(|_| data_error(DataError::TooLarge))?;
        head.relocs.push(DataReloc { offset: vars, target: DataTarget::Local(1) });
        // Written once here, before any body that names an index runs: the rows are immutable.
        let mut rows = DataAlloc { bytes: Default::default(), align: 3, mutable: false, relocs: Default::default() };
        rows.bytes.reserve(self.order.len() * row_bytes);
        let mut templates = OwnedVec::with_capacity_in(self.order.len(), Alloc::global());
        let init = usize::try_from(index::ROW_INIT).map_err(|_| data_error(DataError::TooLarge))?;
        for (n, &key) in self.order.iter().enumerate() {
            let Ok(at) = found.binary_search_by_key(&key, |f| f.0) else {
                return Err(data_error(DataError::NoStatic { static_: key }));
            };
            let record = found.get(at).ok_or_else(|| data_error(DataError::NoStatic { static_: key }))?;
            let template = template_of(key, record.1)?;
            // template_of checked a nonempty record with alignment at most 4 KiB.
            // The slice length fits isize, so var_row's allocation rounding fits u64.
            let root = template.allocs.first().ok_or_else(|| data_error(DataError::Empty))?;
            let size = u64::try_from(root.bytes.len()).map_err(|_| data_error(DataError::TooLarge))?;
            // At least a pointer's alignment: macOS's `aligned_alloc` refuses less (EINVAL).
            let align = 1u64 << root.align.max(3);
            rows.bytes.extend_from_slice(&index::var_row(size, align, 0, size));
            let offset = n * row_bytes + init;
            let offset = u32::try_from(offset).map_err(|_| data_error(DataError::TooLarge))?;
            rows.relocs.push(DataReloc { offset, target: DataTarget::Static(template_key(key)) });
            templates.push_in((template_key(key), template));
        }
        let mut desc = DataRecord { allocs: Default::default() };
        desc.allocs.push(head);
        desc.allocs.push(rows);
        desc.check().map_err(data_error)?;
        Ok((desc, templates))
    }
}

fn data_error(error: DataError) -> RunError {
    RunError::Tls { error: TlsError::Data(error) }
}

/// The key of thread-local `key`'s template static: derived from its own, so no item of the
/// program has it (the image refuses two records under one key, `DataError::Twice`).
fn template_key(key: ItemKey) -> ItemKey {
    ItemKey(ContentId::of(TEMPLATE_DOMAIN, &key.0.to_le_bytes()).fingerprint().0)
}

/// Thread-local `key`'s evaluated record as its template: the same allocations, the value's
/// immutable (only `memcpy`'d from). A relocation to the value itself (`Local(0)`) would point
/// every thread's copy at the template: refused (`TlsError::SelfPointer`), as E1 refused it.
fn template_of(key: ItemKey, record: &DataRecord<Global>) -> Result<DataRecord<Global>, RunError> {
    record.check().map_err(data_error)?;
    let mut out = DataRecord { allocs: Default::default() };
    for (n, alloc) in record.allocs.iter().enumerate() {
        if alloc.relocs.iter().any(|r| r.target == DataTarget::Local(0)) {
            return Err(RunError::Tls { error: TlsError::SelfPointer(SelfPointer { static_: key }) });
        }
        out.allocs.push(DataAlloc {
            bytes: alloc.bytes.to_vec_in(Global),
            align: alloc.align,
            mutable: alloc.mutable && n != 0,
            relocs: alloc.relocs.to_vec_in(Global),
        });
    }
    Ok(out)
}

/// The descriptor's `root` word: macOS `key * 8` (the key's TSD slot from `tpidrro_el0 & !7`,
/// rule 45, pinned by blaze-emit's `the_direct_tsd_read_equals_pthread_getspecific`).
#[cfg(target_os = "macos")]
fn root_word(key: u64) -> Result<u64, u64> {
    match key.checked_mul(8) {
        Some(offset) if offset & index::ROOT_OWN == 0 => Ok(offset),
        Some(offset) => Err(offset),
        None => Err(key),
    }
}

/// The descriptor's `root` word: Linux AArch64 static `PT_TLS` hosted-run slot offset from
/// `tpidr_el0` with `ROOT_OWN` set (shared with `blaze-launch-rt`).
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
fn root_word(_key: u64) -> Result<u64, u64> {
    blaze_launch_rt::run_mode::linux_aarch64_hosted_tls_root()
}

/// The descriptor's `root` word: Linux x86-64 static `PT_TLS` hosted-run slot offset from
/// `fs:[0]` (negative: the static TLS block is below the thread pointer) with `ROOT_OWN` set
/// (shared with `blaze-launch-rt`).
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn root_word(_key: u64) -> Result<u64, u64> {
    blaze_launch_rt::run_mode::linux_x86_64_hosted_tls_root()
}

/// Creates the run's thread-local key in the descriptor static at `desc` (its `key` word), with
/// the function at `ender` (the ender's slot thunk) as the key's destructor, then writes the
/// descriptor's `root`. Called once on the control thread after placement and before the
/// entry runs, so no thread of the program reads the descriptor yet.
///
/// # Safety
/// Except for the rejected zero ender, supply a live `extern "C" fn(*mut c_void)`
/// that accepts the run's thread tables and remains callable until pthread can no
/// longer invoke it. Supply exclusive, initialized, writable, 8-aligned `TlsDesc`
/// storage of `index::DESC_BYTES` bytes. Publish only after success and keep it live
/// without conflicting accesses throughout the run and all thread destructors.
#[cfg(any(target_os = "macos", all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))]
pub unsafe fn create_key(desc: u64, ender: u64) -> Result<(), PlaceError> {
    let Ok(ender) = usize::try_from(ender) else { return Err(PlaceError::NoEnder) };
    if ender == 0 {
        return Err(PlaceError::NoEnder);
    }
    let desc = usize::try_from(desc).map_err(|_| PlaceError::NoDescriptor)?;
    if desc == 0 || desc % 8 != 0 || desc.checked_add(index::DESC_BYTES).is_none() {
        return Err(PlaceError::NoDescriptor);
    }
    type PthreadDtor = unsafe extern "C" fn(*mut core::ffi::c_void);
    const {
        assert!(size_of::<PthreadDtor>() == size_of::<usize>(), "pthread destructor is one address");
        assert!(align_of::<PthreadDtor>() == align_of::<usize>(), "pthread destructor has pointer alignment");
        assert!(index::DESC_KEY == 0 && index::DESC_ROOT == 8);
    }
    // SAFETY: the caller owns this entire initialized descriptor exclusively
    // until publication. The checked address range fits in one host pointer.
    let bytes = unsafe { &mut *(desc as *mut [u8; index::DESC_BYTES]) };
    let (key_word, rest) = bytes.as_mut_slice().split_first_chunk_mut::<8>().ok_or(PlaceError::NoDescriptor)?;
    let (root_slot, _) = rest.split_first_chunk_mut::<8>().ok_or(PlaceError::NoDescriptor)?;
    // SAFETY: the caller guarantees a nonzero ender is a live C destructor.
    // The assertions above establish the size and alignment of the read.
    let destructor: PthreadDtor = unsafe { core::ptr::read(core::ptr::addr_of!(ender).cast::<PthreadDtor>()) };
    let mut key: blaze_sys::posix::thread::pthread_key_t = 0;
    // SAFETY: pthread writes one native key to this local and retains only
    // the destructor, which the caller keeps live for every invocation.
    let errno = unsafe { blaze_sys::posix::thread::pthread_key_create(&mut key, Some(destructor)) };
    if errno != 0 {
        return Err(PlaceError::TlsKey { errno });
    }
    let root = match root_word(u64::from(key)) {
        Ok(root) => root,
        Err(offset) => {
            // SAFETY: the key was created above and no thread has a value under it yet.
            let errno = unsafe { blaze_sys::posix::thread::pthread_key_delete(key) };
            if errno != 0 {
                return Err(PlaceError::TlsRootCleanup { offset, errno });
            }
            return Err(PlaceError::TlsRoot { offset });
        }
    };
    // Linux pthread_key_t is only 32 bits. Initialize the whole word on both hosts.
    *key_word = u64::from(key).to_le_bytes();
    *root_slot = root.to_le_bytes();
    Ok(())
}

/// Targets without the indexed TLS pthread/TP sequence refuse placement.
///
/// # Safety
/// As on supported hosts, pass exclusive, initialized, writable, 8-aligned
/// `TlsDesc` storage and a C thread-table destructor live through thread exit.
#[cfg(not(any(target_os = "macos", all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))))]
pub unsafe fn create_key(_desc: u64, _ender: u64) -> Result<(), PlaceError> {
    Err(PlaceError::NotThisMachine)
}

/// The program's thread-local ender function: one a program.
pub fn tls_ender_symbol() -> Symbol {
    Symbol(ContentId::of(ENDER_SYMBOL_DOMAIN, &[]).0)
}

/// The ender's own key parts: as the getter's (code_records.rs `getter_parts`), made by
/// blaze-build's `tls::index::ender` from no text: its body digest is that generator's form
/// ([`ENDER_DOMAIN`]) and the C functions it calls (`ENDER_IMPORTS`); no ground facts.
pub fn ender_parts() -> KeyParts {
    let mut body = Hasher::new(ENDER_DOMAIN);
    for name in index::ENDER_IMPORTS {
        body.part(name.as_bytes());
    }
    let mut ground = Hasher::new(ENDER_DOMAIN);
    ground.part(b"no ground facts");
    KeyParts { symbol: tls_ender_symbol(), body: body.finish(), ground: ground.finish() }
}

/// The ender's entry: its LIR emitted with its calls named as the C functions they are,
/// declaring no instance. Keep the buffer written by `blaze_tier::record::encode`
/// intact for the CLI emission window.
pub fn make_ender_entry<'a>(isa: blaze_emit::Isa, alloc: Alloc<'a>) -> Result<EncodedRecord<'a>, CodeRecordError> {
    let func = index::ender(alloc).map_err(CodeRecordError::Ender)?;
    let funcs = index::ENDER_IMPORTS.map(Callee::C);
    let names = InstanceNames { funcs: &funcs, statics: &[], c_statics: &[], vtables: &[], tls: &[] };
    let mut declared = Covariant::new(CapVec::new(), alloc);
    make_entry(func.verified(), &names, crate::front2::builtins_shim::Routines::NONE, &mut declared, isa, alloc)
}

impl RecordRun<'_> {
    /// The thread-local ender's entry ([`ender_parts`]): found in the store, or made and put;
    /// met as [`ENDER_NAME`]. Nothing calls it by a site: the run's key names it as its
    /// destructor ([`create_key`]). `alloc` is the caller's scratch for the entry until it is
    /// put.
    pub fn ender(&mut self, alloc: Alloc<'_>) -> Result<(), CodeRecordError> {
        // The one find-or-make of the run's special records (run/special.rs).
        self.special(crate::run::special::Special::Ender, alloc)
    }
}

#[cfg(test)]
mod tests;
