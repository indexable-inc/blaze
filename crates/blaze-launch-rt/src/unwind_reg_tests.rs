//! unwind_reg.rs's tests: the finder finds a pc's record (and nothing past it), the registry
//! refuses what would make a lookup wrong, and a placed record that a panic unwinds through runs
//! its landing pad and the panic reaches `catch_unwind` above it.

use std::sync::Arc;

use blaze_core::lock::Lock;
use blaze_own::cap;

use super::{RegError, Registry, RunRegistry, Span, active, find, insert, remove};
use crate::sys::Code;
use crate::unwind::code_area;

static INSTALLED: Lock<()> = Lock::new("unwind_reg::tests", ());

/// Place a leaf with a plain frame. Keep its real, zero-terminated entry alive across runs
/// so Linux can register and deregister the same bytes through libgcc.
fn place_leaf(area: &mut Code, offset: usize) -> (crate::guarded::Guarded<'static, cap::Vec<u8>>, Span) {
    #[cfg(target_arch = "aarch64")]
    let bytes = [
        0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, // stp x29, x30, [sp, #-16]!; mov x29, sp
        0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6, // ldp x29, x30, [sp], #16; ret
    ];
    #[cfg(target_arch = "x86_64")]
    let bytes = [0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3]; // push rbp; mov rbp, rsp; pop rbp; ret
    area.write(offset, &bytes).expect("place leaf");
    let code_lo = crate::wide(area.base() + offset);
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut record = blaze_tier::Emitted::new_in(alloc);
        record.is_x86_64 = cfg!(target_arch = "x86_64");
        record.code.extend_from_slice(&bytes);
        record.unwind_frame = Some(blaze_code::unwind::Frame::PLAIN);
        let mut eh = crate::guarded::guard(cap::Vec::with_capacity(256), alloc);
        let eh_at = crate::wide(eh.as_slice().as_ptr().expose_provenance());
        let at = blaze_code::eh::Placed { entry_at: eh_at, code_at: code_lo, personality: None };
        let made = super::eh_bytes(&record, at, &mut eh.get_mut().0).expect("leaf entry");
        assert_eq!(crate::wide(eh.as_slice().as_ptr().expose_provenance()), eh_at);
        (eh, Span { code_lo, code_hi: code_lo + crate::wide(bytes.len()), eh_at, eh_len: made.eh_len, id: 0 })
    }
}

#[test]
fn sequential_runs_reuse_the_same_addresses_without_retaining_entries() {
    let _serial = INSTALLED.lock();
    let mut area = code_area();
    let (_eh, mut leaf) = place_leaf(&mut area, 0);
    let pc = leaf.code_lo + 4;
    for id in 1..=4 {
        leaf.id = id;
        assert_eq!(active::lookup(pc), None);
        let run = RunRegistry::install(1, blaze_own::testing::heap().shared()).expect("install run");
        let weak = Arc::downgrade(&run);
        let mut writer = run.writer().expect("writer");
        // SAFETY: area and _eh precede the run and stay unchanged until it drops. No thread
        // executes the leaf, including when the run guard drops during unwinding.
        unsafe { writer.add(leaf) }.expect("register leaf");
        drop(writer);
        assert_eq!(active::lookup(pc), Some(leaf));
        if id == 2 {
            let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                let _run = run;
                panic!("unwind out of an installed run");
            }));
            assert!(caught.is_err());
        } else {
            drop(run);
        }
        assert_eq!(active::lookup(pc), None);
        assert!(weak.upgrade().is_none(), "run registry retained after teardown");
        #[cfg(target_os = "macos")]
        assert!(super::macos::call_find(pc).is_none());
    }
}

#[test]
fn dropping_an_older_run_preserves_the_other_runs_entries() {
    let _serial = INSTALLED.lock();
    let mut area = code_area();
    let (_first_eh, first) = place_leaf(&mut area, 0);
    let (_second_eh, second) = place_leaf(&mut area, 64);
    let older = RunRegistry::install(1, blaze_own::testing::heap().shared()).expect("first run");
    let newer = RunRegistry::install(1, blaze_own::testing::heap().shared()).expect("overlapping run");
    for (run, leaf) in [(&older, first), (&newer, second)] {
        let mut writer = run.writer().expect("independent writer");
        // SAFETY: the two leaves occupy disjoint ranges, never execute, and both the code and
        // their entry buffers outlive both registrations, even on an assertion failure.
        unsafe { writer.add(leaf) }.expect("register leaf");
    }
    assert_eq!(active::lookup(first.code_lo), Some(first));
    assert_eq!(active::lookup(second.code_lo), Some(second));
    let writer = older.writer().expect("reacquire older writer");
    drop(older);
    assert_eq!(active::lookup(first.code_lo), Some(first), "the writer still owns its run");
    std::thread::scope(|scope| {
        // The newer run stays searchable while the older node is unlinked and freed.
        let reader = scope.spawn(|| {
            for _ in 0..256 {
                assert_eq!(active::lookup(second.code_lo), Some(second));
                assert_eq!(active::lookup(first.code_hi), None);
            }
        });
        drop(writer);
        reader.join().expect("concurrent unwind lookup");
    });
    assert_eq!(active::lookup(first.code_lo), None);
    assert_eq!(active::lookup(second.code_lo), Some(second));
    drop(newer);
    assert_eq!(active::lookup(second.code_lo), None);
}

#[test]
fn failed_publication_drops_only_the_successfully_registered_entries() {
    let _serial = INSTALLED.lock();
    let mut area = code_area();
    let (_eh, leaf) = place_leaf(&mut area, 0);
    let publish = || -> Result<(), RegError> {
        let run = RunRegistry::install(1, blaze_own::testing::heap().shared())?;
        let mut writer = run.writer()?;
        // SAFETY: the mapping and entry outlive this closure. The second add is
        // rejected before OS registration and no thread executes the leaf.
        unsafe { writer.add(leaf) }?;
        // SAFETY: same live leaf and entry as above.
        unsafe { writer.add(leaf) }?;
        Ok(())
    };
    assert!(matches!(publish(), Err(RegError::Overlaps { .. })));
    assert_eq!(active::lookup(leaf.code_lo), None);
}

fn span(code_lo: u64, code_hi: u64) -> Span {
    Span { code_lo, code_hi, eh_at: code_lo + 0x10_0000, eh_len: 40, id: code_lo }
}

/// rule 45: the private-by-convention finder registration resolves in this process's libunwind.
/// Prints "unwind_reg: __unw_add_find_dynamic_unwind_sections resolves". Fails on a system
/// without it, where `install` refuses with `RegError::Missing` (never another route).
#[cfg(target_os = "macos")]
#[test]
fn the_dynamic_sections_finder_exists() {
    use blaze_sys::posix::thread::{RTLD_DEFAULT, symbol};

    // SAFETY: `dlsym` with `RTLD_DEFAULT` and a NUL-ended name only reads the name.
    let found = unsafe { symbol(RTLD_DEFAULT, c"__unw_add_find_dynamic_unwind_sections") };
    assert!(found.is_some(), "{}", RegError::Missing { symbol: super::FINDER_SYMBOL });
    println!("unwind_reg: {} resolves", super::FINDER_SYMBOL);
}

/// The lookup over sorted spans: a pc at a record's first byte and last byte finds it; its end,
/// a gap and a pc below everything find nothing; an overlapping or empty span is refused (a
/// lookup over overlapping spans could answer with the wrong entry: the planted case); a full
/// array is refused rather than grown; a removed span is no longer found. Prints "unwind_reg:
/// the finder finds a pc's row".
#[test]
fn the_finder_finds_a_pcs_row() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut spans = crate::guarded::guard(cap::Vec::with_capacity(3), alloc);
        insert(&mut spans.get_mut().0, span(0x2000, 0x2040)).expect("first");
        insert(&mut spans.get_mut().0, span(0x1000, 0x1100)).expect("second, before the first");
        insert(&mut spans.get_mut().0, span(0x3000, 0x3004)).expect("third");
        assert_eq!(find(spans.as_slice(), 0x1000).map(|s| s.code_lo), Some(0x1000));
        assert_eq!(find(spans.as_slice(), 0x10ff).map(|s| s.code_lo), Some(0x1000));
        assert_eq!(find(spans.as_slice(), 0x1100), None, "a record's end is not in it");
        assert_eq!(find(spans.as_slice(), 0x1800), None, "a gap");
        assert_eq!(find(spans.as_slice(), 0x0fff), None, "below every record");
        assert_eq!(find(spans.as_slice(), 0x2020).map(|s| s.eh_at), Some(0x2000 + 0x10_0000));
        assert_eq!(find(spans.as_slice(), 0x3003).map(|s| s.code_lo), Some(0x3000));
        assert_eq!(find(spans.as_slice(), u64::MAX), None);
        // Planted: an overlap with either neighbour, and an empty span.
        assert_eq!(insert(&mut spans.get_mut().0, span(0x10f0, 0x1200)), Err(RegError::Overlaps { code_lo: 0x10f0, other_lo: 0x1000 }));
        assert_eq!(insert(&mut spans.get_mut().0, span(0x1f00, 0x2001)), Err(RegError::Overlaps { code_lo: 0x1f00, other_lo: 0x2000 }));
        assert_eq!(insert(&mut spans.get_mut().0, span(0x5000, 0x5000)), Err(RegError::Empty { code_lo: 0x5000, code_hi: 0x5000 }));
        assert_eq!(insert(&mut spans.get_mut().0, span(0x6000, 0x6010)), Err(RegError::Full { cap: 3 }));
        assert_eq!(remove(&mut spans.get_mut().0, 0x2000).map(|s| s.code_hi), Ok(0x2040));
        assert_eq!(find(spans.as_slice(), 0x2020), None);
        assert_eq!(remove(&mut spans.get_mut().0, 0x2000), Err(RegError::NotRegistered { code_lo: 0x2000 }));
    }

    // The registry gives the same answers through its two sides, edit after edit.
    let registry = Registry::new_in(4, blaze_own::testing::heap().shared()).expect("registry");
    let mut writer = registry.writer().expect("the one writer");
    assert_eq!(registry.writer().err(), Some(RegError::WriterTaken));
    // The registry's own edit (what `add` and `remove` run before telling the system): these
    // spans name no real entry, so they are never told to an unwinder.
    for (lo, hi) in [(0x2000, 0x2040), (0x1000, 0x1100), (0x3000, 0x3004)] {
        writer.add_table(span(lo, hi)).expect("add");
    }
    assert_eq!(registry.lookup(0x10ff).map(|s| s.code_lo), Some(0x1000));
    assert_eq!(registry.lookup(0x2040), None);
    assert_eq!(registry.lookup(0x3000).map(|s| s.code_lo), Some(0x3000));
    writer.remove_table(0x1000).expect("remove");
    assert_eq!(registry.lookup(0x1000), None);
    assert_eq!(registry.lookup(0x2000).map(|s| s.code_lo), Some(0x2000));
    assert_eq!(registry.missed(), 0);
    drop(writer);
    assert!(registry.writer().is_ok(), "the writer is given back on drop");
    println!("unwind_reg: the finder finds a pc's row");
}

#[cfg(all(unix, target_arch = "aarch64"))]
mod placed {
    use core::ffi::{c_int, c_void};
    use core::sync::atomic::{AtomicUsize, Ordering};

    use blaze_code::eh::Placed;
    use blaze_code::unwind::{Action, Frame, Row};
    use blaze_own::cap::Vec;
    use blaze_tier::Emitted;

    use super::super::{Registry, RunRegistry, Span, eh_bytes};

    /// The LSDA address the personality was handed for the placed frame.
    static LSDA_SEEN: AtomicUsize = AtomicUsize::new(0);

    // SAFETY: These are the AArch64 Itanium unwinder context accessors.
    unsafe extern "C" {
        fn _Unwind_GetIP(context: *mut c_void) -> usize;
        fn _Unwind_GetRegionStart(context: *mut c_void) -> usize;
        fn _Unwind_GetLanguageSpecificData(context: *mut c_void) -> *mut c_void;
        fn _Unwind_SetIP(context: *mut c_void, ip: usize);
        fn _Unwind_SetGR(context: *mut c_void, reg: c_int, value: usize);
    }

    // SAFETY: Resume consumes the current exception and unwinds past the caller.
    unsafe extern "C-unwind" {
        fn _Unwind_Resume(exception: *mut c_void) -> !;
    }

    const SEARCH_PHASE: c_int = 1;
    const INSTALL_CONTEXT: c_int = 7;
    const CONTINUE_UNWIND: c_int = 8;
    /// The landing pad's offset in the placed code.
    const LANDING: u32 = 20;

    /// The placed record's personality routine: the test's own, so the test does not depend on
    /// the name rustc gives std's. Search phase: no handler here. Cleanup phase at the call at 8:
    /// land at [`LANDING`] with the exception in x0 (what `_Unwind_Resume` is given); anywhere
    /// else (the call of `_Unwind_Resume`, a row with no landing): go on.
    // SAFETY: The unwinder supplies the live exception and writable context
    // for the placed frame with the landing pad at LANDING.
    unsafe extern "C" fn personality(_version: c_int, actions: c_int, _class: u64, exception: *mut c_void, context: *mut c_void) -> c_int {
        if actions & SEARCH_PHASE != 0 {
            return CONTINUE_UNWIND;
        }
        // SAFETY: `context` is the unwinder's for this frame, valid during the call.
        let (ip, start, lsda) = unsafe { (_Unwind_GetIP(context), _Unwind_GetRegionStart(context), _Unwind_GetLanguageSpecificData(context)) };
        let call = ip.wrapping_sub(start).wrapping_sub(1);
        if !(8..12).contains(&call) {
            return CONTINUE_UNWIND;
        }
        LSDA_SEEN.store(lsda.expose_provenance(), Ordering::SeqCst);
        // SAFETY: as above; x0 and x1 are the landing pad's inputs, the IP its address.
        unsafe {
            _Unwind_SetGR(context, 0, exception.expose_provenance());
            _Unwind_SetGR(context, 1, 0);
            _Unwind_SetIP(context, start + blaze_own::blaze_int::idx(LANDING));
        }
        INSTALL_CONTEXT
    }

    extern "C-unwind" fn boom() {
        panic!("a panic below a placed record (unwind_reg_tests.rs)");
    }

    /// The placed function, `fn(f: extern "C-unwind" fn())`: it calls `f` with a cleanup row
    /// landing at 20, where it sets the caller’s private byte and resumes the unwind.
    fn code(landed: u64, resume: u64) -> [u8; 64] {
        let words: [u32; 12] = [
            0xA9BF_7BFD, // 0: stp x29, x30, [sp, #-16]!
            0x9100_03FD, // 4: mov x29, sp
            0xD63F_0000, // 8: blr x0              (row: cleanup, landing 20)
            0xA8C1_7BFD, // 12: ldp x29, x30, [sp], #16
            0xD65F_03C0, // 16: ret
            0x5800_00E9, // 20: ldr x9, #48        (the landing: &landed)
            0x5280_002A, // 24: mov w10, #1
            0x3900_012A, // 28: strb w10, [x9]
            0x5800_00D0, // 32: ldr x16, #56       (_Unwind_Resume)
            0xD63F_0200, // 36: blr x16            (row: continue)
            0xD420_0000, // 40: brk #0             (never reached: _Unwind_Resume does not return)
            0xD503_201F, // 44: nop
        ];
        let mut out = [0u8; 64];
        for (i, word) in words.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_le_bytes());
        }
        out[48..56].copy_from_slice(&landed.to_le_bytes());
        out[56..64].copy_from_slice(&resume.to_le_bytes());
        out
    }

    /// A record placed at run time with a cleanup row is unwound through by a panic raised below
    /// it: the unwinder finds its entry through the registry (on macOS, the finder answers for
    /// its pc first), its landing pad runs, the personality is handed the LSDA eh.rs
    /// wrote, and the panic reaches `catch_unwind` above it. Without the registration the
    /// unwinder finds no entry and the process aborts (the cause, removed: a separate process;
    /// here the finder is asked before `add` and answers nothing). Prints "unwind_reg: a panic
    /// below a placed record ran its landing pad and reached catch_unwind".
    #[test]
    fn a_placed_record_that_panics_unwinds_through_its_landing_pad() {
        let _serial = super::INSTALLED.lock();
        let mut area = super::code_area();
        let base = crate::wide(area.base());
        let mut landed = 0u8;
        let resume: unsafe extern "C-unwind" fn(*mut c_void) -> ! = _Unwind_Resume;
        // SAFETY: the typed binding is a thin function pointer with the unwinder ABI.
        let bytes = code(crate::wide(core::ptr::from_mut(&mut landed).expose_provenance()), unsafe { crate::fn_address(resume) });

        let alloc = blaze_own::testing::heap().alloc();
        let (eh, eh_at, made) = with alloc = alloc {
            let mut record = Emitted::new_in(alloc);
            record.code.extend_from_slice(&bytes);
            record.unwind_frame = Some(Frame::PLAIN);
            record.unwind.push(Row { start: 8, len: 4, landing: LANDING, action: Action::Cleanup });
            record.unwind.push(Row { start: 36, len: 4, landing: 0, action: Action::Continue });

            let mut eh = crate::guarded::guard(Vec::with_capacity(1024), alloc);
            let eh_at = crate::wide(eh.as_slice().as_ptr().expose_provenance());
            let routine: unsafe extern "C" fn(c_int, c_int, u64, *mut c_void, *mut c_void) -> c_int = personality;
            // SAFETY: the typed binding coerces the routine to a thin C function pointer.
            let at = Placed { entry_at: eh_at, code_at: base, personality: Some(unsafe { crate::fn_address(routine) }) };
            let made = eh_bytes(&record, at, &mut eh.get_mut().0).expect("the entry");
            (eh, eh_at, made)
        };
        assert_eq!(crate::wide(eh.as_slice().as_ptr().expose_provenance()), eh_at, "the entry's bytes stayed where they were made for");
        let lsda = eh_at + crate::wide(made.entry.lsda.expect("a row lands, so there is an LSDA"));

        area.write(0, &bytes).expect("the code written");
        let span = Span { code_lo: base, code_hi: base + crate::wide(bytes.len()), eh_at, eh_len: made.eh_len, id: 1 };
        let registry = RunRegistry::install(16, blaze_own::testing::heap().shared()).expect("install run");
        #[cfg(target_os = "macos")]
        assert!(super::super::macos::call_find(base + 8).is_none(), "nothing found before the record is added");
        let mut writer = registry.writer().expect("the one writer");
        // SAFETY: the entry's bytes are in `eh` and the code in `area`, both alive and unchanged
        // until `remove` below returns.
        unsafe { writer.add(span) }.expect("registered");
        #[cfg(target_os = "macos")]
        {
            let found = super::super::macos::call_find(base + 12).expect("the finder finds the call's return address");
            assert_eq!(found.map(crate::wide), [base, eh_at, made.eh_len, 0, 0], "dso_base, the .eh_frame part, its length, no compact unwind");
        }

        // SAFETY: `base` holds the function `code` wrote: AAPCS64, one argument, a frame record,
        // returns nothing. Its registered landing pad exclusively writes this thread's
        // live local byte before resuming the unwind. No other thread calls it.
        let placed: extern "C-unwind" fn(extern "C-unwind" fn()) = unsafe { core::mem::transmute::<*const (), extern "C-unwind" fn(extern "C-unwind" fn())>(core::ptr::with_exposed_provenance(area.base())) };
        let caught = std::panic::catch_unwind(|| placed(boom));
        assert!(caught.is_err(), "the panic reached catch_unwind above the placed record");
        assert_eq!(landed, 1, "the placed record's landing pad ran");
        assert_eq!(crate::wide(LSDA_SEEN.load(Ordering::SeqCst)), lsda, "the personality was handed eh.rs's LSDA");

        // SAFETY: no thread is in the placed code (the call returned by unwinding).
        unsafe { writer.remove(base) }.expect("taken back");
        assert_eq!(super::active::lookup(base + 8), None);
        drop(writer);
        drop(registry);
        drop(eh);
        println!("unwind_reg: a panic below a placed record ran its landing pad and reached catch_unwind");
    }

    #[test]
    fn incremental_spare_sync_stays_consistent_across_adds_removes_errors_and_reacquire() {
        let heap = blaze_own::testing::heap();
        let registry = Registry::new_in(64, heap.shared()).expect("registry");
        let span = |base: u64, len: u64, id: u64| Span { code_lo: base, code_hi: base + len, eh_at: base + 0x1_0000, eh_len: 32, id };
        {
            let mut writer = registry.writer().expect("the one writer");
            // Monotonic appends exercise the O(1) append fast path and alternating Left-Right sync.
            // Uses `add_table`/`remove_table` so synthetic `eh_at` addresses are never handed to
            // Linux libgcc's `__register_frame`.
            for i in 0..32u64 {
                let lo = 0x1000 + i * 0x100;
                writer.add_table(span(lo, 0x80, i + 1)).expect("monotonic add");
            }
            // Out-of-order insert between existing spans.
            writer.add_table(span(0x1080, 0x40, 100)).expect("interior insert");
            // Overlap refusal must leave both tables consistent on the next valid edit.
            assert!(matches!(writer.add_table(span(0x1090, 0x20, 101)), Err(super::RegError::Overlaps { .. })));
            // Remove an interior span, then add another.
            writer.remove_table(0x1080).expect("remove interior");
            writer.add_table(span(0x9000, 0x80, 200)).expect("post-remove append");
        }
        // Re-acquiring the writer after dropping must resync the spare cleanly.
        {
            let mut writer = registry.writer().expect("re-acquired writer");
            writer.remove_table(0x1000).expect("remove first after re-acquire");
            writer.add_table(span(0x9100, 0x80, 201)).expect("append after re-acquire");
        }
        assert_eq!(registry.lookup(0x1000), None);
        assert_eq!(registry.lookup(0x1080), None);
        for i in 1..32u64 {
            let lo = 0x1000 + i * 0x100;
            assert_eq!(registry.lookup(lo + 4).map(|s| s.id), Some(i + 1));
        }
        assert_eq!(registry.lookup(0x9010).map(|s| s.id), Some(200));
        assert_eq!(registry.lookup(0x9110).map(|s| s.id), Some(201));
    }
}
