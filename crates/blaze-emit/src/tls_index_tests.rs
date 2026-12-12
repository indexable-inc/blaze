//! `tls_addr` by index (pass/tls_index.rs): the words it names in both forms, and the macOS form
//! run on two threads against a getter written in Rust to D2's table layout (blaze-build's
//! `tls::index::getter` is the real one; this crate cannot depend on it, and blaze-build's
//! `tls::index_tests` runs this sequence against that getter).
//!
//! Prints nothing; passes as `test tls_index_tests::... ok`.

use crate::test_support::must_ok_msg;
use std::alloc::Global;

use blaze_lir::{
    Builder, Flags, Full, Op, Ty,
    builder::{MemAttrs, Param, Variadic},
    func::{BlockKind, Conv, Func, RefKind},
};

use crate::{Isa, Os, RelocTo, tests::emitted_for};

/// `bump() { N += 1; N }` for thread-local place 0 (tier_tests/thread_locals.rs runs it through
/// both tiers).
pub(crate) fn bump() -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let n = b.reference(RefKind::Tls, 0);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let p = b.tls_addr(n);
    let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
    let one = b.iconst(Ty::I64, 1);
    let v = b.binary(Op::Add, Flags::NONE, v, one);
    b.store(Flags::NONE, v, p, 0, MemAttrs::aligned(3));
    b.ret(&[v]);
    must_ok_msg(b.finish_checked(), "bump builds")
}

/// Both forms name the descriptor, the getter and the index word of place 0, and nothing else
/// (no block offset: the old form's `TlsOffset` is gone from this sequence).
#[test]
fn the_indexed_access_names_the_descriptor_the_getter_and_the_index() {
    let func = bump();
    for os in [Os::MacOs, Os::Linux] {
        let code = must_ok_msg(emitted_for(func.view(), &[], Isa { arch: crate::Arch::Arm64, lse: true, os }), "emits");
        let mut named: Vec<RelocTo> = code.relocs.iter().map(|r| r.to).collect();
        named.sort_by_key(|it| format!("{it:?}"));
        assert_eq!(named, [RelocTo::TlsDesc, RelocTo::TlsGetter, RelocTo::TlsIndex(0)], "{os:?}");
    }
}

#[test]
fn windows_arm64_refuses_the_unix_tls_sequence() {
    let isa = Isa { arch: crate::Arch::Arm64, lse: false, os: Os::Windows };
    assert!(matches!(
        emitted_for(bump().view(), &[], isa),
        Err(crate::EmitError::Unsupported { op: Op::TlsAddr, why: crate::WINDOWS_TLS, .. })
    ));
}

/// The test getter, shared with tier_tests/thread_locals.rs.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub(crate) mod run {
    use std::cell::Cell;
    use crate::test_support::{must_ok, must_ok_msg};

    use super::{Isa, Os, RelocTo, bump, emitted_for};
    use crate::tests::run::place_all;
    use crate::tls_tests::Key;

    /// D2 descriptor. The sequence reads root and the getter uses the owned key.
    #[repr(C)]
    pub(crate) struct Desc {
        pub(crate) key: Key,
        root: u64,
        count: u64,
        cap: u64,
        vars: u64,
    }

    impl Desc {
        pub(crate) fn new() -> Self {
            let key = Key::new();
            Self { root: must_ok(u64::try_from(key.offset())), key, count: 1, cap: 1, vars: 0 }
        }
    }

    /// The one-place fixture uses a 32-byte D2 header, one slot and its own aligned copy.
    #[repr(C)]
    struct Table {
        header: [u64; 4],
        slot: *mut u8,
        copy: u64,
    }

    std::thread_local! {
        static TABLE: Cell<Table> = const { Cell::new(Table {
            header: [1, 0, 0, 0], slot: core::ptr::null_mut(), copy: 0,
        }) };
        pub(crate) static GETTER_CALLS: Cell<u64> = const { Cell::new(0) };
    }

    /// # Safety
    /// The emitted slow path passes a live descriptor for this thread's only test key.
    /// The returned copy and table stay on the calling thread until it exits.
    pub(crate) unsafe extern "C" fn getter(desc: *const Desc, index: u64, root_at: *mut *mut u8) -> *mut u8 {
        GETTER_CALLS.with(|n| n.set(n.get() + 1));
        assert_eq!(index, 0, "only place zero is declared");
        // SAFETY: both placements bind the descriptor by shared address through the join.
        let key = unsafe { &(*desc).key };
        assert_eq!(root_at, key.slot(), "the sequence found the key's slot");
        TABLE.with(|cell| {
            let table = cell.as_ptr();
            // SAFETY: the fresh worker owns this initialized Cell for its whole run. No
            // reference to its contents overlaps JIT writes. Only the slot points to copy.
            let copy = unsafe {
                let copy = (&raw mut (*table).copy).cast::<u8>();
                (*table).slot = copy;
                copy
            };
            key.set(table.cast());
            assert_eq!(key.get(), table.cast::<u8>());
            copy
        })
    }

    /// `bump` run three times on each of two threads: each counts 1, 2, 3 from its own copy;
    /// the getter runs once per thread (no table yet), later accesses take the in-line path.
    #[test]
    fn the_indexed_access_gives_each_thread_its_own_copy() {
        let func = bump();
        let desc = Desc::new();
        let code = must_ok_msg(emitted_for(func.view(), &[], Isa { arch: crate::Arch::Arm64, lse: true, os: Os::MacOs }), "emits");
        let exec = place_all(&code, |_| unreachable!(), |to| match to {
            RelocTo::TlsDesc => crate::tests::addr_u64(&desc),
            RelocTo::TlsGetter => crate::tests::addr_u64(getter as *const ()),
            RelocTo::TlsIndex(0) => 0,
            RelocTo::Static(_) | RelocTo::Vtable(_) | RelocTo::Code(_) | RelocTo::Func(_)
            | RelocTo::SlotStub(_) | RelocTo::Routine(_) | RelocTo::TlsIndex(_) => panic!("{to:?}"),
        });
        // SAFETY: bump() -> i64 uses the C ABI. Its code, key and descriptor live
        // through both joins. Each worker accesses only its own thread-local table.
        let f: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
        let gate = std::sync::Barrier::new(2);
        let run = || {
            gate.wait();
            let counts: Vec<u64> = (0..3).map(|_| f()).collect();
            let table = desc.key.get().addr();
            // Both threads alive here, so neither table is freed and reused for the other.
            gate.wait();
            (counts, table, GETTER_CALLS.with(Cell::get))
        };
        let (a, b) = std::thread::scope(|s| {
            let one = s.spawn(run);
            let two = s.spawn(run);
            (must_ok(one.join()), must_ok(two.join()))
        });
        assert_eq!(a.0, [1, 2, 3], "thread one");
        assert_eq!(b.0, [1, 2, 3], "thread two, from its own copy");
        assert_ne!(a.1, b.1, "two tables");
        assert_eq!((a.2, b.2), (1, 1), "the getter once per thread");
        drop(exec);
    }
}
