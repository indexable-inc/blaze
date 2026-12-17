//! The Fast profile emits tls_index_tests.rs's `bump() { N += 1; N }` at thread-local place 0
//! with names that give the descriptor, the getter and place 0 a symbol each.
//! The placer binds their import words (the descriptor's address, the
//! getter's, index 0), and run three times on each of two threads: each thread counts 1, 2, 3
//! from its own copy, the getter is called once per thread (the later accesses take the in-line
//! path), and the two threads' tables differ.
//!
//! Prints nothing; passes as `test tier_tests::thread_locals::... ok`.

use crate::test_support::{must_ok, must_ok_msg};
use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{Space, Symbol, Target};
use blaze_launch_rt::exec::Executable;
use blaze_own::Alloc;
use blaze_tier::record::{Declare, DeclaredKind, Declares, declare, encoded, place, read, seal};
use blaze_tier::{Emitted, Named, Names, Outside, RoutinePlaces, TierName};

use super::{POLL_PAGE_ROOM, TierFn, carve_poll_page, emit_fast, host_arm64};
use crate::POLL_PAGE;
use crate::tests::addr_u64;
use crate::tls_index_tests::bump;
use crate::tls_index_tests::run::{Desc, GETTER_CALLS, getter};

const DESC: &str = "blaze-emit tier_tests::thread_locals: the descriptor";
const GETTER: &str = "blaze-emit tier_tests::thread_locals: the getter";
const PLACE_0: &str = "blaze-emit tier_tests::thread_locals: thread-local place 0";

/// The names: the descriptor, the getter and thread-local place 0, each by its own symbol.
struct ThreadLocals;

impl Names for ThreadLocals {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::TlsDesc => Some(Named::Symbol(Symbol::of_name(DESC))),
            Outside::TlsGetter => Some(Named::Symbol(Symbol::of_name(GETTER))),
            Outside::Tls(0) => Some(Named::Symbol(Symbol::of_name(PLACE_0))),
            Outside::Tls(_) | Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) => None,
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

/// The three targets' declared rows (blaze-tier record/declared.rs, D106), as a walk declares
/// them (blaze-ladder code_records.rs `instance_declares`: `tls_runtime`, `thread_local`): the
/// program's one descriptor and one getter (item 0, no name), and thread-local place 0 as the
/// thread-local of item [`PLACE_0_ITEM`].
impl Declares for ThreadLocals {
    fn declared(&self, target: Target) -> Option<Declare<'_>> {
        let row = |kind, item| Some(Declare { kind, item, name: &[] });
        match (target.space, target.symbol) {
            (Space::Static, s) if s == Symbol::of_name(DESC) => row(DeclaredKind::TlsDescriptor, 0),
            (Space::Func, s) if s == Symbol::of_name(GETTER) => row(DeclaredKind::TlsGetter, 0),
            (Space::Tls, s) if s == Symbol::of_name(PLACE_0) => row(DeclaredKind::ThreadLocal, PLACE_0_ITEM),
            (Space::Func | Space::Static | Space::Tls | Space::Vtable | Space::Outside | Space::WeakOutside, _) => None,
        }
    }
}

/// The item key thread-local place 0 is declared as (any key: no walk follows it here).
const PLACE_0_ITEM: u128 = 1;

/// The three import words, in the placed data after the relro part.
struct Bound {
    page: u64,
    /// The descriptor's word, then the getter's, then place 0's.
    words: u64,
}

impl Words for Bound {
    fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
        match (target.space, target.symbol) {
            (Space::Static, s) if s == Symbol::of_name(DESC) => Ok(self.words),
            (Space::Func, s) if s == Symbol::of_name(GETTER) => Ok(self.words + 8),
            (Space::Tls, s) if s == Symbol::of_name(PLACE_0) => Ok(self.words + 16),
            (Space::Func | Space::Static | Space::Tls | Space::Vtable | Space::Outside | Space::WeakOutside, _) => Err(ImageError::Unbound { target }),
        }
    }

    fn value(&mut self, target: Target) -> Result<u64, ImageError> {
        match target.space == Space::Outside && target.symbol == Symbol::of_name(POLL_PAGE) {
            true => Ok(self.page),
            false => Err(ImageError::Unbound { target }),
        }
    }
}

/// `e` declared, sealed, read back and placed, its import words `desc`'s address, the getter's
/// and 0.
fn placed(mut e: Emitted<'static>, tier: TierName, desc: &Desc) -> Executable {
    let name = tier.as_str();
    declare(&mut e, &ThreadLocals).unwrap_or_else(|error| panic!("the {name} tier's record does not declare its targets: {error}"));
    let sealed = seal(e).unwrap_or_else(|error| panic!("the {name} tier's record does not seal: {error}"));
    let bytes = encoded(&sealed, Alloc::global());
    let view = read(bytes.as_slice()).unwrap_or_else(|error| panic!("the {name} tier's record does not read back: {error}"));
    let relro_len = view.relro().len();
    let align = 1usize << view.relro_align();
    let symbol = Symbol::of_name("blaze-emit tier_tests::thread_locals: bump");
    let mut done: Result<(), PlaceError> = Ok(());
    let exec = must_ok_msg(Executable::written(view.code().len(), POLL_PAGE_ROOM + relro_len + align + 8 + 24, |code, data| {
        let (page, rest) = carve_poll_page(data);
        let skip = (align - rest.as_ptr().addr() % align) % align;
        let words_at = super::import_word_offset(skip, relro_len);
        let values = [addr_u64(desc), addr_u64(getter as *const ()), 0];
        for (k, value) in values.into_iter().enumerate() {
            rest[words_at + 8 * k..words_at + 8 * k + 8].copy_from_slice(&value.to_le_bytes());
        }
        let words = addr_u64(rest[words_at..].as_ptr());
        let relro = &mut rest[skip..skip + relro_len];
        let at = At { code: addr_u64(code.as_ptr()), relro: addr_u64(relro.as_ptr()) };
        let mut bound = Bound { page, words };
        done = place(&view, symbol, at, &mut bound, code, relro);
    }), "the code maps");
    done.unwrap_or_else(|error| panic!("the {name} tier's record does not place: {error}"));
    exec
}

/// Each tier's `bump`, on its own key, run three times on each of two threads.
#[test]
fn fast_gives_each_thread_its_own_copy() {
    let func = bump();
    let machine = host_arm64();
    let tiers: [(TierName, TierFn); 1] = [(TierName::Fast, emit_fast)];
    for (name, emit) in tiers {
        let tier = name.as_str();
        let emitted = emit(func.view(), &ThreadLocals, machine, Alloc::global()).unwrap_or_else(|error| panic!("the {tier} tier refused `bump`: {error}"));
        let desc = Desc::new();
        let exec = placed(emitted, name, &desc);
        // SAFETY: bump() -> i64 uses the C ABI. Its code, key and descriptor live
        // through both joins. Each worker accesses only its own thread-local table.
        let f: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
        let gate = std::sync::Barrier::new(2);
        let run = || {
            gate.wait();
            let counts: [u64; 3] = core::array::from_fn(|_| f());
            let table = desc.key.get().addr();
            // Both threads alive here, so neither table is freed and reused for the other.
            gate.wait();
            (counts, table, GETTER_CALLS.with(core::cell::Cell::get))
        };
        let (a, b) = std::thread::scope(|s| {
            let one = s.spawn(run);
            let two = s.spawn(run);
            (must_ok(one.join()), must_ok(two.join()))
        });
        assert_eq!(a.0, [1, 2, 3], "the {tier} tier, thread one");
        assert_eq!(b.0, [1, 2, 3], "the {tier} tier, thread two, from its own copy");
        assert_ne!(a.1, b.1, "the {tier} tier: two tables");
        assert_eq!((a.2, b.2), (1, 1), "the {tier} tier: the getter once per thread");
        drop(exec);
    }
}
