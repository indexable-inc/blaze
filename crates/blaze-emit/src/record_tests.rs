//! The record form ([`crate::emit_record`]; docs/plan/design/run.md, "End state", piece 5):
//! no literal address word is left in the code, the record round-trips through
//! `CodeRecord::seal` and `CodeView::read`, two builds give equal bytes, and the code runs
//! equal to the literal-word form's.
//!
//! [`holds`] is also called by `tests::emitted_for` for every function the crate's tests emit
//! in the literal-word form, so each of them is checked in the record form too.
//!
//! The lines the tests print:
//!
//! ```text
//! record form: 7 functions, 5 sites, 1 relro word, 0 literal words; each round-trips and builds to equal bytes twice
//! both forms run equal: a loop 5050, a static and data 147 then 149, 4 calls, a function's address, a memcpy of 200 bytes
//! record form refusals: no symbol, a C name for a vtable, an unaligned address; a C function keeps its name
//! tracked call: equal record bytes, caller placed at 2:5 then 5:5
//! ```

use crate::test_support::{must_err_msg, must_ok, must_ok_msg, must_some};
use blaze_code::place::At;
use blaze_code::record::{OWN_CODE, PositionField, PositionPart, PositionRow, Space, Symbol, Target};
use blaze_lir::{
    Flags, Op, Ty, View,
    builder::{DataPosition, DataReloc, MemAttrs, Param, Variadic},
    func::{Conv, DataId, RefKind},
};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use blaze_tier::record::{BasicDeclares, RelocKind, Sealed, declare, encoded, read as read_record, seal};

use crate::{
    BULK_INLINE_MOST, EmitError, Isa, Named, Names, Outside, RecordEmitError,
    bulk_tests::bulk,
    pass::sites::UNALIGNED_ADDRESS,
    record::emit_record_up_to,
    reloc_tests::reader,
    tests::{ISA, callee, caller_of, one, sum_func},
};

struct SymbolWriter<'a> {
    text: &'a mut String,
    alloc: Alloc<'static>,
}

impl core::fmt::Write for SymbolWriter<'_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        with alloc = self.alloc { self.text.push_str(text); }
        Ok(())
    }
}

/// The symbol the tests give `of`: the hash of its `Debug` text.
fn symbol(of: Outside) -> Symbol {
    let alloc = blaze_own::testing::heap().alloc();
    let mut text = blaze_own::LinearGuard::new(String::new(), |text| {
        with alloc = alloc { text.free(); }
    });
    must_ok_msg(core::fmt::write(&mut SymbolWriter { text: &mut text, alloc }, format_args!("{of:?}")), "format symbol");
    Symbol::of_name(text.as_str())
}

/// Every reference named by its place's symbol.
struct ByPlace;

impl Names for ByPlace {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        Some(Named::Symbol(symbol(of)))
    }

    fn routines(&self) -> crate::RoutinePlaces {
        crate::RoutinePlaces::NONE
    }
}

/// No reference has a name.
struct Nameless;

impl Names for Nameless {
    fn name(&self, _: Outside) -> Option<Named<'_>> {
        None
    }

    fn routines(&self) -> crate::RoutinePlaces {
        crate::RoutinePlaces::NONE
    }
}

/// Every reference is the C name `callee_c`.
struct AllC;

impl Names for AllC {
    fn name(&self, _: Outside) -> Option<Named<'_>> {
        Some(Named::C("callee_c"))
    }

    fn routines(&self) -> crate::RoutinePlaces {
        crate::RoutinePlaces::NONE
    }
}

/// `func` in the record form, sealed, and its bytes of instructions.
fn sealed_of(func: View<'_>, names: &dyn Names, isa: Isa) -> Result<(Sealed<'static>, u32), RecordEmitError> {
    let (mut record, insts, _) = emit_record_up_to(must_ok_msg(blaze_lir::verify(func), "the test's function is LIR"), names, &crate::RoutinePlaces::NONE, isa, BULK_INLINE_MOST, Alloc::global())?;
    declare(&mut record, &BasicDeclares).unwrap_or_else(|why| panic!("declare failed: {why}"));
    let sealed = seal(record).unwrap_or_else(|why| panic!("the emitted record does not seal: {why}\n{}", blaze_lir::print(func)));
    Ok((sealed, insts))
}

fn encode(sealed: &Sealed<'static>) -> blaze_tier::record::RecordBytes<'static> {
    encoded(sealed, blaze_own::testing::heap().alloc())
}

fn inst(code: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([code[at], code[at + 1], code[at + 2], code[at + 3]])
}

/// `func` built in the record form holds the piece's promises, or the test stops naming the
/// one broken; the record's (sites, relro words). `None` where the record form refuses by name
/// what the literal-word form emits (an address at an unaligned offset of its data row).
///
/// - Decoded, the instructions hold no load of a literal word (the A64 "load register
///   (literal)" class: bits 29..27 `011`, bits 25..24 `00`); every `adrp` is the first
///   instruction of a site row, emitted with a zero page and followed by the `ldr` (and, for
///   a call, `blr x16`) or `add` its kind says, with a zero offset; every `adr` reaches the
///   function's own data after the instructions.
/// - After the instructions the code holds only the function's data rows that hold no
///   address (at most their bytes and padding): no site and no word names a byte there, so
///   nothing fills an address in.
/// - `CodeView::read` of the sealed record's bytes gives back its code, relro part, targets,
///   sites and words.
/// - A second build encodes to equal bytes.
pub(crate) fn holds(func: View<'_>, isa: Isa) -> Option<(usize, usize)> {
    let text = || blaze_lir::print(func);
    let (sealed, insts) = match sealed_of(func, &ByPlace, isa) {
        Ok(it) => it,
        Err(RecordEmitError::Emit(EmitError::Data { why, .. })) if why == UNALIGNED_ADDRESS => return None,
        Err(why) => panic!("the record form refuses what the literal-word form emits: {why}\n{}", text()),
    };
    let bytes = encode(&sealed);
    let view = read_record(bytes.as_slice()).unwrap_or_else(|why| panic!("the record's bytes do not read: {why}\n{}", text()));
    let sites = crate::no_address_word(&view, insts).unwrap_or_else(|why| panic!("no_address_word failed: {why}\n{}", text()));
    let code = view.code();
    assert_eq!(code.len() % 4, 0, "fixed ARM64 slots require whole words after data placement");
    let insts = must_ok(usize::try_from(insts));

    let mut most = 0;
    for (index, data) in func.datas.iter().enumerate() {
        let row = must_ok(u32::try_from(index));
        if func.data_relocs_of(DataId(row)).is_empty() {
            // A row is padded to its own alignment (pass/sites.rs: `8.max(1 << align)`), 16 at
            // the least here.
            most += func.data_bytes_of(DataId(row)).len() + 15.max((1usize << data.align) - 1);
        }
    }
    assert!(
        code.len() - insts <= most,
        "{} bytes follow the instructions, more than the data rows holding no address ({most} with padding)\n{}",
        code.len() - insts,
        text()
    );

    let record = sealed.record();
    assert_eq!(code, &record.code[..], "the code round-trips");
    assert_eq!(view.relro(), &record.relro[..], "the relro part round-trips");
    assert_eq!(view.targets(), record.targets.len());
    assert!((0..view.targets()).all(|i| view.target(i) == record.targets[i]), "the targets round-trip");
    assert!(record.targets.windows(2).all(|pair| pair[0] < pair[1]), "the targets are sorted by (space, symbol), each once");
    assert_eq!(view.relocs(), record.relocs.len());
    assert!((0..view.relocs()).all(|i| view.reloc(i) == record.relocs[i]), "the relocs round-trip");
    assert_eq!(view.words(), record.words.len());
    assert!((0..view.words()).all(|i| view.word(i) == record.words[i]), "the words round-trip");
    assert_eq!(view.position_slots(), record.position_slots.len());
    assert!((0..view.position_slots()).all(|i| view.position_slot(i) == record.position_slots[i]), "the source position fields round-trip");

    let (again, _) = must_ok_msg(sealed_of(func, &ByPlace, isa), "the second build emits as the first did");
    assert_eq!(bytes.as_slice(), encode(&again).as_slice(), "two builds give equal bytes\n{}", text());
    Some((sites, view.words()))
}

struct Tracked;

const ITEM: u128 = 0x1234_5678_9abc_def0_ffe0_ddc0_bba0_9988;
const CALLER: &str = "fn caller() -> u32 {\n    tracked()\n}\n";

impl blaze_code::place::Words for Tracked {
    fn word(&mut self, target: Target, call: bool) -> Result<u64, blaze_code::image::ImageError> {
        assert!(call);
        assert_eq!(target, Target { space: Space::Func, symbol: symbol(Outside::Func(0)) });
        Ok(0x3000)
    }

    fn value(&mut self, target: Target) -> Result<u64, blaze_code::image::ImageError> {
        panic!("the filename belongs to the caller's code, unexpected import {target:?}")
    }
}

/// At the emitter boundary the hidden last argument of a tracked call is a pointer to a
/// `Location` (blaze-build intrinsics.rs `location`). Plant the current coordinates in
/// the input bytes: copying those numbers would make the two builds below differ.
#[test]
fn moving_the_untracked_caller_preserves_the_record() {
    let coordinates = |source: &str, at: usize| {
        let before = &source[..at];
        let line = 1 + must_ok(u32::try_from(before.bytes().filter(|&b| b == b'\n').count()));
        let col = 1 + must_ok(u32::try_from(must_some(before.rsplit('\n').next()).chars().count()));
        (line, col)
    };
    let build = |source: &str| {
        let start = must_some(source.find("fn caller"));
        let call = must_some(source.find("tracked()"));
        let site = must_ok(u32::try_from(call - start));
        let (line, col) = coordinates(source, call);
        let func = one(&[], Ty::I32, |b, _| {
            let filename = b"src/main.rs\0";
            let path = b.data(filename, 0, &[]);
            let mut bytes = [0u8; 24];
            bytes[8..16].copy_from_slice(&must_ok(u64::try_from(filename.len() - 1)).to_le_bytes());
            bytes[16..20].copy_from_slice(&line.to_le_bytes());
            bytes[20..24].copy_from_slice(&col.to_le_bytes());
            let fields = [
                DataPosition { offset: 16, item: ITEM, site, field: blaze_lir::PositionField::Line },
                DataPosition { offset: 20, item: ITEM, site, field: blaze_lir::PositionField::Col },
            ];
            let location = b.data_with_positions(&bytes, 3, &[DataReloc { offset: 0, target: path, addend: 0 }], &fields);
            let ptr = b.data_addr(location);
            let tracked = b.reference(RefKind::Func, 0);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
            b.call(Flags::NONE, tracked, sig, &[ptr])
        });
        let (sealed, _) = must_ok_msg(sealed_of(func.view(), &ByPlace, ISA), "the untracked caller emits a record");
        encode(&sealed)
    };
    let alloc = Alloc::global();
    let mut moved = blaze_own::LinearGuard::new(String::new(), |text| {
        with alloc = alloc { text.free(); }
    });
    with alloc = alloc {
        moved.push_str("\n\n\n");
        moved.push_str(CALLER);
    }
    let bytes = build(CALLER);
    assert_eq!(bytes.as_slice(), build(&moved).as_slice(), "adding three lines above the caller preserves every stored byte");
    let view = must_ok_msg(read_record(bytes.as_slice()), "the stored caller reads");
    let site = must_ok(u32::try_from(must_some(CALLER.find("tracked()"))));
    assert_eq!(view.position_slots(), 2);
    assert_eq!(view.position_slot(0), PositionRow { part: PositionPart::Relro, at: 16, item: ITEM, site, field: PositionField::Line });
    assert_eq!(view.position_slot(1), PositionRow { part: PositionPart::Relro, at: 20, item: ITEM, site, field: PositionField::Col });
    assert_eq!(&view.relro()[16..24], &[0; 8], "the record excludes the planted coordinates");

    let placed = |source: &str| {
        let alloc = blaze_own::testing::heap().alloc();
        let mut code = with alloc = alloc { crate::scratch_vec(Vec::from_elem(0, view.code().len())) };
        let mut relro = with alloc = alloc { crate::scratch_vec(Vec::from_elem(0, view.relro().len())) };
        let mut values = crate::guard_scratch(Vec::new(), alloc);
        for i in 0..view.position_slots() {
            let row = view.position_slot(i);
            assert_eq!(row.item, ITEM);
            let call = must_some(source.find("fn caller")) + must_ok(usize::try_from(row.site));
            with alloc = alloc { values.0.extend_from_slice(&row.field.value(coordinates(source, call)).to_le_bytes()); }
        }
        let at = At { code: 0x1000, relro: 0x2000 };
        must_ok_msg(blaze_tier::record::place_resolved(&view, Symbol::of_name("caller"), at, &mut Tracked,
            code.as_mut_slice(), relro.as_mut_slice(), values.as_slice()), "the caller places against the current text");
        (inst(relro.as_slice(), 16), inst(relro.as_slice(), 20))
    };
    assert_eq!(placed(CALLER), (2, 5));
    assert_eq!(placed(&moved), (5, 5));
    println!("tracked call: equal record bytes, caller placed at 2:5 then 5:5");
}

/// The piece's test (run.md, "Pieces", 5): prints
/// `record form: 7 functions, 5 sites, 1 relro word, 0 literal words; each round-trips and builds to equal bytes twice`.
#[test]
fn no_literal_word_is_left_in_a_record() {
    let address = one(&[], Ty::PTR, |b, _| {
        let reference = b.reference(RefKind::Func, 0);
        b.func_addr(reference)
    });
    let own = one(&[], Ty::I8, |b, _| {
        let row = b.data(&[7, 8, 9], 0, &[]);
        let at = b.data_addr(row);
        b.load(Ty::I8, Flags::NONE, at, 1, MemAttrs::default())
    });
    // (what, the function, its sites, its relro words)
    let samples = [
        ("a loop", sum_func(), 0, 0),
        ("a callee", callee(), 0, 0),
        ("a caller", caller_of(Ty::I32).0, 1, 0),
        ("a function's address", address, 1, 0),
        ("a static and data holding an address", reader(), 2, 1),
        ("a memcpy of 200 bytes", bulk(Op::Memcpy, Some(200)), 1, 0),
        ("own data holding no address", own, 0, 0),
    ];
    let (mut sites, mut words) = (0, 0);
    for (what, func, want_sites, want_words) in samples.iter() {
        let got = holds(func.view(), ISA).unwrap_or_else(|| panic!("{what}: refused"));
        assert_eq!(got, (*want_sites, *want_words), "{what}: (sites, relro words)");
        sites += got.0;
        words += got.1;
    }

    // The data row holding an address is in the relro part; the text it names stays in the
    // code, named by the record's own code byte, never by an address.
    let (sealed, insts) = must_ok_msg(sealed_of(reader().view(), &ByPlace, ISA), "emits");
    let record = sealed.record();
    assert_eq!(record.relro.len(), 8, "the table row is the relro part");
    assert_eq!(&record.relro[..], &[0u8; 8], "its word is zero until the image binds it");
    assert_eq!(record.words[0].target, OWN_CODE);
    let text_at = must_ok(usize::try_from(record.words[0].addend)) - 1;
    assert!(text_at >= must_ok(usize::try_from(insts)), "the text row follows the instructions");
    assert_eq!(&record.code[text_at..text_at + 3], b"hi!", "the word names the text row plus 1");
    assert_eq!(record.targets[..], [Target { space: Space::Static, symbol: symbol(Outside::Static(0)) }]);
    let kinds = [record.relocs[0].kind, record.relocs[2].kind];
    assert_eq!(kinds, [RelocKind::GotPage21, RelocKind::Page21], "the static's load, then the table's address");

    // A routine is named by its C name, kept for `dlsym`.
    let (sealed, _) = must_ok_msg(sealed_of(bulk(Op::Memcpy, Some(200)).view(), &ByPlace, ISA), "emits");
    let bytes = encode(&sealed);
    let view = must_ok_msg(read_record(bytes.as_slice()), "reads");
    assert_eq!(view.target(0).space, Space::Outside);
    assert_eq!(view.name(view.target(0).symbol), Some("memcpy"));
    assert_eq!(view.reloc(0).kind, RelocKind::GotPage21);
    assert!(blaze_tier::record::calls(view.code(), view.reloc(1).at));

    println!(
        "record form: {} functions, {sites} sites, {words} relro word, 0 literal words; each round-trips and builds to equal bytes twice",
        samples.len()
    );
}

/// What the record form refuses is refused by name, never emitted as a literal word: prints
/// `record form refusals: no symbol, a C name for a vtable, an unaligned address; a C function keeps its name`.
#[test]
fn the_record_form_refuses_by_name() {
    let caller = caller_of(Ty::I32).0;
    let refused = |names: &dyn Names, func: View<'_>| must_err_msg(sealed_of(func, names, ISA).map(|_| ()), "refused");
    assert_eq!(refused(&Nameless, caller.view()), RecordEmitError::NoSymbol { of: Outside::Func(0) });

    let vtable = one(&[], Ty::PTR, |b, _| {
        let reference = b.reference(RefKind::Vtable, 0);
        b.data_addr(reference)
    });
    assert_eq!(refused(&AllC, vtable.view()), RecordEmitError::CName { of: Outside::Vtable(0) });

    // An address 4 bytes into its row: no aligned word of the relro part can hold it.
    let packed = one(&[], Ty::PTR, |b, _| {
        let reference = b.reference(RefKind::Func, 0);
        let row = b.data(&[0; 12], 2, &[DataReloc { offset: 4, target: reference, addend: 0 }]);
        b.data_addr(row)
    });
    let why = RecordEmitError::Emit(EmitError::Data { row: 0, why: UNALIGNED_ADDRESS });
    assert_eq!(refused(&ByPlace, packed.view()), why);
    assert_eq!(holds(packed.view(), ISA), None, "the refusal `holds` passes over is this one");

    // A function with a C name is an outside target whose name the record keeps.
    let (sealed, _) = must_ok_msg(sealed_of(caller.view(), &AllC, ISA), "emits");
    let bytes = encode(&sealed);
    let view = must_ok_msg(read_record(bytes.as_slice()), "reads");
    assert_eq!(view.targets(), 1);
    assert_eq!(view.target(0), Target { space: Space::Outside, symbol: Symbol::of_name("callee_c") });
    assert_eq!(view.name(view.target(0).symbol), Some("callee_c"));
    println!("record form refusals: no symbol, a C name for a vtable, an unaligned address; a C function keeps its name");
}

#[cfg(target_arch = "aarch64")]
mod runs {
    use crate::test_support::{must_ok, must_ok_msg, must_some_msg};
    use core::sync::atomic::{AtomicU64, Ordering};

    use blaze_code::image::ImageError;
    use blaze_code::place::{At, Words};
    use blaze_code::record::{Space, Symbol, Target};
    use blaze_launch_rt::exec::Executable;
    use blaze_lir::{Op, Ty, View, func::RefKind};
    use blaze_tier::record::{BasicDeclares, declare, encoded, place, read as read_record, seal};

    use super::{ByPlace, encode, sealed_of, symbol};
    use crate::{
        Outside, RelocTo, Routine, Via,
        bulk_tests::bulk,
        reloc_tests::reader,
        tests::{ISA, callee, caller_of, emitted, one, run, sum_func},
    };

    // SAFETY: C memcpy takes two pointers and a size_t. Both fixtures copy
    // 200 bytes between distinct live 256-byte arrays.
    unsafe extern "C" {
        fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    }

    fn bound(func: View<'_>, home: &dyn Fn(Target, Option<&str>) -> u64) -> Executable {
        let (sealed, _) = must_ok_msg(sealed_of(func, &ByPlace, ISA), "the record form emits");
        let bytes = encode(&sealed);
        let view = must_ok_msg(read_record(bytes.as_slice()), "the record reads");
        assert_eq!(view.position_slots(), 0, "this test binder has no source-position resolver");
        let targets = view.targets();
        let pairs = crate::scalar::ceil_usize(targets, 2);
        let relro_at = must_some_msg(pairs.checked_mul(16), "aligned target words fit");
        must_ok_msg(Executable::written(view.code().len(), relro_at + view.relro().len(), |code, data| {
            let (code_at, data_at) = (crate::tests::addr_u64(code.as_ptr()), crate::tests::addr_u64(data.as_ptr()));
            assert!(data.is_empty() || data_at % 16 == 0, "the data is 16-aligned");
            for i in 0..targets {
                let target = view.target(i);
                let val = home(target, view.name(target.symbol));
                data[8 * i..8 * i + 8].copy_from_slice(&val.to_le_bytes());
            }
            struct TestWords<'a> {
                view: &'a blaze_tier::record::RecordView<'a>,
                data_at: u64,
                home: &'a dyn Fn(Target, Option<&str>) -> u64,
            }
            impl Words for TestWords<'_> {
                fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
                    for i in 0..self.view.targets() {
                        if self.view.target(i) == target {
                            return Ok(self.data_at + 8 * must_ok(u64::try_from(i)));
                        }
                    }
                    Err(ImageError::Unbound { target })
                }
                fn value(&mut self, target: Target) -> Result<u64, ImageError> {
                    Ok((self.home)(target, self.view.name(target.symbol)))
                }
            }
            let mut words = TestWords { view: &view, data_at, home };
            let at = At { code: code_at, relro: data_at + must_ok(u64::try_from(relro_at)) };
            must_ok_msg(place(&view, Symbol::of_name("test"), at, &mut words, code, &mut data[relro_at..]), "bzcode10 record places");
        }), "the code maps")
    }

    fn of(space: Space, of: Outside) -> Target {
        Target { space, symbol: symbol(of) }
    }

    /// Both instantiations run equal (rule 78): a sample of the crate's execution tests through
    /// the literal-word form, its words filled as placement fills them, and through the record
    /// form, its import table bound from the same addresses. Prints
    /// `both forms run equal: a loop 5050, a static and data 147 then 149, 4 calls, a function's address, a memcpy of 200 bytes`.
    #[test]
    fn both_forms_run_equal() {
        // A loop: no outside reference in either form.
        let sum = sum_func();
        let old = run::place(&must_ok_msg(emitted(sum.view(), &[]), "emits"), |_| unreachable!());
        let new = bound(sum.view(), &|target, _| panic!("an unexpected target {target:?}"));
        let sums = (run::call(&old, [100, 0, 0, 0]), run::call(&new, [100, 0, 0, 0]));
        assert_eq!(sums, (5050, 5050));

        // A static read and written, and data holding the address of other data.
        let reads = reader();
        let (old_cell, new_cell) = (AtomicU64::new(40), AtomicU64::new(40));
        let old = run::place_all(&must_ok_msg(emitted(reads.view(), &[]), "emits"), |_| unreachable!(), |to| match to {
            RelocTo::Static(0) => crate::tests::addr_u64(old_cell.as_ptr()),
            other @ (RelocTo::Static(_)
                | RelocTo::Vtable(_)
                | RelocTo::Code(_)
                | RelocTo::Func(_)
                | RelocTo::SlotStub(_)
                | RelocTo::Routine(_)
                | RelocTo::TlsDesc
                | RelocTo::TlsGetter
                | RelocTo::TlsIndex(_)) => panic!("an unexpected relocation {other:?}"),
        });
        let new = bound(reads.view(), &|target, _| {
            assert_eq!(target, of(Space::Static, Outside::Static(0)));
            crate::tests::addr_u64(new_cell.as_ptr())
        });
        for want in [147, 149] {
            assert_eq!((run::call(&old, [0; 4]), run::call(&new, [0; 4])), (want, want), "`i` plus the static after += 2");
        }
        assert_eq!((old_cell.load(Ordering::Relaxed), new_cell.load(Ordering::Relaxed)), (44, 44), "both stored to their static");

        // A call: the literal word holds the callee's address; the import word does.
        let callee = callee();
        let old_callee = run::place(&must_ok_msg(emitted(callee.view(), &[]), "emits"), |_| unreachable!());
        let new_callee = bound(callee.view(), &|target, _| panic!("an unexpected target {target:?}"));
        let caller = caller_of(Ty::I32).0;
        let old = run::place(&must_ok_msg(emitted(caller.view(), &[Via::Address]), "emits"), |_| old_callee.code_address());
        let new = bound(caller.view(), &|target, _| {
            assert_eq!(target, of(Space::Func, Outside::Func(0)));
            new_callee.code_address()
        });
        let cases = [(5u32, 2u8), (5, 0xfe), (0xffff_ffff, 0x80), (1000, 0x7f)];
        for (x, y) in cases {
            let args = [u64::from(x) | 0xabcd << 40, u64::from(y) | 0xff00, 0, 0];
            let want = x.wrapping_mul(3).wrapping_add(i32::from(y.cast_signed()).cast_unsigned()).wrapping_add(1);
            assert_eq!((blaze_own::low_u32(run::call(&old, args)), blaze_own::low_u32(run::call(&new, args))), (want, want), "{x:#x}, {y:#x}");
        }

        // A function's address as a value.
        let address = one(&[], Ty::PTR, |b, _| {
            let reference = b.reference(RefKind::Func, 0);
            b.func_addr(reference)
        });
        let old = run::place(&must_ok_msg(emitted(address.view(), &[Via::Address]), "emits"), |_| 0x1234_5678);
        let new = bound(address.view(), &|_, _| 0x1234_5678);
        assert_eq!((run::call(&old, [0; 4]), run::call(&new, [0; 4])), (0x1234_5678, 0x1234_5678));

        // A system routine: bound by its C name.
        let copy = bulk(Op::Memcpy, Some(200));
        let old = run::place_all(&must_ok_msg(emitted(copy.view(), &[]), "emits"), |_| unreachable!(), |to| match to {
            RelocTo::Routine(Routine::Memcpy) => crate::tests::addr_u64(memcpy as *const ()),
            other @ (RelocTo::Static(_)
                | RelocTo::Vtable(_)
                | RelocTo::Code(_)
                | RelocTo::Func(_)
                | RelocTo::SlotStub(_)
                | RelocTo::Routine(_)
                | RelocTo::TlsDesc
                | RelocTo::TlsGetter
                | RelocTo::TlsIndex(_)) => panic!("an unexpected relocation {other:?}"),
        });
        let new = bound(copy.view(), &|target, name| {
            assert_eq!((target.space, name), (Space::Outside, Some("memcpy")));
            crate::tests::addr_u64(memcpy as *const ())
        });
        let from: [u8; 256] = core::array::from_fn(|i| (i * 7 + 3).to_le_bytes()[0]);
        let (mut by_old, mut by_new) = ([0u8; 256], [0u8; 256]);
        run::call(&old, [crate::tests::addr_u64(by_old.as_mut_ptr()), crate::tests::addr_u64(from.as_ptr()), 0, 0]);
        run::call(&new, [crate::tests::addr_u64(by_new.as_mut_ptr()), crate::tests::addr_u64(from.as_ptr()), 0, 0]);
        assert_eq!(by_old, by_new);
        assert_eq!(by_new[..200], from[..200]);
        assert!(by_new[200..].iter().all(|&byte| byte == 0), "exactly 200 bytes are written");

        println!("both forms run equal: a loop 5050, a static and data 147 then 149, 4 calls, a function's address, a memcpy of 200 bytes");
    }

    #[test]
    fn weak_c_static_emits_weak_outside_target() {
        use blaze_own::Alloc;
        use crate::{Named, Names, Outside, emit_record};

        struct MixedC;
        impl Names for MixedC {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Static(0) => Some(Named::WeakC("weak_sym")),
                    Outside::Static(1) => Some(Named::C("strong_sym")),
                    Outside::Static(2..) | Outside::Func(_) | Outside::Vtable(_)
                    | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> blaze_tier::RoutinePlaces {
                blaze_tier::RoutinePlaces::NONE
            }
        }
        let func = one(&[], Ty::PTR, |b, _| {
            let w = b.reference(RefKind::Static, 0);
            let s = b.reference(RefKind::Static, 1);
            let a = b.data_addr(w);
            let _ = b.data_addr(s);
            a
        });
        let alloc = Alloc::global();
        let Ok(verified) = blaze_lir::verify(func.view()) else { panic!("func verifies") };
        let Ok((mut rec, _)) = emit_record(verified, &MixedC, &blaze_tier::RoutinePlaces::NONE, crate::Isa { arch: crate::Arch::Arm64, lse: true, os: crate::Os::Linux }, alloc) else {
            panic!("emit_record must accept Named::WeakC and Named::C");
        };
        must_ok_msg(declare(&mut rec, &BasicDeclares), "declare");
        let Ok(sealed) = seal(rec) else { panic!("record must seal") };
        let bytes = encoded(&sealed, alloc);
        let Ok(view) = read_record(bytes.as_slice()) else { panic!("record must decode") };
        let weak_sym = Symbol::of_name("weak_sym");
        let strong_sym = Symbol::of_name("strong_sym");
        assert_eq!(view.targets(), 2);
        assert_eq!(view.target(0), Target { space: Space::Outside, symbol: strong_sym });
        assert_eq!(view.target(1), Target { space: Space::WeakOutside, symbol: weak_sym });
        assert_eq!(view.name(weak_sym), Some("weak_sym"));
        assert_eq!(view.name(strong_sym), Some("strong_sym"));
    }
}
