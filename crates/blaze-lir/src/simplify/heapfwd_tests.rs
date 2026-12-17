//! Read-only clone forwarding must account for every pointer use and every path to a read.

use blaze_own::testing::TestHeap;

use super::{HeapFwdCallRole, dce::constant_of, forward_readonly_heap_clones};
use crate::{
    BlockKind, Builder, Flags, Func, IntCond, Op, Ty, Value, View,
    builder::{MemAttrs, Param, Variadic},
    func::{Conv, ParamFactsRec, RefId, RefKind, SlotKind},
    verify::verify_in,
};

const PTR: Param = Param::of(Ty::PTR);
const WORD: Param = Param::of(Ty::I64);
const INT: Param = Param::of(Ty::I32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Plain,
    ShortSource,
    UnstableSource,
    ShortCopy,
    DisjointStore,
    EmptyJoin,
    NullableEmptyJoin,
    NullableCompare,
    NullJoin,
    NonemptyBypass,
    NonemptyCompare,
    SourceStore,
    PossibleAlias,
    BranchStore,
    OpaqueCall,
    DestinationStore,
    EscapeCall,
    EscapeStore,
    EscapeReturn,
    DifferentLength,
    VolatileLoad,
    VolatileCopy,
    EarlyRead,
}

fn program(case: Case) -> Func<TestHeap> {
    let mut b = Builder::<TestHeap>::new_in(64, TestHeap);
    let result = if case == Case::EscapeReturn { PTR } else { INT };
    let mut source = PTR;
    source.facts.deref = if case == Case::ShortSource { 7 } else { 8 };
    source.facts.bits = if matches!(case, Case::NullableEmptyJoin | Case::NullableCompare) {
        ParamFactsRec::DEREF_OR_NULL
    } else {
        ParamFactsRec::NONNULL
    };
    if case != Case::UnstableSource {
        source.facts.bits |= ParamFactsRec::NOUNDEF;
    }
    let mut length = WORD;
    length.facts.bits = ParamFactsRec::NOUNDEF;
    // The straight-line load reads four bytes. The compare-only paths
    // also exercise zero-length copies and bypasses.
    let min = match case {
        Case::EmptyJoin | Case::NullableEmptyJoin | Case::NullableCompare | Case::NullJoin
        | Case::NonemptyBypass | Case::NonemptyCompare => 0,
        Case::ShortCopy => 3,
        Case::Plain | Case::ShortSource | Case::UnstableSource | Case::DisjointStore | Case::SourceStore
        | Case::PossibleAlias | Case::BranchStore | Case::OpaqueCall | Case::DestinationStore
        | Case::EscapeCall | Case::EscapeStore | Case::EscapeReturn | Case::DifferentLength
        | Case::VolatileLoad | Case::VolatileCopy | Case::EarlyRead => 4,
    };
    length.facts.range = Some((min, 8));
    let sig = b.sig(Conv::C, Variadic::No, &[source, PTR, length], &[result]);
    b.set_signature(sig);
    let shim = b.reference(RefKind::Func, 0);
    let allocate = b.reference(RefKind::Func, 1);
    let compare = b.reference(RefKind::Func, 2);
    let free = b.reference(RefKind::Func, 3);
    let opaque = b.reference(RefKind::Func, 4);
    let shim_sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    let alloc_sig = b.sig(Conv::C, Variadic::No, &[WORD, WORD], &[PTR]);
    let cmp_sig = b.sig(Conv::C, Variadic::No, &[PTR, PTR, WORD], &[INT]);
    let free_sig = b.sig(Conv::C, Variadic::No, &[PTR, WORD, WORD], &[]);
    let opaque_sig = b.sig(Conv::C, Variadic::No, &[PTR], &[]);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let src = b.param(Ty::PTR);
    let other = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let align = b.iconst(Ty::I64, 8);
    let zero = b.iconst(Ty::I64, 0);
    let bypass_len = if case == Case::NonemptyBypass { align } else { zero };
    let bypass = b.icmp(IntCond::Eq, len, bypass_len);
    let join = if matches!(case, Case::EmptyJoin | Case::NullableEmptyJoin | Case::NullJoin
        | Case::NonemptyBypass | Case::NonemptyCompare)
    {
        let copy = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);
        let alternate = if case == Case::NullJoin {
            b.null()
        } else {
            b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, align)
        };
        b.br(Flags::NONE, bypass, (join, &[alternate]), (copy, &[]));
        b.begin(copy);
        Some(join)
    } else {
        None
    };

    let _ = b.call(Flags::NONE, shim, shim_sig, &[]);
    let dst = b.call(Flags::NONE, allocate, alloc_sig, &[len, align]);
    if case == Case::EarlyRead {
        let _ = b.call(Flags::NONE, compare, cmp_sig, &[dst, other, len]);
    }
    let size = if case == Case::DifferentLength { align } else { len };
    let flags = if case == Case::VolatileCopy { Flags::VOLATILE } else { Flags::NONE };
    b.bulk(Op::Memcpy, flags, dst, src, size, MemAttrs::default());

    if case == Case::NullableCompare {
        // No load or other use that requires a positive allocation size.
        let cmp = b.call(Flags::NONE, compare, cmp_sig, &[dst, other, len]);
        b.ret(&[cmp]);
        return b.finish_checked().unwrap();
    }

    if let Some(join) = join {
        b.jump((join, &[dst]));
        b.begin(join);
        let merged = b.param(Ty::PTR);
        let null = b.null();
        let nonnull = b.icmp(IntCond::Ne, merged, null);
        let count = if case == Case::NonemptyCompare { align } else { len };
        let cmp = b.call(Flags::NONE, compare, cmp_sig, &[other, merged, count]);
        let sentinel = b.iconst(Ty::I32, 42);
        let answer = b.select(Flags::NONE, nonnull, cmp, sentinel);
        let release = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.br(Flags::NONE, bypass, (exit, &[]), (release, &[]));
        b.begin(release);
        let _ = b.call(Flags::NONE, free, free_sig, &[merged, len, align]);
        b.jump((exit, &[]));
        b.begin(exit);
        b.ret(&[answer]);
        return b.finish_checked().unwrap();
    }

    match case {
        Case::SourceStore => b.store(Flags::NONE, len, src, 0, MemAttrs::default()),
        Case::PossibleAlias => b.store(Flags::NONE, len, other, 0, MemAttrs::default()),
        Case::DestinationStore => b.store(Flags::NONE, len, dst, 0, MemAttrs::default()),
        Case::DisjointStore => {
            let slot = b.slot(8, 3, SlotKind::Temp);
            let local = b.slot_addr(slot);
            b.store(Flags::NONE, len, local, 0, MemAttrs::default());
        }
        Case::BranchStore => {
            let modify = b.create_block(BlockKind::Normal);
            let read = b.create_block(BlockKind::Normal);
            let small = b.icmp(IntCond::Eq, len, align);
            b.br(Flags::NONE, small, (modify, &[]), (read, &[]));
            b.begin(modify);
            b.store(Flags::NONE, len, src, 0, MemAttrs::default());
            b.jump((read, &[]));
            b.begin(read);
        }
        Case::OpaqueCall => {
            let _ = b.call(Flags::NONE, opaque, opaque_sig, &[src]);
        }
        Case::Plain | Case::ShortSource | Case::UnstableSource | Case::ShortCopy
        | Case::EmptyJoin | Case::NullableEmptyJoin | Case::NullableCompare
        | Case::NullJoin | Case::NonemptyBypass | Case::NonemptyCompare
        | Case::EscapeCall | Case::EscapeStore
        | Case::EscapeReturn | Case::DifferentLength | Case::VolatileLoad | Case::VolatileCopy | Case::EarlyRead => {}
    }

    let flags = if case == Case::VolatileLoad { Flags::VOLATILE } else { Flags::INBOUNDS };
    let word = b.load(Ty::I32, flags, dst, 0, MemAttrs::aligned(3));
    let cmp = b.call(Flags::NONE, compare, cmp_sig, &[dst, other, len]);
    let answer = b.binary(Op::Add, Flags::NONE, word, cmp);
    // These uses occur *after* the final read, outside the clobber check.
    if case == Case::EscapeReturn {
        b.ret(&[dst]);
    } else {
        if case == Case::EscapeCall {
            let _ = b.call(Flags::NONE, opaque, opaque_sig, &[dst]);
        }
        if case == Case::EscapeStore {
            b.store(Flags::NONE, dst, other, 0, MemAttrs::default());
        }
        let _ = b.call(Flags::NONE, free, free_sig, &[dst, len, align]);
        b.ret(&[answer]);
    }
    b.finish_checked().unwrap()
}

fn rewrite(case: Case, expected: u32) -> Func<TestHeap> {
    let input = program(case);
    let view = input.view();
    let classify = |id, argc| match (view.reference(RefId(id)).place, argc) {
        (0, 0) => HeapFwdCallRole::NoAllocShim,
        (1, 2) => HeapFwdCallRole::Alloc { size_arg: 0 },
        (2, 3) => HeapFwdCallRole::ReadOnlyMemCmp { lhs_arg: 0, rhs_arg: 1, len_arg: 2 },
        (3, 3) => HeapFwdCallRole::Dealloc { ptr_arg: 0 },
        (4, 1) => HeapFwdCallRole::ClobberingCall,
        unexpected => panic!("unexpected test call {unexpected:?}"),
    };
    let out = forward_readonly_heap_clones(view, classify, TestHeap).unwrap();
    verify_in(out.func.view(), TestHeap).unwrap();
    assert_eq!(out.stats.clones_forwarded, expected, "{case:?}");
    if expected == 0 {
        assert_eq!(out.func.view(), view, "{case:?}");
    }
    out.func
}

fn check_compare(view: View<'_>, args: &[u32]) {
    assert!(!view.ops.contains(&Op::Memcpy.to_byte()));
    let mut calls = (0..view.len()).filter(|&i| view.op(i) == Op::Call);
    let mut operands = view.operands(calls.next().unwrap());
    assert_eq!(view.reference(operands.reference()).place, 2);
    let _ = operands.sig();
    assert_eq!(operands.values().0, args);
    assert_eq!(calls.next(), None);
}

#[test]
fn forwards_load_and_compare_and_drops_destination_alignment() {
    for case in [Case::Plain, Case::DisjointStore] {
        let out = rewrite(case, 1);
        let view = out.view();
        check_compare(view, &[0, 1, 2]);
        let load = (0..view.len()).find(|&i| view.op(i) == Op::Load).unwrap();
        assert_eq!(view.operands(load).value(), Value(0));
        assert!(!view.flags(load).contains(Flags::INBOUNDS));
        assert_eq!(view.mem_attrs(load).map_or(0, |m| m.align), 0);
        assert_eq!(view.ops.contains(&Op::Store.to_byte()), case == Case::DisjointStore);
    }
}

#[test]
fn requires_a_stable_source_and_bounds_for_both_copy_and_load() {
    rewrite(Case::ShortSource, 0);
    rewrite(Case::UnstableSource, 0);
    rewrite(Case::ShortCopy, 0);
}

#[test]
fn preserves_libc_compare_arguments_when_source_can_be_null_at_zero_length() {
    rewrite(Case::NullableEmptyJoin, 0);
    rewrite(Case::NullableCompare, 0);
}

#[test]
fn forwards_empty_copy_with_nonnull_source() {
    let out = rewrite(Case::EmptyJoin, 1);
    let view = out.view();
    check_compare(view, &[1, 0, 2]);
    let select = (0..view.len()).find(|&i| view.op(i) == Op::Select).unwrap();
    let nonnull = view.operands(select).value();
    assert_eq!(constant_of(&view, nonnull.0), Some(1));
}

#[test]
fn refuses_a_join_that_can_read_bytes_from_the_alternate_pointer() {
    for case in [Case::NonemptyBypass, Case::NonemptyCompare] {
        rewrite(case, 0);
    }
}

#[test]
fn refuses_clobbers_on_any_path_to_a_read() {
    for case in [Case::SourceStore, Case::PossibleAlias, Case::BranchStore, Case::OpaqueCall] {
        rewrite(case, 0);
    }
}

#[test]
fn refuses_mutation_escape_or_a_nullable_join() {
    for case in [Case::DestinationStore, Case::EscapeCall, Case::EscapeStore, Case::EscapeReturn, Case::NullJoin] {
        rewrite(case, 0);
    }
}

#[test]
fn refuses_mismatched_volatile_or_out_of_order_copies() {
    for case in [Case::DifferentLength, Case::VolatileLoad, Case::VolatileCopy, Case::EarlyRead] {
        rewrite(case, 0);
    }
}
