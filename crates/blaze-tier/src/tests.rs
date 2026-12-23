//! Piece 0 holds types; these tests pin the data in it (the arm64 description) and the two small
//! helpers a later piece would otherwise get wrong silently.

use crate::{ARM64, Emitted, Live, LoopHeader, Place, Reg, RegSet, TierError, TierName};

#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected success, got {error:?}"),
    }
}

#[test]
fn routine_places_match_the_legalizer_bits() {
    use blaze_lir::legalize::SoftFloat;
    let mut places = crate::RoutinePlaces::NONE;
    for r in SoftFloat::ALL {
        assert_eq!(places.place(r), None);
        places.bind(r, r.bit());
    }
    for r in SoftFloat::ALL {
        assert_eq!(places.place(r), Some(r.bit()));
    }
}

#[test]
fn feature_closure_includes_transitive_implications_and_cycles() {
    for arch in [crate::Arch::Arm64, crate::Arch::X86_64] {
        for feature in crate::features::table(arch) {
            let enabled = must_ok(crate::features::parse(arch, feature.rust));
            assert_eq!(enabled.contains(feature.rust), Some(true));
            for row in enabled.iter() {
                for name in row.implies {
                    assert_eq!(enabled.contains(name), Some(true));
                }
            }
        }
    }
}

#[test]
fn feature_union_requires_the_same_architecture() {
    let arm = crate::Features::empty(crate::Arch::Arm64);
    let x86 = crate::Features::empty(crate::Arch::X86_64);
    assert_eq!(arm.union(x86), None);
    assert_eq!(arm.union(arm), Some(arm));
}

/// The arm64 description's sets do not overlap where they must not: nothing allocatable is
/// scratch, an argument register, x18 (Apple's platform register), x29, x30 or 31 (sp/xzr).
/// Expected: passes. Fails if a mask is mistyped (each bit is named here).
#[test]
fn arm64_sets_are_disjoint() {
    assert!(ARM64.allocatable.0 & ARM64.scratch.0 == 0, "allocatable and scratch overlap");
    for reg in [0u8, 1, 2, 3, 4, 5, 6, 7, 8, 18, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] {
        assert!(!ARM64.allocatable.contains(Reg(reg)), "register {reg} must not be allocatable");
    }
    for reg in [9u8, 15, 19, 27, 28, 40, 47, 63] {
        assert!(ARM64.allocatable.contains(Reg(reg)), "register {reg} must be allocatable");
    }
    assert!(ARM64.scratch == RegSet::EMPTY.with(Reg(16)).with(Reg(17)));
    assert!(ARM64.run_context.is_none(), "D100 point 3: no reserved register");
    for &(a, b) in ARM64.save_pairs {
        assert!(ARM64.callee_saved.contains(a) && ARM64.callee_saved.contains(b), "pair {a:?} {b:?}");
    }
    assert_eq!(ARM64.allocatable.of(crate::RegClass::Gpr).len(), 17);
    assert_eq!(ARM64.allocatable.of(crate::RegClass::Fpr).len(), 24);
}

/// A loop header whose range runs past `live` gives `None`, never a shorter slice.
/// Expected: passes. Fails if `live_of` clamps.
#[test]
fn live_of_refuses_a_range_past_the_list() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Emitted::new_in(alloc);
    with alloc = alloc { out.live.push(Live { value: 3, place: Place::Reg(Reg(19)) }); }
    assert_eq!(out.live_of(LoopHeader { at: 0, first: 0, count: 1 }).map(<[Live]>::len), Some(1));
    assert!(out.live_of(LoopHeader { at: 0, first: 0, count: 2 }).is_none());
    assert!(out.live_of(LoopHeader { at: 0, first: u32::MAX, count: u32::MAX }).is_none());
}

#[test]
fn target_indices_stop_before_both_local_references() {
    use blaze_code::record::{OWN_CODE, OWN_RELRO};
    use crate::record::{FormError, checked_target_count};

    assert_eq!(checked_target_count(must_ok(usize::try_from(OWN_RELRO))), Ok(OWN_RELRO));
    assert_eq!(checked_target_count(must_ok(usize::try_from(OWN_CODE))), Err(FormError::TooLarge { what: "targets" }));
}

#[test]
fn outside_names_share_text_across_bindings_and_revalidate_public_rows() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Emitted::new_in(alloc);
    let names = ["a", "b", "c", "d", "e", "f", "g", "h", "i"];
    for name in names {
        out.outside(name);
    }
    out.names.swap(0, 1);
    for name in names {
        out.weak_outside(name);
    }
    assert_eq!(out.names.len(), names.len());
    assert_eq!(out.text.len(), names.len());
    assert!(out.names.pop().is_some());
    out.outside("i");
    assert_eq!(out.names.len(), names.len());
    let sealed = must_ok(crate::record::seal(out));
    assert_eq!(sealed.record().text.len(), names.len());
    assert_eq!(sealed.record().targets.len(), 2 * names.len());
}

#[test]
fn outside_rejects_a_conflicting_spelling_on_both_lookup_paths() {
    for count in [1, 9] {
        let mut out = Emitted::new_in(blaze_own::testing::heap().alloc());
        for &name in &["a", "b", "c", "d", "e", "f", "g", "h", "i"][..count] {
            out.outside(name);
        }
        let symbol = out.names[0].0;
        out.text[0] = b'z';
        out.weak_outside("a");
        assert_eq!(crate::record::seal(out).err(), Some(crate::record::FormError::NameText { symbol }));
    }
}

/// Every error names its tier. Expected: "the fast tier refused instruction 7: a vector shuffle".
#[test]
fn errors_name_the_tier() {
    let error = TierError::Refused { tier: TierName::Fast, inst: Some(7), what: "a vector shuffle" };
    let mut rendered = blaze_own::FixedString::<64>::new();
    assert!(core::fmt::write(&mut rendered, format_args!("{error}")).is_ok());
    assert_eq!(rendered.as_str(), "the fast tier refused instruction 7: a vector shuffle");
}

#[test]
fn arm64_calls_preserve_save_pairs_and_frame_only() {
    let mut saved = RegSet::EMPTY.with(ARM64.frame);
    for &(a, b) in ARM64.save_pairs {
        saved = saved.with(a).with(b);
    }
    assert_eq!(ARM64.callee_saved, saved);
    let call = crate::CallClobbers::C_ABI_ARM64;
    assert!(call.clobbers_gpr(30));
    assert_eq!(call.clobbered.0 & ARM64.callee_saved.0, 0);
}

#[test]
fn register_numbers_do_not_wrap_or_cross_classes() {
    let full = RegSet(u64::MAX);
    let call = crate::CallClobbers { clobbered: full };
    assert!(call.clobbers_gpr(31) && call.clobbers_fp(31));
    for number in 32..=u8::MAX {
        assert!(!call.clobbers_gpr(number));
        assert!(!call.clobbers_fp(number));
        if number >= 64 {
            let reg = Reg(number);
            assert!(!full.contains(reg));
            assert_eq!(RegSet::EMPTY.with(reg), RegSet::EMPTY);
            assert_eq!(full.without(reg), full);
        }
    }
}
