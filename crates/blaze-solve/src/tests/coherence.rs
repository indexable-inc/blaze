//! Only positive bounds on Self carry coherence through the supertrait graph.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::coherence::{Orphan, is_coherent_or_intrinsic, orphan_check};
use crate::error::{Limit, SolveError, Stop};
use crate::facts::Ask;
use crate::testing::parse::{Parsed, parse_file};
use crate::testing::tys::TestTys;
use crate::testing::world::{World, def_of};

fn check_scoped(traits: &str, coherent: Result<bool, Stop>, orphan: Result<Orphan, Stop>) -> Parsed<()> {
    let text = format!("trait Sized\nlang(copy) trait Copy\n{traits}\nscoped_impl impl@scoped Sub for u8");
    let file = parse_file(&text)?;
    let decls: Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
    let world = World::build(&decls)?;
    let ask = Ask::new(&world);
    let alloc = blaze_own::testing::heap().alloc();
    let mut reads = crate::readlog::ReadLog::new_in(alloc);
    assert_eq!(is_coherent_or_intrinsic(&ask, &mut reads, def_of("trait", "Sub")), coherent);
    let result = with alloc = alloc {
        orphan_check(&mut TestTys::new(), &ask, &mut reads, world.names.impls["scoped"])
    };
    assert_eq!(result, orphan);
    Ok(())
}

#[test]
fn scoped_impl_requires_a_complete_supertrait_walk() -> Parsed<()> {
    let mut traits = String::from("trait Sub: T0\n");
    for i in 0..61 {
        traits.push_str(&format!("trait T{i}: T{}\n", i + 1));
    }
    // Sub, T0 through T61, Copy exactly fill the walk. One more trait must fail closed.
    check_scoped(&format!("{traits}trait T61: Copy"), Ok(true), Ok(Orphan::CoherentTraitNotScopable))?;
    let limit = Stop::Error(SolveError::Limit(Limit::Walk));
    check_scoped(&format!("{traits}trait T61: T62\ntrait T62: Copy"), Err(limit), Err(limit))?;
    Ok(())
}

#[test]
fn associated_type_copy_bound_does_not_make_sub_coherent() -> Parsed<()> {
    check_scoped("trait Super { type Item; }\ntrait Sub: Super<Item: Copy>", Ok(false), Ok(Orphan::Ok))?;
    Ok(())
}

#[test]
fn negative_self_bound_does_not_make_sub_coherent() -> Parsed<()> {
    check_scoped("trait Sub: !Copy", Ok(false), Ok(Orphan::Ok))?;
    Ok(())
}

#[test]
fn gat_lifetimes_share_the_items_arity_with_type_and_const_slots() -> Result<(), SolveError> {
    use crate::coherence::fresh_for;
    use crate::error::Malformed;
    use crate::facts::{ImplAssoc, ImplFlags, ImplHeader, ImplPolarity, Portable};
    use crate::fold::Scratch;
    use crate::term::{Def, List, Mutbl, Ty, TyKind, VarKind};
    use crate::tys::Tys;

    let alloc = blaze_own::testing::heap().alloc();
    let mut scratch = Scratch::new_in(alloc);
    let mut tys = TestTys::new();
    let mut layout = |generics, own_generics, head, value| {
        let h = ImplHeader {
            generics,
            polarity: ImplPolarity::Positive,
            flags: ImplFlags::default(),
            trait_: Def(1),
            args: List { start: 0, len: 1 },
            where_clauses: &[],
            where_clause_bounds: &[],
            assoc: &[ImplAssoc { trait_item: Def(2), value, own_generics, is_default: false }],
            portable: Portable {
                nodes: &[
                    TyKind::Bool, TyKind::ReParam(0), TyKind::ReParam(1),
                    TyKind::Param(0), TyKind::ConstParam(1),
                    TyKind::Ref(Ty(1), Ty(0), Mutbl::Not),
                    TyKind::Ref(Ty(1), Ty(3), Mutbl::Not),
                    TyKind::Array(Ty(3), Ty(4)),
                    TyKind::Ref(Ty(2), Ty(7), Mutbl::Not),
                ],
                lists: &[head],
            },
            digest: 0,
        };
        let fresh = fresh_for(&mut tys, &mut scratch, &h, alloc)?;
        Ok::<Vec<VarKind>, SolveError>(fresh.iter().map(|&t| {
            let TyKind::Infer(v) = tys.kind(t) else { panic!("expected a fresh parameter") };
            v.kind
        }).collect())
    };
    // Item<'a> = &'a bool on a concrete impl, then Item<'a> = &'a T.
    assert!(layout(0, 1, Ty(0), Ty(5))?.is_empty());
    assert_eq!(layout(1, 1, Ty(3), Ty(6))?, [VarKind::Ty]);
    // The second lifetime belongs to the item. Both T and N belong to the impl.
    assert_eq!(layout(3, 1, Ty(6), Ty(8))?, [VarKind::Region, VarKind::Ty, VarKind::Const]);
    // One item slot cannot simultaneously supply a lifetime and a type.
    assert!(matches!(layout(0, 1, Ty(0), Ty(6)), Err(SolveError::Malformed(Malformed::Param { .. }))));
    assert!(matches!(layout(2, 1, Ty(6), Ty(8)), Err(SolveError::Malformed(Malformed::Param { .. }))));
    // The head already uses the only impl slot for a lifetime.
    assert!(matches!(layout(1, 1, Ty(5), Ty(7)), Err(SolveError::Malformed(Malformed::Param { .. }))));
    Ok(())
}
