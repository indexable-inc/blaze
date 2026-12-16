//! Only positive bounds on Self carry coherence through the supertrait graph.

use std::format;
use std::string::String;
use std::vec::Vec;

use crate::coherence::{Orphan, is_coherent_or_intrinsic, orphan_check};
use crate::error::{Limit, SolveError, Stop};
use crate::facts::Ask;
use crate::testing::parse::parse_file;
use crate::testing::tys::TestTys;
use crate::testing::world::{World, def_of};

fn check_scoped(traits: &str, coherent: Result<bool, Stop>, orphan: Result<Orphan, Stop>) {
    let text = format!("trait Sized\nlang(copy) trait Copy\n{traits}\nscoped_impl impl@scoped Sub for u8");
    let file = parse_file(&text).expect("scoped impl declarations");
    let decls: Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
    let world = World::build(&decls).expect("scoped impl world");
    let ask = Ask::new(&world);
    let mut reads = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc());
    assert_eq!(is_coherent_or_intrinsic(&ask, &mut reads, def_of("trait", "Sub")), coherent);
    assert_eq!(orphan_check(&mut TestTys::new(), &ask, &mut reads, world.names.impls["scoped"]), orphan);
}

#[test]
fn scoped_impl_requires_a_complete_supertrait_walk() {
    let mut traits = String::from("trait Sub: T0\n");
    for i in 0..61 {
        traits.push_str(&format!("trait T{i}: T{}\n", i + 1));
    }
    // Sub, T0 through T61, Copy exactly fill the walk. One more trait must fail closed.
    check_scoped(&format!("{traits}trait T61: Copy"), Ok(true), Ok(Orphan::CoherentTraitNotScopable));
    let limit = Stop::Error(SolveError::Limit(Limit::Walk));
    check_scoped(&format!("{traits}trait T61: T62\ntrait T62: Copy"), Err(limit), Err(limit));
}

#[test]
fn associated_type_copy_bound_does_not_make_sub_coherent() {
    check_scoped("trait Super { type Item; }\ntrait Sub: Super<Item: Copy>", Ok(false), Ok(Orphan::Ok));
}

#[test]
fn negative_self_bound_does_not_make_sub_coherent() {
    check_scoped("trait Sub: !Copy", Ok(false), Ok(Orphan::Ok));
}
