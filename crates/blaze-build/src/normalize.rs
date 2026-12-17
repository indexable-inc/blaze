//! Associated types at an instance: every type the build lowers at an instance passes through
//! [`crate::instance::ground_with`], which substitutes the instance's arguments and then, here,
//! replaces each projection `<A as Trait<..>>::Name` by the type the front end's solver
//! normalizes it to ([`LayoutFacts::normalize`]).
//!
//! The Reference, "Associated Items", "Associated types": "An associated type declaration
//! declares a signature for associated type definitions"; "Paths", "Qualified paths": "`<S as
//! T1>::f()` ... Fully qualified paths allow for disambiguating the path for trait
//! implementations". At an instance every argument is concrete, so a projection names exactly
//! one impl's definition: the solver answers it, and that answer may itself be a projection
//! (`type Item = <I as Iterator>::Item`), which is normalized again. That is a work list over
//! rounds of the ground table, never a recursion, bounded by [`ROUNDS`].

use blaze_own::{Alloc, cap::Vec};
use crate::guarded::scratch as scratch_vec;
use blaze_typeck::{List, PNode, PTy, PortableTys};

use crate::BuildError;
use crate::layout::LayoutFacts;

/// How many rounds of answers a type may need before it holds no projection. A chain of
/// definitions each naming the next projection settles in one round per link; a longer chain is
/// refused (rule 18: a count, never a hang).
pub(crate) const ROUNDS: u32 = 64;

/// Result of normalizing one associated-type projection `<args[0] as trait_<args[1..]>>::name`.
///
/// Distinguishing [`NormStep::Reduced`] from [`NormStep::Irreducible`] ensures
/// [`normalize_ground`] halts in 1 step on intentionally symbolic projections (such as polymorphic
/// Effect AIR bodies) instead of spinning [`ROUNDS`] rounds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NormStep {
    /// The projection reduced to a new ground type (which may contain further projections to
    /// normalize in a subsequent round).
    Reduced(PTy),
    /// The projection is intentionally irreducible (for example, a polymorphic symbolic alias in
    /// Effect AIR): keep this type as-is and do not schedule another normalization round for it.
    Irreducible(PTy),
}

impl NormStep {
    /// The resulting ground type, regardless of whether reduction occurred.
    #[inline]
    pub const fn ty(self) -> PTy {
        match self {
            Self::Reduced(ty) | Self::Irreducible(ty) => ty,
        }
    }
}

fn full<E>(_: E) -> BuildError {
    BuildError::Malformed { what: "the ground table is full" }
}

fn past<E>(_: E) -> BuildError {
    BuildError::Malformed { what: "a type index past the ground table" }
}

/// Ground type `top` with every projection it reaches normalized by `facts`. A projection the
/// solver does not answer is refused naming it ([`BuildError::Projection`]); one whose
/// answers do not settle within [`ROUNDS`] is refused naming it too.
pub(crate) fn normalize_ground(
    ground: &mut PortableTys<'_>,
    top: PTy,
    facts: &dyn LayoutFacts,
    scratch: Alloc<'_>,
) -> Result<PTy, BuildError> {
    normalize_ground_steps(ground, top, facts, scratch).map(|(ty, _)| ty)
}

/// Core fixed-point driver for [`normalize_ground`], also returning the exact number of rounds
/// executed so tests can directly assert single-step termination on [`NormStep::Irreducible`].
fn normalize_ground_steps(
    ground: &mut PortableTys<'_>,
    top: PTy,
    facts: &dyn LayoutFacts,
    scratch: Alloc<'_>,
) -> Result<(PTy, u32), BuildError> {
    with alloc = scratch {
        normalize_rounds(ground, top, facts)
    }
}

fn normalize_rounds(
    ground: &mut PortableTys<'_>,
    mut top: PTy,
    facts: &dyn LayoutFacts,
) -> Result<(PTy, u32), BuildError> using alloc: Alloc<'_> {
    let mut reached = scratch_vec(Vec::<u32>::new(), alloc);
    let mut walk = crate::instance::SparseReach::new_in(alloc);
    let mut mapped = scratch_vec(Vec::<PTy>::new(), alloc);
    // Whether each mapped type may still hold a projection (a solver's answer, or a node over one):
    // a projection whose arguments are dirty waits for the next round, so the solver is only
    // ever asked with concrete arguments.
    let mut dirty = scratch_vec(Vec::<bool>::new(), alloc);
    let mut children = scratch_vec(Vec::<PTy>::new(), alloc);
    let mut list = scratch_vec(Vec::<PTy>::new(), alloc);
    // Ground aliases already proven `NormStep::Irreducible` in an earlier round of this call:
    // skip re-querying them in O(1) when a sibling projection drives additional rounds.
    let mut irreducible: crate::instance::PtyMap<(), Alloc<'_>> =
        crate::instance::PtyMap::new_in(alloc);
    let mut last = None;
    for round in 0..ROUNDS {
        walk.collect(ground.view(), top, &mut reached, |_| false, "a type index past the ground table")?;
        mapped.clear();
        dirty.clear();
        let mut met = false;
        for &at in reached.iter() {
            let node = ground.view().node(PTy(at)).map_err(past)?;
            children.clear();
            crate::instance::each_child_cap(ground.view(), node, &mut children)?;
            let mut changed = false;
            let mut child_dirty = false;
            for &c in children.iter() {
                let ci = crate::instance::reach_index(&reached, c)?;
                changed |= *mapped.get(ci).ok_or_else(|| past(()))? != c;
                child_dirty |= *dirty.get(ci).ok_or_else(|| past(()))?;
            }
            if let PNode::Alias { trait_, name, args } = node {
                last = Some((trait_, name));
                let args = if changed { remap_list(ground, args, &reached, &mapped, &mut list)? } else { args };
                if child_dirty {
                    met = true;
                    mapped.push(ground.intern(PNode::Alias { trait_, name, args }).map_err(full)?);
                    dirty.push(true);
                } else if !changed && irreducible.get(PTy(at)).is_some() {
                    mapped.push(PTy(at));
                    dirty.push(false);
                } else {
                    list.clear();
                    list.extend_from_slice(ground.view().list(args).map_err(past)?);
                    match facts.normalize(trait_, name, &list, ground)? {
                        NormStep::Reduced(normalized) => {
                            mapped.push(normalized);
                            met = true;
                            dirty.push(true);
                        }
                        NormStep::Irreducible(kept) => {
                            mapped.push(kept);
                            dirty.push(false);
                            irreducible.set(kept, ());
                        }
                    }
                }
                continue;
            }
            dirty.push(child_dirty);
            if !changed {
                mapped.push(PTy(at));
                continue;
            }
            let m = |t: PTy| -> Result<PTy, BuildError> {
                mapped.get(crate::instance::reach_index(&reached, t)?).copied().ok_or_else(|| past(()))
            };
            let new = match node {
                PNode::Tuple(l) => PNode::Tuple(remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::Record(s, l) => PNode::Record(s, remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::Union(l) => PNode::Union(remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::Adt(k, l) => PNode::Adt(k, remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::FnDef(k, l) => PNode::FnDef(k, remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::FnPtr(l, h) => PNode::FnPtr(remap_list(ground, l, &reached, &mapped, &mut list)?, h),
                PNode::Closure { owner, ordinal, args } => {
                    PNode::Closure { owner, ordinal, args: remap_list(ground, args, &reached, &mapped, &mut list)? }
                }
                PNode::Coroutine { owner, ordinal, args } => {
                    PNode::Coroutine { owner, ordinal, args: remap_list(ground, args, &reached, &mapped, &mut list)? }
                }
                PNode::Opaque(k, l) => PNode::Opaque(k, remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::Dynamic(l) => PNode::Dynamic(remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::ExTrait(k, l) => PNode::ExTrait(k, remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::ExProj { trait_, name, args, term } => {
                    PNode::ExProj { trait_, name, args: remap_list(ground, args, &reached, &mapped, &mut list)?, term: m(term)? }
                }
                PNode::Pat(t, l) => PNode::Pat(m(t)?, remap_list(ground, l, &reached, &mapped, &mut list)?),
                PNode::Ref(mu, t) => PNode::Ref(mu, m(t)?),
                PNode::OutRef(t) => PNode::OutRef(m(t)?),
                PNode::Ptr(mu, t) => PNode::Ptr(mu, m(t)?),
                PNode::Slice(t) => PNode::Slice(m(t)?),
                PNode::Array(t, len) => PNode::Array(m(t)?, m(len)?),
                PNode::ConstValue { ty, bits } => PNode::ConstValue { ty: m(ty)?, bits },
                PNode::Future(..) => return Err(BuildError::UnsupportedSig { what: "a projection inside a future's type" }),
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                | PNode::Str | PNode::Never | PNode::Param(_) | PNode::ConstParam(_) | PNode::Alias { .. }
                | PNode::Infer | PNode::Error | PNode::ExAuto(_) | PNode::Foreign(_) => {
                    return Err(BuildError::Malformed { what: "unexpected changed child during type normalization" });
                }
            };
            mapped.push(ground.intern(new).map_err(full)?);
        }
        top = *mapped.last().ok_or(BuildError::Malformed { what: "a type index past the ground table" })?;
        if !met {
            return Ok((top, round + 1));
        }
    }
    let (trait_, name) = last.ok_or(BuildError::Malformed { what: "a projection round with no projection" })?;
    Err(BuildError::Projection { trait_, name })
}

/// List `l` of `ground`, each element replaced by its `mapped` form, interned.
fn remap_list(
    ground: &mut PortableTys<'_>,
    l: List,
    reached: &[u32],
    mapped: &[PTy],
    list: &mut Vec<PTy>,
) -> Result<List, BuildError> using alloc: Alloc<'_> {
    list.clear();
    for &t in ground.view().list(l).map_err(past)? {
        list.push(*mapped.get(crate::instance::reach_index(reached, t)?).ok_or_else(|| past(()))?);
    }
    ground.intern_list(list).map_err(full)
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;

    use blaze_typeck::{Adt, ItemKey, Name, PNode, PTy, PortableTys, UintTy};

    use super::{NormStep, normalize_ground_steps};
    use crate::BuildError;
    use crate::layout::{LayoutFacts, Missing, ReprAttrs, ValidRange};

    struct SymbolicFacts {
        symbolic_trait: ItemKey,
        step1_trait: ItemKey,
        step2_trait: ItemKey,
        calls: Cell<u32>,
    }

    impl LayoutFacts for SymbolicFacts {
        fn adt(&self, _: ItemKey) -> Option<Adt<'_>> {
            None
        }

        fn repr(&self, _: ItemKey) -> Result<ReprAttrs, Missing> {
            Ok(ReprAttrs::RUST)
        }

        fn discriminant(&self, _: ItemKey, _: u32) -> Result<Option<i128>, Missing> {
            Ok(None)
        }

        fn valid_range(&self, _: ItemKey) -> Result<ValidRange, Missing> {
            Ok(ValidRange::default())
        }

        fn normalize(
            &self,
            trait_: ItemKey,
            name: Name,
            args: &[PTy],
            ground: &mut PortableTys<'_>,
        ) -> Result<NormStep, BuildError> {
            self.calls.set(self.calls.get() + 1);
            if trait_ == self.symbolic_trait {
                let args = ground.intern_list(args).map_err(super::full)?;
                let kept = ground.intern(PNode::Alias { trait_, name, args }).map_err(super::full)?;
                return Ok(NormStep::Irreducible(kept));
            }
            if trait_ == self.step1_trait {
                let args = ground.intern_list(args).map_err(super::full)?;
                let next = ground
                    .intern(PNode::Alias { trait_: self.step2_trait, name, args })
                    .map_err(super::full)?;
                return Ok(NormStep::Reduced(next));
            }
            if trait_ == self.step2_trait {
                let u64_ty = ground.intern(PNode::Uint(UintTy::U64)).map_err(super::full)?;
                return Ok(NormStep::Reduced(u64_ty));
            }
            Err(BuildError::Projection { trait_, name })
        }
    }

    #[track_caller]
    fn require_success<T, E: core::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
        match result {
            Ok(value) => value,
            Err(err) => panic!("{context}: {err:?}"),
        }
    }

    #[test]
    fn normalization_rewrites_pattern_bounds_with_the_base() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut g = PortableTys::new_in(alloc);
        let facts = SymbolicFacts {
            symbolic_trait: ItemKey(10),
            step1_trait: ItemKey(11),
            step2_trait: ItemKey(12),
            calls: Cell::new(0),
        };
        let base = require_success(g.intern(PNode::Uint(UintTy::U64)), "intern type");
        let args = require_success(g.intern_list(&[base]), "intern list");
        let alias = require_success(
            g.intern(PNode::Alias { trait_: facts.step2_trait, name: Name::of("Bound"), args }),
            "intern type",
        );
        let mut pattern = |ty| {
            let bound = require_success(g.intern(PNode::ConstValue { ty, bits: 9 }), "intern type");
            let bounds = require_success(g.intern_list(&[bound, bound]), "intern list");
            require_success(g.intern(PNode::Pat(ty, bounds)), "intern type")
        };
        let input = pattern(alias);
        let expected = pattern(base);
        let (actual, rounds) = require_success(
            normalize_ground_steps(&mut g, input, &facts, alloc),
            "normalize pattern",
        );
        assert_eq!((actual, rounds), (expected, 2));
        assert_eq!(facts.calls.get(), 1);
    }

    #[test]
    fn irreducible_symbolic_alias_halts_in_one_step() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let param0 = require_success(ground.intern(PNode::Param(0)), "param0");
        let args = require_success(ground.intern_list(&[param0]), "args");
        let symbolic_trait = ItemKey(101);
        let alias = require_success(
            ground.intern(PNode::Alias { trait_: symbolic_trait, name: Name::of("Item"), args }),
            "alias",
        );

        let facts = SymbolicFacts {
            symbolic_trait,
            step1_trait: ItemKey(102),
            step2_trait: ItemKey(103),
            calls: Cell::new(0),
        };
        let (out, steps) = require_success(
            normalize_ground_steps(&mut ground, alias, &facts, alloc),
            "irreducible symbolic alias succeeds without spinning",
        );
        assert_eq!(out, alias);
        assert_eq!(steps, 1, "NormStep::Irreducible must halt in exactly 1 round");
        assert_eq!(facts.calls.get(), 1, "facts.normalize must be called once per irreducible alias");

        // Nested inside a composite type, an irreducible symbolic alias also halts in 1 step.
        facts.calls.set(0);
        let elems = require_success(ground.intern_list(&[alias, param0]), "tuple elems");
        let tuple = require_success(ground.intern(PNode::Tuple(elems)), "tuple");
        let (tuple_out, tuple_steps) = require_success(
            normalize_ground_steps(&mut ground, tuple, &facts, alloc),
            "composite over irreducible alias succeeds",
        );
        assert_eq!(tuple_out, tuple);
        assert_eq!(tuple_steps, 1, "composite over NormStep::Irreducible must halt in 1 round");
        assert_eq!(facts.calls.get(), 1);
    }

    #[test]
    fn reduced_alias_chain_continues_until_concrete_and_halts_with_symbolic_sibling() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let param0 = require_success(ground.intern(PNode::Param(0)), "param0");
        let u64_ty = require_success(ground.intern(PNode::Uint(UintTy::U64)), "u64");
        let args = require_success(ground.intern_list(&[param0]), "args");
        let symbolic_trait = ItemKey(201);
        let step1_trait = ItemKey(202);
        let step2_trait = ItemKey(203);

        let sym_alias = require_success(
            ground.intern(PNode::Alias { trait_: symbolic_trait, name: Name::of("Sym"), args }),
            "sym alias",
        );
        let red_alias = require_success(
            ground.intern(PNode::Alias { trait_: step1_trait, name: Name::of("Target"), args }),
            "red alias",
        );
        let pair_args = require_success(ground.intern_list(&[sym_alias, red_alias]), "pair args");
        let pair = require_success(ground.intern(PNode::Tuple(pair_args)), "pair");

        let facts = SymbolicFacts {
            symbolic_trait,
            step1_trait,
            step2_trait,
            calls: Cell::new(0),
        };
        let (out, steps) = require_success(
            normalize_ground_steps(&mut ground, pair, &facts, alloc),
            "mixed reducible + symbolic tuple settles",
        );
        let expected_args = require_success(ground.intern_list(&[sym_alias, u64_ty]), "expected args");
        let expected = require_success(ground.intern(PNode::Tuple(expected_args)), "expected");
        assert_eq!(out, expected);
        // Round 1: sym_alias (Irreducible, memoized) + red_alias -> step2_alias;
        // Round 2: sym_alias skipped + step2_alias -> u64;
        // Round 3: sym_alias skipped -> halt.
        assert_eq!(steps, 3, "2-link reduction plus 1 verification round with irreducible sibling");
        assert_eq!(
            facts.calls.get(),
            3,
            "irreducible sibling must be queried once, not re-queried on every subsequent round"
        );
    }

    #[test]
    fn self_returning_reduced_alias_still_trips_round_limit() {
        struct SelfLoopFacts {
            calls: Cell<u32>,
        }
        impl LayoutFacts for SelfLoopFacts {
            fn adt(&self, _: ItemKey) -> Option<Adt<'_>> { None }
            fn repr(&self, _: ItemKey) -> Result<ReprAttrs, Missing> { Ok(ReprAttrs::RUST) }
            fn discriminant(&self, _: ItemKey, _: u32) -> Result<Option<i128>, Missing> { Ok(None) }
            fn valid_range(&self, _: ItemKey) -> Result<ValidRange, Missing> { Ok(ValidRange::default()) }
            fn normalize(
                &self,
                trait_: ItemKey,
                name: Name,
                args: &[PTy],
                ground: &mut PortableTys<'_>,
            ) -> Result<NormStep, BuildError> {
                self.calls.set(self.calls.get() + 1);
                let args = ground.intern_list(args).map_err(super::full)?;
                let same = ground.intern(PNode::Alias { trait_, name, args }).map_err(super::full)?;
                Ok(NormStep::Reduced(same))
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let param0 = require_success(ground.intern(PNode::Param(0)), "param0");
        let args = require_success(ground.intern_list(&[param0]), "args");
        let loop_trait = ItemKey(301);
        let alias = require_success(
            ground.intern(PNode::Alias { trait_: loop_trait, name: Name::of("Loop"), args }),
            "alias",
        );

        let facts = SelfLoopFacts { calls: Cell::new(0) };
        let err = match normalize_ground_steps(&mut ground, alias, &facts, alloc) {
            Err(err) => err,
            Ok(value) => panic!("{}: got Ok({value:?})", "NormStep::Reduced returning the same alias must not silently converge"),
        };
        assert!(matches!(err, BuildError::Projection { trait_, .. } if trait_ == loop_trait));
        assert_eq!(facts.calls.get(), super::ROUNDS);
    }
}
