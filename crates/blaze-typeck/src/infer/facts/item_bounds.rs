//! An associated type's item bounds, elaborated: each written bound with the supertraits of its
//! trait, transitively.
//!
//! `trait Seq { type Error: Err2; }` with `trait Err2: Sized + Std` says, for every `A: Seq`,
//! that `<A as Seq>::Error` is an `Err2`, and so `Sized` and a `Std` as well. The Reference:
//!
//! - "Associated Items", "Associated Types": "The optional trait bounds must be fulfilled by the
//!   implementations of the type alias."
//! - "Traits", "Supertraits": "Supertraits are traits that are required to be implemented for a
//!   type to implement a specific trait. Furthermore, anywhere a generic or trait object is
//!   bounded by a trait, it has access to the associated items of its supertraits." and
//!   "Supertraits are declared by trait bounds on the `Self` type of a trait and transitively
//!   the supertraits of the traits declared in those trait bounds."
//!
//! The solver assembles a rigid alias's bounds from `TraitDef::item_bounds` and an opaque
//! type's from `OpaqueDef::bounds` as they are given (blaze-solve alias.rs
//! `push_alias_bounds`), and elaborates only a param env (eval.rs `env`): so the facts given
//! here are the elaborated list, as a param env's clauses are, for both alias kinds
//! (facts.rs `fill_trait` for associated types, `fill_opaque` for opaque types: `impl
//! FnMut(A) -> B` is filed with a `FnOnce` projection, and `FnMut<Args>: FnOnce<Args>` is
//! what makes it a `FnOnce`; suite/opaque_supertraits.rs). Without it a
//! call of a trait's fn by the trait's path, whose predicates are the trait's own clause and
//! its supertrait clauses (`Self: Err2`, `Self: Sized`, `Self: Std`), is refused at
//! `<A as Seq>::Error: Std`: tempo's "E0277: Error" (serde's `Deserialize` derive:
//! `_serde::de::Error::invalid_length(..)` where `SeqAccess::Error: de::Error` and
//! `de::Error: Sized + std::error::Error`).
//!
//! A supertrait clause is written over its trait's parameters (`Self` is `Param(0)`), in that
//! trait's own table; it is converted here with each parameter replaced by the bound's
//! argument at that index, which is already a solver term.

use blaze_own::cap::Vec;
use blaze_solve::term::{AliasKind as SAlias, Def as SDef, List as SList, Polarity, Pred, Rigid, Ty as STy, TyKind as K};

use super::{Conv, FactCache, INITIAL_ARGS, assoc_def, digest, table_index};
use crate::error::{CheckError, Limit, Malformed, Stop};
use crate::hash::StableHasher;
use crate::ids::ItemKey;
use crate::intern::ListIndex;
use crate::portable::{PNode, PTy};
use crate::world::{PClause, Question, Reads, World};

/// The most bounds one associated type's elaborated list holds (rule 18).
const MAX_ELABORATED: usize = 4096;

/// The memo table number of a supertrait clause being instantiated: no record table has it
/// (`FactCache::table` numbers them from 0 by count), and its entries are removed when the
/// instance is done, since another instance of the same table has other arguments.
const INSTANCE_TAB: usize = usize::MAX;

impl<'a> FactCache<'a> {
    /// The item bounds at `self.preds[start..]` of the synthetic associated type `assoc` whose
    /// item is the trait fn's opaque `opaque` (front2 rpitit.rs: an `impl Trait` of a trait fn,
    /// `<Self as Tr<..>>::{o}`), each with its `Self` made the projection: the opaque's
    /// predicates are written with `Self` the opaque `Opaque(o, X)`, which is by definition
    /// `<X0 as Tr<..>>::{o}` at the same arguments (its hidden type, rpitit.rs `Synthetic::alias`).
    /// RFC 3425 ("Return position `impl Trait` in traits"): the associated type's bounds are the
    /// `impl Trait`'s, so a rigid `<S as Tr>::{o}` (a `where S: Tr` in the env selects it, as
    /// tempo's `BasicEngineValidatorBuilder<..>: EngineValidatorBuilder<Node>`) is a `Future`
    /// with the written `Output` and `Send`. Kept with `Self` the opaque, the solver read them
    /// as no self bound of the projection (blaze-solve alias.rs `push_alias_bounds`) and
    /// answered "not a future" (a false E0277). A bound whose `Self` is anything else is kept.
    pub(super) fn opaque_self_as_projection(&mut self, start: usize, opaque: ItemKey, assoc: SDef) -> Result<(), Stop> {
        for i in start..self.preds.len() {
            let pred = *self.preds.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            match pred {
                Pred::Trait { trait_, args, polarity } => {
                    if let Some(args) = self.self_swapped(args, opaque, assoc)? {
                        *self.preds.get_mut(i).ok_or(CheckError::Limit(Limit::Table))? = Pred::Trait { trait_, args, polarity };
                    }
                }
                Pred::HostEffect { trait_, args, constness } => {
                    if let Some(args) = self.self_swapped(args, opaque, assoc)? {
                        *self.preds.get_mut(i).ok_or(CheckError::Limit(Limit::Table))? = Pred::HostEffect { trait_, args, constness };
                    }
                }
                Pred::Projection { alias, term } => {
                    let node = *self.nodes.get(crate::u32_to_usize(alias.0)).ok_or(CheckError::Malformed(Malformed::TypeOrder { node: alias.0, child: alias.0 }))?;
                    let K::Alias(rigid, SAlias::Projection, def, l) = node else { continue };
                    if let Some(l) = self.self_swapped(l, opaque, assoc)? {
                        let alias = STy(table_index(self.nodes.len())?);
                        self.nodes.try_push(K::Alias(rigid, SAlias::Projection, def, l)).map_err(|r| crate::error::table_alloc(r.why))?;
                        *self.preds.get_mut(i).ok_or(CheckError::Limit(Limit::Table))? = Pred::Projection { alias, term };
                    }
                }
                Pred::NormalizesTo { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
                | Pred::WellFormed(_) | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
                | Pred::DynCompatible(_) | Pred::ConstHolds { .. } | Pred::ForFields { .. }
                | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => {}
            }
        }
        Ok(())
    }

    /// `l` with its first term, the opaque `opaque` at arguments `X`, made the projection
    /// `assoc` at `X` (a new node and list; `l` is left as it is, other answers may hold it).
    /// `None` when `l` is empty or its first term is not that opaque.
    fn self_swapped(&mut self, l: SList, opaque: ItemKey, assoc: SDef) -> Result<Option<SList>, Stop> {
        if l.len == 0 {
            return Ok(None);
        }
        let malformed = || -> Stop { CheckError::Malformed(Malformed::TypeOrder { node: l.start, child: l.start }).into() };
        let end = crate::u32_to_usize(l.start.checked_add(l.len).ok_or_else(malformed)?);
        let original = self.lists.get(crate::u32_to_usize(l.start)..end).ok_or_else(malformed)?;
        let first = *original.first().ok_or_else(malformed)?;
        let node = *self.nodes.get(crate::u32_to_usize(first.0)).ok_or_else(malformed)?;
        let K::Alias(rigid, SAlias::Opaque, def, args) = node else { return Ok(None) };
        if def != SDef(opaque.0) {
            return Ok(None);
        }
        let projection = STy(table_index(self.nodes.len())?);
        self.nodes.try_push(K::Alias(rigid, SAlias::Projection, assoc, args)).map_err(|r| crate::error::table_alloc(r.why))?;
        let start = table_index(self.lists.len())?;
        self.lists.try_push(projection).map_err(|r| crate::error::table_alloc(r.why))?;
        for j in crate::u32_to_usize(l.start) + 1..end {
            let t = *self.lists.get(j).ok_or_else(malformed)?;
            self.lists.try_push(t).map_err(|r| crate::error::table_alloc(r.why))?;
        }
        Ok(Some(SList { start, len: l.len }))
    }

    /// Elaborates the item bounds at `self.preds[start..]` in place: for each trait bound
    /// `X: Tr<args>` there (those appended here too, so transitively), `Tr`'s supertrait
    /// clauses with `Tr`'s parameters replaced by `X, args`, each trait bound once. Returns a
    /// digest of the trait definitions read, for the row's digest.
    pub(super) fn elaborate_item_bounds<W: World>(&mut self, start: usize, reads: &mut Reads<'_, '_, W>) -> Result<u64, Stop> {
        if self.preds.len().checked_sub(start).ok_or(CheckError::Limit(Limit::Table))? > MAX_ELABORATED {
            return Err(CheckError::Limit(Limit::Supertraits).into());
        }
        let mut read = 0u64;
        let mut put = crate::scratch_vec(self.alloc);
        let mut subst = crate::scratch_vec(self.alloc);
        let mut seen = ListIndex::new_in(self.alloc);
        let mut indexed = start;
        let mut i = start;
        while i < self.preds.len() {
            let p = *self.preds.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            i += 1;
            let Pred::Trait { trait_, args, polarity: Polarity::Positive } = p else { continue };
            let k = ItemKey(trait_.0);
            let q = Question::TraitDef(k);
            let Some(t) = reads.trait_def(k)? else { return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()) };
            read = read.rotate_left(1) ^ digest("blaze-typeck item bound supertraits", &reads.digest(q)?);
            if t.supertraits.is_empty() {
                continue;
            }
            subst.clear();
            let terms = args.start.checked_add(args.len)
                .and_then(|end| self.lists.get(crate::u32_to_usize(args.start)..crate::u32_to_usize(end)))
                .ok_or(CheckError::Malformed(Malformed::NoRecord(q)))?;
            with alloc = self.alloc { subst.try_extend_from_slice(terms).map_err(crate::error::table_alloc)?; }
            let c = Conv { q, tab: INSTANCE_TAB, t: t.types };
            put.clear();
            // A failed substitution must not leave arguments in the next instance's memo.
            let result = (|| -> Result<(), Stop> {
                for cl in t.supertraits {
                    let Some(sp) = self.instantiate(c, k, *cl, &subst, &mut put)? else { continue };
                    if self.bound_listed(start, sp, &mut seen, &mut indexed)? {
                        continue;
                    }
                    if self.preds.len() - start >= MAX_ELABORATED {
                        return Err(CheckError::Limit(Limit::Supertraits).into());
                    }
                    self.preds.try_push(sp).map_err(|r| crate::error::table_alloc(r.why))?;
                }
                Ok(())
            })();
            for n in put.iter() {
                self.memo.remove(&(INSTANCE_TAB, *n));
            }
            result?;
        }
        Ok(read)
    }

    /// Whether the trait bound `p` is in `self.preds[from..]` already: the same trait and
    /// polarity over the same terms. A projection or const clause is never the same (its
    /// terms are made anew): it is listed again, which changes no answer.
    fn bound_listed(&self, from: usize, p: Pred, seen: &mut ListIndex<'a>, indexed: &mut usize) -> Result<bool, CheckError> {
        let Pred::Trait { trait_, args, polarity } = p else { return Ok(false) };
        let listed = self.preds.get(from..).ok_or(CheckError::Limit(Limit::Table))?;
        let terms = |l: SList| l.start.checked_add(l.len)
            .and_then(|end| self.lists.get(crate::u32_to_usize(l.start)..crate::u32_to_usize(end)));
        let Some(query) = terms(args) else { return Ok(false) };
        let same = |q: &Pred| match *q {
            Pred::Trait { trait_: t2, args: a2, polarity: p2 } => {
                t2 == trait_
                    && p2 == polarity
                    && a2.len == args.len
                    && terms(a2) == Some(query)
            }
            Pred::HostEffect { .. } | Pred::Projection { .. }
            | Pred::NormalizesTo { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
            | Pred::WellFormed(_) | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
            | Pred::DynCompatible(_) | Pred::ConstHolds { .. } | Pred::ForFields { .. }
            | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => false,
        };
        if listed.len() > crate::machine::NAME_HASH_THRESHOLD {
            // Index only appended predicates, including non-traits so ids stay relative to
            // `from`. A partially written list can change as terms are appended. Keep the
            // linear comparison until the whole prefix and the query have stable hashes.
            while *indexed < self.preds.len() {
                let Some(hash) = self.bound_hash(*self.preds.get(*indexed).ok_or(CheckError::Limit(Limit::Table))?) else { break };
                seen.push(hash)?;
                *indexed += 1;
            }
            if *indexed == self.preds.len() {
                if let Some(hash) = self.bound_hash(p) {
                    return Ok(seen.find(hash, |id| listed.get(crate::u32_to_usize(id)).is_some_and(same)).is_some());
                }
            }
        }
        Ok(listed.iter().any(same))
    }

    fn bound_hash(&self, p: Pred) -> Option<u64> {
        let Pred::Trait { trait_, args, .. } = p else { return Some(0) };
        let end = args.start.checked_add(args.len)?;
        let terms = self.lists.get(crate::u32_to_usize(args.start)..crate::u32_to_usize(end))?;
        let mut h = StableHasher::new("blaze-typeck item bound");
        h.u128(trait_.0);
        for term in terms {
            h.u32(term.0);
        }
        // Opposite polarities deliberately share a bucket. Only exact comparison decides.
        Some(h.finish())
    }

    /// The clause `cl` of `c`'s table (trait `of`'s supertraits) as a solver predicate, `Param(i)`
    /// and `ConstParam(i)` replaced by `subst[i]` (`FactCache::clauses`, substituting). `None`: a
    /// `where const` clause under the planted bug that drops them.
    fn instantiate(
        &mut self,
        c: Conv<'_>,
        of: ItemKey,
        cl: PClause,
        subst: &[STy],
        put: &mut Vec<u32>,
    ) -> Result<Option<Pred>, Stop> {
        let p = match cl {
            PClause::Trait { trait_, args } => {
                let site = crate::error::ParamSite::Supertrait { of, super_: trait_ };
                Pred::Trait { trait_: SDef(trait_.0), args: self.instance_list(c, args, subst, put, site)?, polarity: Polarity::Positive }
            }
            PClause::Projection { trait_, args, name, term } => {
                let site = crate::error::ParamSite::Supertrait { of, super_: trait_ };
                let d = assoc_def(trait_, name);
                self.record_name(d, trait_, name);
                let args = self.instance_list(c, args, subst, put, site)?;
                let term = self.instance_ty(c, term, subst, put, site)?;
                let alias = table_index(self.nodes.len())?;
                self.nodes.try_push(K::Alias(Rigid::No, SAlias::Projection, SDef(d), args)).map_err(|r| crate::error::table_alloc(r.why))?;
                Pred::Projection { alias: STy(alias), term }
            }
            PClause::Const { cond, args } => {
                #[cfg(test)]
                if self.drop_const_clauses {
                    return Ok(None);
                }
                let site = crate::error::ParamSite::Supertrait { of, super_: cond };
                Pred::ConstHolds { cond: SDef(cond.0), args: self.instance_list(c, args, subst, put, site)? }
            }
            PClause::ForFields { container, trait_, args } => {
                let site = crate::error::ParamSite::Supertrait { of, super_: trait_ };
                Pred::ForFields {
                    container: self.instance_ty(c, container, subst, put, site)?,
                    trait_: SDef(trait_.0),
                    args_after_self: self.instance_list(c, args, subst, put, site)?,
                }
            }
            // Outlives clauses are the borrow checker's (D148); the checker takes them as true.
            PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } | PClause::RowLacks { .. } => return Ok(None),
        };
        Ok(Some(p))
    }

    /// The list `l` of `c`'s table, each term instantiated ([`Self::instance_ty`]); `site` is
    /// named by a parameter past `subst`.
    fn instance_list(
        &mut self,
        c: Conv<'_>,
        l: crate::ids::List,
        subst: &[STy],
        put: &mut Vec<u32>,
        site: crate::error::ParamSite,
    ) -> Result<SList, Stop> {
        let items = c.t.list(l)?;
        let mut terms = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            terms.try_reserve_exact(items.len().min(INITIAL_ARGS)).map_err(crate::error::table_alloc)?;
            for &p in items {
                terms.try_push(self.instance_ty(c, p, subst, put, site)?).map_err(|r| crate::error::table_alloc(r.why))?;
            }
        }
        let start = table_index(self.lists.len())?;
        self.lists.try_extend_from_slice(&terms).map_err(crate::error::table_alloc)?;
        Ok(SList { start, len: l.len })
    }

    /// The solver term of `root` of `c`'s table with `Param(i)` and `ConstParam(i)` replaced by
    /// `subst[i]`: `FactCache::ty`'s walk (children first, by a work list; a child comes before
    /// its parent in the table, so it ends) under the instance's memo number, each node it
    /// enters there named in `put`. A parameter past `subst` is refused by name.
    fn instance_ty(
        &mut self,
        c: Conv<'_>,
        root: PTy,
        subst: &[STy],
        put: &mut Vec<u32>,
        site: crate::error::ParamSite,
    ) -> Result<STy, Stop> {
        self.work.value_mut().clear();
        with alloc = self.alloc { self.work.value_mut().try_push((root.0, false)).map_err(|r| crate::error::table_alloc(r.why))?; }
        while let Some((n, expanded)) = self.work.value_mut().pop() {
            if self.memo.contains_key(&(c.tab, n)) {
                continue;
            }
            let node = c.t.node(PTy(n)).map_err(Stop::from)?;
            if let PNode::Param(i) | PNode::ConstParam(i) = node {
                let Some(&s) = subst.get(crate::u32_to_usize(i)) else {
                    return Err(CheckError::Malformed(Malformed::Param { index: i, args: table_index(subst.len())?, site }).into());
                };
                with alloc = self.alloc { put.try_push(n).map_err(|r| crate::error::table_alloc(r.why))?; }
                self.memo.insert((c.tab, n), s);
                continue;
            }
            if !expanded {
                with alloc = self.alloc { self.work.value_mut().try_push((n, true)).map_err(|r| crate::error::table_alloc(r.why))?; }
                self.kids.value_mut().clear();
                with alloc = self.alloc { crate::portable::node_children(c.t, node, self.kids.value_mut())?; }
                for &ch in self.kids.iter() {
                    if ch >= n {
                        return Err(CheckError::Malformed(Malformed::TypeOrder { node: n, child: ch }).into());
                    }
                    with alloc = self.alloc { self.work.value_mut().try_push((ch, false)).map_err(|r| crate::error::table_alloc(r.why))?; }
                }
                continue;
            }
            let k = self.convert(c, PTy(n), node)?;
            let s = STy(table_index(self.nodes.len())?);
            self.nodes.try_push(k).map_err(|r| crate::error::table_alloc(r.why))?;
            with alloc = self.alloc { put.try_push(n).map_err(|r| crate::error::table_alloc(r.why))?; }
            self.memo.insert((c.tab, n), s);
        }
        self.memo.get(&(c.tab, root.0)).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }).into())
    }
}

#[cfg(test)]
#[test]
fn indexed_bounds_compare_terms_and_polarity_and_only_dedup_traits() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut cache = FactCache::new_in(alloc);
    cache.lists.extend_from_slice(&[STy(1), STy(2), STy(1), STy(2), STy(1), STy(3)]);
    let bound = |start, polarity| Pred::Trait { trait_: SDef(7), args: SList { start, len: 2 }, polarity };
    cache.preds.push(bound(0, Polarity::Negative)); // An earlier item's bounds are out of scope.
    let from = cache.preds.len();
    for _ in 0..crate::machine::NAME_HASH_THRESHOLD {
        cache.preds.push(bound(0, Polarity::Positive));
    }
    let mut seen = ListIndex::new_in(alloc);
    let mut indexed = from;
    assert!(cache.bound_listed(from, bound(2, Polarity::Positive), &mut seen, &mut indexed).expect("index bounds"));
    assert_eq!(indexed, from);
    cache.preds.push(bound(0, Polarity::Positive));
    assert!(cache.bound_listed(from, bound(2, Polarity::Positive), &mut seen, &mut indexed).expect("index bounds"));
    assert_eq!(indexed, cache.preds.len());
    for p in [bound(4, Polarity::Positive), bound(2, Polarity::Negative)] {
        assert!(!cache.bound_listed(from, p, &mut seen, &mut indexed).expect("index bounds"));
        cache.preds.push(p);
        assert!(cache.bound_listed(from, p, &mut seen, &mut indexed).expect("index bounds"));
    }
    for p in [Pred::Projection { alias: STy(1), term: STy(2) }, Pred::ConstHolds { cond: SDef(9), args: SList::EMPTY }] {
        cache.preds.push(p);
        assert!(!cache.bound_listed(from, p, &mut seen, &mut indexed).expect("index bounds"));
    }
    assert!(cache.bound_listed(from, bound(0, Polarity::Negative), &mut seen, &mut indexed).expect("index bounds"));
    assert_eq!(indexed, cache.preds.len());

    // An incomplete list must not acquire a permanent hash before the second slot exists.
    cache.preds.push(bound(5, Polarity::Positive));
    let query = bound(6, Polarity::Positive);
    assert!(!cache.bound_listed(from, query, &mut seen, &mut indexed).expect("partial prefix"));
    assert_eq!(indexed + 1, cache.preds.len());
    cache.lists.extend_from_slice(&[STy(3), STy(3)]);
    assert!(cache.bound_listed(from, query, &mut seen, &mut indexed).expect("complete prefix"));
    assert_eq!(indexed, cache.preds.len());
}
