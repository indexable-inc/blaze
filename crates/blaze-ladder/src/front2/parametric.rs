//! Function declarations are obligations. Only complete checked evidence can publish
//! a proof. A head imported without this column has no permission to erase types.
//! Type arguments use dense declaration order, including parent and anonymous types
//! but excluding lifetimes and consts. A cache using the oracle must fix consts separately.

use core::cell::Cell;

use blaze_build::intrinsics::Which;
use blaze_build::parametric_mono::{HeadParametricOracle, TargetAbi};
use blaze_effects::Args;
use blaze_ids::{ContentId, Hasher};
use blaze_surface::Range;
use blaze_typeck::{ItemKey, Name, PNode, PTy};
pub use blaze_typeck::parametric::{ParametricBitMask as ParametricHeadFlags, type_index};
use blaze_typeck::parametric::{
    LayoutDependenceMask, NominalIntrinsicKind, NominalOptOutMask, ParametricBodyEvidence, ParametricCalleeSummary,
    ParametricBodyUse, ParametricDecl, ParametricIntrinsic, ParametricProof, ParametricViolation,
    argument_params, check_parametric_body,
};

use super::heads::{FnHead, Store, is_blaze_attr};
use super::keys::{MemberKind, Origin, member_key_of};
use super::poly_canon::{AnalysisFacts, IntrinsicClass};
use super::source::NamesSource;
use super::types::{SelfTy, Why};

const _: [(); 8] = [(); core::mem::size_of::<ParametricHeadFlags>()];

/// Active attribute after cfg expansion. Keep the argument text only until name resolution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParametricAttr<'a> {
    Unmarked,
    All(Range),
    Named(&'a str, Range),
}

impl<'a> ParametricAttr<'a> {
    pub fn recognizes(path: &str) -> bool {
        is_blaze_attr(path, "parametric") || path.trim() == "parametric"
    }

    /// Read one recognized attribute using the same ZIR argument forms as effects.
    pub fn read(&mut self, args: Args<'a>, site: Range) -> Result<(), Why> {
        if *self != Self::Unmarked {
            return Err(Why::Program("duplicate #[blaze::parametric]".into(), site));
        }
        let malformed = || Why::Program("expected #[blaze::parametric] or #[blaze::parametric(T, U)]".into(), site);
        *self = match args {
            Args::None => Self::All(site),
            Args::Other => return Err(malformed()),
            Args::Tokens(text) => {
                let list = text.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')'))
                    .ok_or_else(malformed)?.trim();
                let list = list.strip_suffix(',').unwrap_or(list);
                if list.split(',').any(|part| part.trim().is_empty()) {
                    return Err(malformed());
                }
                Self::Named(list, site)
            }
        };
        Ok(())
    }

    /// Resolve a required subset against the same names as a written parameter type.
    pub fn required(
        self, arity: usize, params: &[(Name, u32)], consts: &[(u32, PTy)],
    ) -> Result<ParametricHeadFlags, ParametricViolation> {
        let mut flags = ParametricHeadFlags::from_raw(0);
        match self {
            Self::Unmarked => {}
            Self::All(_) => {
                if arity > 64 {
                    return Err(ParametricViolation::ParamIndexOutOfRange { param_index: 64 });
                }
                flags = ParametricHeadFlags::all_for_arity(arity);
            }
            Self::Named(list, _) => {
                for part in list.split(',') {
                    let text = part.trim();
                    let name = Name::of(text.strip_prefix("r#").unwrap_or(text));
                    let index = params.iter().find(|(n, _)| *n == name)
                        .and_then(|&(_, slot)| type_index(slot, consts))
                        .ok_or(ParametricViolation::UnknownParamName { name })?;
                    if index >= arity || !flags.set_parametric(index) {
                        return Err(ParametricViolation::ParamIndexOutOfRange { param_index: index });
                    }
                }
            }
        }
        Ok(flags)
    }

    pub(super) fn file<'n>(
        self, store: &Store<'n>, names: impl NamesSource<'n>, key: ItemKey, head: FnHead<'n>,
    ) -> Result<(), Why> {
        let summary = self.lower(names, key, &head)?;
        let previous = store.fns.push_override(key, head)?;
        if let Some(summary) = summary {
            // A summary is keyed by the published row's stable address. Restore the
            // old lookup if the second table cannot accept the corresponding proof.
            let Some(filed) = store.fns.get(&key) else {
                store.fns.restore_override(key, previous);
                return Err(Why::Unsupported("missing fn head after filing parametric summary", Range::new(0, 0)));
            };
            if let Err(error) = store.parametric.insert(filed.parametric_row(), summary) {
                store.fns.restore_override(key, previous);
                return Err(error.into());
            }
        }
        Ok(())
    }

    fn lower<'n>(
        self, names: impl NamesSource<'n>, key: ItemKey, head: &FnHead<'_>,
    ) -> Result<Option<ParametricHead>, Why> {
        let consts = head.consts.as_slice();
        let arity = head.parent.checked_add(head.own)
            .and_then(|n| usize::try_from(n).ok()?.checked_sub(consts.len()))
            .ok_or(Why::Unsupported("inconsistent fn generic parameter counts", Range::new(0, 0)))?;
        if arity == 0 && self == Self::Unmarked {
            return Ok(None);
        }
        let required = self.required(arity, &head.params, consts).map_err(|error| {
            let site = match self {
                Self::Unmarked => Range::new(0, 0),
                Self::All(r) | Self::Named(_, r) => r,
            };
            Why::Program(format!("invalid #[blaze::parametric] {self:?} ({error:?})").into_boxed_str(), site)
        })?;
        if !head.has_body {
            return Ok(None);
        }
        let mut nominal = 0;
        for bound in &head.bounds {
            if names.name_of(bound.trait_) == Some("Nominal") {
                if let Some(index) = type_index(bound.param, consts) {
                    if index < 64 {
                        nominal |= 1u64 << index;
                    }
                }
            }
        }
        let decl = ParametricDecl { arity, required, nominal: NominalOptOutMask::from_raw(nominal) };
        Ok(Some(ParametricHead { key, decl, proof: Cell::new(None) }))
    }
}

/// Companion of one immutable function row. A failed recheck revokes any earlier proof.
pub struct ParametricHead {
    key: ItemKey,
    decl: ParametricDecl,
    proof: Cell<Option<ParametricProof>>,
}

impl ParametricHead {
    pub fn declaration(&self) -> ParametricDecl {
        self.decl
    }

    /// Supply the resolved uses of this exact body, including nested type arguments.
    /// An unmarked declaration has no required bits and gets the same inference pass.
    pub fn check(&self, evidence: ParametricBodyEvidence<'_>) -> Result<ParametricProof, ParametricViolation> {
        self.proof.set(None);
        let proof = check_parametric_body(self.decl, evidence)?;
        self.proof.set(Some(proof));
        Ok(proof)
    }

    pub fn parametric_flags(&self) -> ParametricHeadFlags {
        self.proof.get().map_or(ParametricHeadFlags::from_raw(0), |p| p.parametric)
    }

    /// Extend the existing head reader digest with the separate eight-byte proof column.
    /// No record is available before checking or after a failed check.
    pub fn checked_record(&self, reader_digest: ContentId) -> Option<(ContentId, [u8; 8])> {
        let bytes = self.proof.get()?.parametric.to_le_bytes();
        let mut h = Hasher::new("blaze-ladder parametric head 1");
        h.id(&reader_digest).update(&self.key.0.to_le_bytes()).update(&bytes);
        Some((h.finish(), bytes))
    }

    pub fn callee_summary(&self, name: Name) -> ParametricCalleeSummary {
        ParametricCalleeSummary {
            name,
            parametric: self.parametric_flags(),
            layout: self.proof.get().map_or(LayoutDependenceMask::from_raw(0), |p| p.layout),
        }
    }

    pub fn oracle(&self, target: TargetAbi) -> HeadParametricOracle {
        HeadParametricOracle::new(self.key, target, self.decl.arity, self.parametric_flags())
    }
}

impl FnHead<'_> {
    /// Rows never move or recycle until Store clears both columns. An override with the
    /// same ItemKey must not inherit the old proof. This address never enters a digest.
    pub(super) fn parametric_row(&self) -> usize {
        core::ptr::from_ref(self).addr()
    }

    pub fn parametric_flags(&self, store: &Store<'_>) -> ParametricHeadFlags {
        store.parametric.get(&self.parametric_row())
            .filter(|head| store.fns.get(&head.key).is_some_and(|live| core::ptr::eq(live, self)))
            .map_or(ParametricHeadFlags::from_raw(0), ParametricHead::parametric_flags)
    }
}

impl<'n> Store<'n> {
    /// Absent for synthetic or frozen rows without local declaration metadata.
    pub fn parametric_head(&self, key: ItemKey) -> Option<&ParametricHead> {
        self.parametric.get(&self.fns.get(&key)?.parametric_row()).filter(|head| head.key == key)
    }

    // These ordinary core functions wrap intrinsics. Resolve the defining module
    // and inherent receiver even when a caller imported the function under an alias.
    fn reflection_wrapper(
        &self,
        front: &super::Front2<'n, impl NamesSource<'n>>,
        item: ItemKey,
        target: &FnHead<'_>,
    ) -> Option<NominalIntrinsicKind> {
        let names = front.names;
        if names.module_path(target.module)? != "core::any" {
            return None;
        }
        if let Some(container) = target.container {
            if item != member_key_of(container, MemberKind::Fn, "of") {
                return None;
            }
            let SelfTy::Ty(receiver, None) = target.self_ else { return None };
            let PNode::Adt(adt, _) = self.tys.view().node(receiver).ok()? else { return None };
            let lib = front.keys.library_in(names, adt)?;
            if names.home_of(lib) == Some(target.module) && names.name_of(lib) == Some("TypeId") {
                return Some(NominalIntrinsicKind::TypeIdOf);
            }
        } else {
            let name = names.name_of(target.lib)?;
            if name == "type_name" {
                return Some(NominalIntrinsicKind::TypeName);
            }
            if name == "type_name_of_val" {
                return Some(NominalIntrinsicKind::TypeNameOfVal);
            }
        }
        None
    }

    /// Consume the checker's resolved substitutions. The producer supplies evidence
    /// for observations outside `Checked::callees` (including indirect dispatch and
    /// function values), or Incomplete if it cannot account for them.
    pub fn check_parametric_calls(
        &self,
        body: &blaze_typeck::BodyView<'_>,
        checked: &blaze_typeck::Checked<'_>,
        facts: &impl AnalysisFacts,
        front: &super::Front2<'n, impl NamesSource<'n>>,
        remaining: ParametricBodyEvidence<'_>,
    ) -> Result<ParametricProof, ParametricViolation> {
        let missing = ParametricViolation::IncompleteEvidence;
        let head = self.parametric_head(body.owner).ok_or(missing)?;
        head.proof.set(None);
        if !checked.diags.is_empty() || body.exprs.len() != checked.expr_ty.len() {
            return Err(missing);
        }
        let caller = self.fns.get(&body.owner).ok_or(missing)?;
        let mut proof = check_parametric_body(head.decl, remaining)?;
        let tys = checked.types.view();
        let calls = &checked.callees;
        for (row, &item) in calls.column::<1>().iter().enumerate() {
            let expr = *calls.column::<0>().get(row).ok_or(missing)?;
            let span = *body.expr_ranges.get(expr.ix()).ok_or(missing)?;
            let args = tys.list(*calls.column::<2>().get(row).ok_or(missing)?).map_err(ParametricViolation::InvalidArgument)?;
            let target = self.fns.get(&item);
            let consts = if let Some(f) = target {
                if args.len() != usize::try_from(f.parent.checked_add(f.own).ok_or(missing)?).map_err(|_| missing)? {
                    return Err(missing);
                }
                f.consts.as_slice()
            } else {
                &[]
            };
            if args.is_empty() {
                continue;
            }
            let which = facts.intrinsic_which(item);
            let intrinsic = match which {
                Some(which) => classify(which),
                None => target.and_then(|f| self.reflection_wrapper(front, item, f)).map(ParametricIntrinsic::Nominal),
            };
            let callee = if intrinsic.is_some() {
                None
            } else {
                let name = match front.keys.origin(item) {
                    Some(Origin::Member { name, .. }) => Some(Name::of(name)),
                    Some(Origin::Item(_)) | None => front.keys.library_in(front.names, item)
                        .and_then(|lib| front.names.name_of(lib)).map(Name::of),
                };
                // A default trait body says nothing about an overriding impl.
                let direct = which.is_none() && !facts.is_trait_method(item)
                    && !target.is_some_and(|f| matches!(f.self_, SelfTy::Trait(_)));
                name.map(|name| match self.parametric_head(item).filter(|_| direct) {
                    Some(other) => other.callee_summary(name),
                    None => ParametricCalleeSummary::from_head(name, ParametricHeadFlags::default()),
                })
            };
            for (slot, &arg) in args.iter().enumerate() {
                let params = argument_params(tys, arg, &caller.consts, self.work_alloc())?;
                if params.is_empty() {
                    continue;
                }
                // A type appearing inside a const argument has no erasable type slot.
                let slot = u32::try_from(slot).map_err(|_| missing)?;
                let callee_param_index = type_index(slot, consts).ok_or(missing)?;
                let usage = match intrinsic {
                    Some(intrinsic) => ParametricBodyUse::Intrinsic { intrinsic, span, params: &params },
                    None => ParametricBodyUse::Call {
                        callee: callee.ok_or(missing)?, callee_param_index, span, params: &params,
                    },
                };
                let part = check_parametric_body(head.decl, ParametricBodyEvidence::Complete(&[usage]))?;
                proof.parametric = ParametricHeadFlags::from_raw(proof.parametric.to_raw() & part.parametric.to_raw());
                proof.layout = LayoutDependenceMask::from_raw(proof.layout.to_raw() | part.layout.to_raw());
            }
        }
        head.proof.set(Some(proof));
        Ok(proof)
    }
}

/// Reuse the exhaustive canonicalization table. Other operations go through the
/// unproved-callee rule, even when a same-named regular function has a proof.
fn classify(which: Which) -> Option<ParametricIntrinsic> {
    use blaze_typeck::parametric::{LayoutIntrinsicKind as L, NominalIntrinsicKind as N};
    match IntrinsicClass::of(which) {
        IntrinsicClass::Reflection => Some(ParametricIntrinsic::Nominal(
            if which == Which::TypeId { N::TypeId }
            else if which == Which::TypeName { N::TypeName }
            else if which == Which::BlazeTypeNameOf { N::BlazeTypeNameOf }
            else { N::Reflection(Name::of(which.entry().name)) }
        )),
        IntrinsicClass::LayoutOnly => Some(ParametricIntrinsic::Layout(
            if which == Which::SizeOf { L::SizeOf }
            else if which == Which::SizeOfVal { L::SizeOfVal }
            else if which == Which::AlignOf { L::AlignOf }
            else if which == Which::AlignOfVal { L::AlignOfVal }
            else if which == Which::NeedsDrop { L::NeedsDrop }
            else { L::Memory(Name::of(which.entry().name)) }
        )),
        IntrinsicClass::NoTypeDependence | IntrinsicClass::OpaquePtr
        | IntrinsicClass::ValueOp | IntrinsicClass::UnsizedMeta => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Args, ContentId, ItemKey, Name, NamesSource, NominalIntrinsicKind, PTy, ParametricAttr,
        ParametricBodyUse, ParametricHeadFlags, ParametricIntrinsic, ParametricViolation, Range,
        Store, TargetAbi, Which, classify,
    };
    use crate::front2::heads::Want;
    use crate::front2::keys::{Keys, checker_of};
    use crate::front2::tables::head_tests::{a, world_of};
    use blaze_build::parametric_mono::{AbiClass, AbiLayoutDesc, CollapseDecision, DropGlueId, Metadata};
    use blaze_typeck::parametric::LayoutIntrinsicKind;
    use blaze_typeck::parametric::ParametricBodyEvidence::Complete;

    fn lower(app: &'static str, name: &str) -> (Store<'static>, ItemKey) {
        let (names, sized, frame) = world_of(app);
        let mut item = None;
        names.each_item(0, &mut |key, _| {
            if names.name_of(key) == Some(name) {
                item = Some(key);
            }
        });
        let lib = crate::must_some(item, name);
        let mut store = Store::new(sized, frame, a());
        crate::must_ok(store.ensure(names, &mut Keys::new_in(a()), Want::Fn(lib)), "file function head");
        (store, checker_of(lib))
    }

    #[test]
    fn resolved_intrinsics_use_the_canonical_classes() {
        assert_eq!(classify(Which::TypeId), Some(ParametricIntrinsic::Nominal(NominalIntrinsicKind::TypeId)));
        assert_eq!(classify(Which::NeedsDrop), Some(ParametricIntrinsic::Layout(LayoutIntrinsicKind::NeedsDrop)));
        assert!(matches!(classify(Which::BlazeTypeSchemaHash),
            Some(ParametricIntrinsic::Nominal(NominalIntrinsicKind::Reflection(_)))));
        assert_eq!(classify(Which::BlazeFnCodeHash),
            Some(ParametricIntrinsic::Nominal(NominalIntrinsicKind::Reflection(Name::of("blaze_fn_code_hash")))));
        assert_eq!(classify(Which::Transmute), None);
    }

    #[test]
    fn parse_active_attributes_and_reject_bad_subsets() {
        let site = Range::new(0, 1);
        assert!(ParametricAttr::recognizes("blaze :: parametric"));
        assert!(ParametricAttr::recognizes("parametric"));
        assert!(!ParametricAttr::recognizes("other::parametric"));
        let mut attr = ParametricAttr::Unmarked;
        crate::must_ok(attr.read(Args::Tokens("(T, U,)"), site), "parse parametric attribute");
        let params = [(Name::of("T"), 0), (Name::of("N"), 1), (Name::of("U"), 2)];
        let consts = [(1, PTy(0))];
        assert_eq!(crate::must_ok(attr.required(2, &params, &consts), "resolve type parameters").to_raw(), 3);
        assert!(attr.read(Args::None, site).is_err());
        for args in [Args::Tokens("()"), Args::Tokens("(T,,U)"), Args::Other] {
            let mut bad = ParametricAttr::Unmarked;
            assert!(bad.read(args, site).is_err());
        }
        for part in ["N", "Missing"] {
            assert_eq!(ParametricAttr::Named(part, site).required(2, &params, &consts),
                Err(ParametricViolation::UnknownParamName { name: Name::of(part) }));
        }
        assert_eq!(ParametricAttr::All(site).required(65, &[], &[]),
            Err(ParametricViolation::ParamIndexOutOfRange { param_index: 64 }));
    }

    #[test]
    fn swap_slice_requires_evidence_before_sharing() {
        use crate::front2::{Front2, body::lower_fn, poly_canon::NoFacts, spell::Spelling};
        use crate::front2::check::{BuildOrder, Records, check_body};
        let (names, sized, frame) = world_of("#![no_std]
            pub fn flip<U>(a: U, b: U) -> (U, U) { (b, a) }
            #[blaze::parametric]
            pub fn swap_slice<'a, T>(a: &'a mut [T], b: &'a mut [T]) -> (&'a mut [T], &'a mut [T]) {
                flip(a, b)
            }");
        let mut front = crate::must_ok(Front2::from_records(names, frame, &[1], a()), "construct front end");
        let mut store = Store::new(sized, frame, a());
        let prepared = blaze_scope::body_macros::Prepares::new_in(blaze_own::testing::bump());
        let mut checked_fn = |name: &str| {
            let mut lib = None;
            names.each_item(0, &mut |key, _| {
                if names.name_of(key) == Some(name) {
                    lib = Some(key);
                }
            });
            let lib = crate::must_some(lib, name);
            let body = crate::must_ok(lower_fn(names, prepared, &mut front.keys, &mut store, lib), "lower fixture function");
            let checked = {
                let spell = crate::must_ok(Spelling::of_in(&body.lowered.view(), a()), "read body spelling");
                let mut buckets = None;
                let mut records = Records {
                    names, keys: &mut front.keys, index: &front.index, store: &mut store,
                    buckets: &mut buckets, order: BuildOrder::AsAsked, consts: None,
                };
                crate::must_ok(check_body(&mut records, &body, &body.scope(&spell)), "check fixture body")
            };
            (body, checked)
        };
        let (flip, flip_checked) = checked_fn("flip");
        let (swap, swap_checked) = checked_fn("swap_slice");
        let key = swap.owner;
        let swap_view = swap.typeck.view(crate::must_ok(swap.tys.view(&store.tys), "swap types"));
        let head = crate::must_some(store.parametric_head(key), "swap head");
        assert_eq!(head.declaration().required.to_raw(), 1);
        let digest = ContentId::default();
        assert_eq!(head.checked_record(digest), None);
        assert_eq!(crate::must_some(store.fns.get(&key), "filed swap head").parametric_flags(&store).to_raw(), 0);
        // U is a compound type containing T. A missing proof must block sharing.
        let check_swap = || store.check_parametric_calls(&swap_view, &swap_checked, &NoFacts, &front, Complete(&[]));
        assert!(matches!(check_swap(), Err(ParametricViolation::NonParametricCallee {
            param_index: 0, callee_param_index: 0, ..
        })));
        let flip_view = flip.typeck.view(crate::must_ok(flip.tys.view(&store.tys), "flip types"));
        let flip_proof = crate::must_ok(store.check_parametric_calls(&flip_view, &flip_checked, &NoFacts, &front, Complete(&[])), "check flip calls");
        assert_eq!(flip_proof.parametric.to_raw(), 1);
        let proof = crate::must_ok(check_swap(), "prove swap after flip");
        assert_eq!(crate::must_some(store.fns.get(&key), "filed swap head").parametric_flags(&store), proof.parametric);
        let (checked, bytes) = crate::must_some(head.checked_record(digest), "checked swap record");
        assert_ne!(checked, digest);
        assert_eq!(ParametricHeadFlags::from_le_bytes(bytes), proof.parametric);
        let oracle = head.oracle(TargetAbi::AppleArm64);
        let ptr = |nominal_type_hash| AbiLayoutDesc {
            size: 8, align: 8, abi_class: AbiClass::Pointer { nonnull: false, metadata: Metadata::Thin },
            drop_glue_id: DropGlueId::None, nominal_type_hash,
        };
        assert!(matches!(oracle.can_collapse_from_heads(&[ptr(1)], oracle, &[ptr(2)]),
            CollapseDecision::Collapsed(_)));
        let nominal = ParametricBodyUse::Intrinsic {
            intrinsic: ParametricIntrinsic::Nominal(NominalIntrinsicKind::TypeIdOf),
            params: &[0], span: blaze_typeck::Range::default(),
        };
        assert!(matches!(head.check(Complete(&[nominal])), Err(ParametricViolation::NominalIntrinsic { .. })));
        assert_eq!(head.parametric_flags().to_raw(), 0);
        assert_eq!(head.checked_record(digest), None);
    }

    #[test]
    fn resolved_nominal_bounds_and_unmarked_inference() {
        for app in [
            "pub trait Nominal {} #[blaze::parametric(V)] pub fn map<K: Nominal, V>() {}",
            "pub trait Nominal {} #[blaze::parametric(V)] pub fn map<K, V>() where K: Nominal {}",
        ] {
            let (store, key) = lower(app, "map");
            let head = crate::must_some(store.parametric_head(key), "map head");
            assert_eq!(head.declaration().required.to_raw(), 2);
            assert_eq!(head.declaration().nominal.to_raw(), 1);
            assert_eq!(crate::must_ok(head.check(Complete(&[])), "check map").parametric.to_raw(), 2);
        }
        let (store, key) = lower("pub fn id<T>(x: T) -> T { x }", "id");
        let head = crate::must_some(store.parametric_head(key), "id head");
        assert_eq!(head.declaration().required.to_raw(), 0);
        assert_eq!(crate::must_ok(head.check(Complete(&[])), "check id").parametric.to_raw(), 1);
    }
}
