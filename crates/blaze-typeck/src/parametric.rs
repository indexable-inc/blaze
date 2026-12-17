//! Representational parametricity of one checked body. Only resolved operations
//! and previously proved callee facts are evidence. An annotation is an obligation.
//! Slot numbers follow the head's type substitutions, excluding const positions.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_hash::HashSet;
use blaze_own::{Alloc, Vec};

use crate::{CheckError, Name, PNode, PTy, PTys, Range};

const fn bit(index: usize) -> u64 {
    if index < 64 { 1u64 << index } else { 0 }
}

/// One bit per proved type parameter. Unrepresented slots are nominal.
#[must_use]
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ParametricBitMask(u64);

impl ParametricBitMask {
    pub const fn from_raw(bits: u64) -> Self { Self(bits) }
    pub const fn to_raw(self) -> u64 { self.0 }
    pub const fn contains(self, index: usize) -> bool { self.0 & bit(index) != 0 }
}

/// Parameters whose ABI layout can affect the result, including via calls.
#[must_use]
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct LayoutDependenceMask(u64);

impl LayoutDependenceMask {
    pub const fn from_raw(bits: u64) -> Self { Self(bits) }
    pub const fn to_raw(self) -> u64 { self.0 }
    pub const fn contains(self, index: usize) -> bool { self.0 & bit(index) != 0 }
}

/// Parameters explicitly bounded by Nominal. These always retain identity.
#[must_use]
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct NominalOptOutMask(u64);

impl NominalOptOutMask {
    pub const fn from_raw(bits: u64) -> Self { Self(bits) }
    pub const fn to_raw(self) -> u64 { self.0 }
    pub const fn contains(self, index: usize) -> bool { self.0 & bit(index) != 0 }
}

impl ParametricBitMask {
    /// Wire representation of the checked head column, in declaration order.
    pub const fn to_le_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    /// Read only from a verified record for the same function and compilation world.
    pub const fn from_le_bytes(bytes: [u8; 8]) -> Self {
        Self(u64::from_le_bytes(bytes))
    }

    /// The representable prefix. Resolve explicit requirements beyond it before packing.
    pub const fn all_for_arity(arity: usize) -> Self {
        Self(if arity >= 64 { u64::MAX } else { (1u64 << arity) - 1 })
    }

    pub const fn is_parametric(self, index: usize) -> bool {
        self.contains(index)
    }

    /// Returns false for an unrepresentable slot, leaving all bits unchanged.
    pub fn set_parametric(&mut self, index: usize) -> bool {
        self.0 |= bit(index);
        index < 64
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NominalIntrinsicKind {
    TypeIdOf,
    TypeId,
    TypeName,
    TypeNameOfVal,
    BlazeTypeNameOf,
    /// Any other compiler reflection operation, identified by its intrinsic name.
    Reflection(Name),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutIntrinsicKind {
    SizeOf,
    AlignOf,
    NeedsDrop,
    SizeOfVal,
    AlignOfVal,
    MinAlignOf,
    /// A layout-only memory operation classified by the target's intrinsic table.
    Memory(Name),
}

/// Classify by resolved intrinsic identity. Other operations require a callee proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParametricIntrinsic {
    Nominal(NominalIntrinsicKind),
    Layout(LayoutIntrinsicKind),
}

#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParametricCalleeSummary {
    pub name: Name,
    pub parametric: ParametricBitMask,
    pub layout: LayoutDependenceMask,
}

impl ParametricCalleeSummary {
    /// An eight-byte head omits exact layout dependencies. Assume every
    /// proved position may observe layout when importing that head.
    pub const fn from_head(name: Name, parametric: ParametricBitMask) -> Self {
        Self { name, parametric, layout: LayoutDependenceMask(parametric.0) }
    }
}

/// One substituted argument per row. `params` lists *all* caller parameters
/// within that argument, e.g. both K and V for a single `&(K, Vec<V>)` slot.
/// For unresolved dispatch use an empty callee mask.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParametricBodyUse<'a> {
    Intrinsic {
        intrinsic: ParametricIntrinsic,
        params: &'a [usize],
        span: Range,
    },
    Call {
        callee: ParametricCalleeSummary,
        callee_param_index: usize,
        params: &'a [usize],
        span: Range,
    },
}

/// Complete requires every operation that can observe a substitution, including
/// implicit calls. An unavailable body is different from a body with no uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParametricBodyEvidence<'a> {
    Complete(&'a [ParametricBodyUse<'a>]),
    Incomplete,
}

/// Required is the resolved annotation (empty for inference).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParametricDecl {
    pub arity: usize,
    pub required: ParametricBitMask,
    pub nominal: NominalOptOutMask,
}

#[must_use]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ParametricProof {
    pub parametric: ParametricBitMask,
    pub layout: LayoutDependenceMask,
}

#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParametricVerdict {
    Nominal,
    LayoutDependent,
    Parametric,
}

impl ParametricProof {
    pub const fn verdict(self, index: usize) -> ParametricVerdict {
        if !self.parametric.contains(index) {
            ParametricVerdict::Nominal
        } else if self.layout.contains(index) {
            ParametricVerdict::LayoutDependent
        } else {
            ParametricVerdict::Parametric
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParametricViolation {
    NominalIntrinsic { param_index: usize, intrinsic: NominalIntrinsicKind, span: Range },
    NonParametricCallee { param_index: usize, callee_param_index: usize, callee_name: Name, span: Range },
    ParamIndexOutOfRange { param_index: usize },
    UnknownParamName { name: Name },
    IncompleteEvidence,
    InvalidArgument(CheckError),
    UnresolvedArgument { ty: PTy },
}

/// Translate a portable slot into the type-only numbering used by proofs and
/// ABI rows. The head's const parameters are sorted by substitution slot.
pub fn type_index(slot: u32, consts: &[(u32, PTy)]) -> Option<usize> {
    let before = consts.partition_point(|&(index, _)| index < slot);
    if consts.get(before).is_some_and(|&(index, _)| index == slot) {
        return None;
    }
    blaze_own::blaze_int::idx(slot).checked_sub(before)
}

/// Collect caller slots from a checked substitution, visiting shared subtrees
/// once. Uses the portable table's exhaustive child traversal. The returned
/// slice can back either kind of body row.
pub fn argument_params<'a>(
    tys: PTys<'_>,
    root: PTy,
    consts: &[(u32, PTy)],
    alloc: Alloc<'a>,
) -> Result<Vec<usize, Alloc<'a>>, ParametricViolation> {
    let mut params = Vec::new_in(alloc);
    let mut stack = crate::selected::TypeStack::new(&[root], alloc).map_err(ParametricViolation::InvalidArgument)?;
    let mut seen = HashSet::new_in(alloc);
    while let Some(ty) = stack.pop() {
        if !seen.insert(ty) {
            continue;
        }
        let node = tys.node(ty).map_err(ParametricViolation::InvalidArgument)?;
        if matches!(node, PNode::Infer | PNode::Error) {
            return Err(ParametricViolation::UnresolvedArgument { ty });
        }
        if let PNode::Param(index) = node {
            let param = type_index(index, consts).ok_or(ParametricViolation::UnresolvedArgument { ty })?;
            params.try_push(param).map_err(|r| ParametricViolation::InvalidArgument(crate::error::table_alloc(r.why)))?;
        }
        stack.children(tys, ty, node).map_err(ParametricViolation::InvalidArgument)?;
    }
    Ok(params)
}

/// Infer every eligible slot while diagnosing the first broken requirement
/// in evidence order. A nominal exemption removes both the obligation and the proof.
pub fn check_parametric_body(
    decl: ParametricDecl,
    evidence: ParametricBodyEvidence<'_>,
) -> Result<ParametricProof, ParametricViolation> {
    let valid = ParametricBitMask::all_for_arity(decl.arity).0;
    let invalid = (decl.required.0 | decl.nominal.0) & !valid;
    if invalid != 0 {
        return Err(ParametricViolation::ParamIndexOutOfRange {
            param_index: blaze_own::blaze_int::idx(invalid.trailing_zeros()),
        });
    }
    let ParametricBodyEvidence::Complete(uses) = evidence else {
        return Err(ParametricViolation::IncompleteEvidence);
    };
    let mut proof = ParametricProof {
        parametric: ParametricBitMask(valid & !decl.nominal.0),
        layout: LayoutDependenceMask(0),
    };
    for &usage in uses {
        let params = match usage {
            ParametricBodyUse::Intrinsic { params, .. } | ParametricBodyUse::Call { params, .. } => params,
        };
        for &param_index in params {
            if param_index >= decl.arity {
                return Err(ParametricViolation::ParamIndexOutOfRange { param_index });
            }
            let violation = match usage {
                ParametricBodyUse::Intrinsic { intrinsic: ParametricIntrinsic::Layout(_), .. } => {
                    proof.layout.0 |= bit(param_index);
                    continue;
                }
                ParametricBodyUse::Intrinsic { intrinsic: ParametricIntrinsic::Nominal(intrinsic), span, .. } => {
                    ParametricViolation::NominalIntrinsic { param_index, intrinsic, span }
                }
                ParametricBodyUse::Call { callee, callee_param_index, span, .. } => {
                    if callee.layout.contains(callee_param_index) {
                        proof.layout.0 |= bit(param_index);
                    }
                    if callee.parametric.contains(callee_param_index) {
                        continue;
                    }
                    ParametricViolation::NonParametricCallee {
                        param_index, callee_param_index, callee_name: callee.name, span,
                    }
                }
            };
            if decl.required.contains(param_index) && !decl.nominal.contains(param_index) {
                return Err(violation);
            }
            proof.parametric.0 &= !bit(param_index);
        }
    }
    Ok(proof)
}

/// Missing or malformed evidence proves nothing. Use the checked entry point
/// when the reason must be diagnosed.
pub fn infer_parametric_summary(
    arity: usize,
    nominal: NominalOptOutMask,
    evidence: ParametricBodyEvidence<'_>,
) -> ParametricProof {
    let decl = ParametricDecl { arity, nominal, required: ParametricBitMask(0) };
    match check_parametric_body(decl, evidence) {
        Ok(proof) => proof,
        Err(_) => ParametricProof::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        LayoutIntrinsicKind, NominalIntrinsicKind, NominalOptOutMask, ParametricBitMask,
        ParametricBodyEvidence::{Complete, Incomplete}, ParametricBodyUse::{Call, Intrinsic},
        ParametricCalleeSummary, ParametricDecl, ParametricIntrinsic::{Layout, Nominal},
        ParametricProof, ParametricVerdict, ParametricViolation, argument_params,
        check_parametric_body, infer_parametric_summary, type_index,
    };
    use crate::tests::success;
    use crate::{Name, PNode, Range};

    const SPAN: Range = Range { start: 15, end: 32 };
    const ALL: ParametricDecl = ParametricDecl {
        arity: 2,
        required: ParametricBitMask::all_for_arity(2),
        nominal: NominalOptOutMask(0),
    };

    #[test]
    fn bad_type_id_and_all_nominal_intrinsics_report_the_original_site() {
        use NominalIntrinsicKind::{BlazeTypeNameOf, TypeId, TypeIdOf, TypeName, TypeNameOfVal};
        for intrinsic in [TypeIdOf, TypeId, TypeName, TypeNameOfVal, BlazeTypeNameOf] {
            let uses = [Intrinsic { intrinsic: Nominal(intrinsic), params: &[0], span: SPAN }];
            assert_eq!(
                check_parametric_body(ALL, Complete(&uses)),
                Err(ParametricViolation::NominalIntrinsic { param_index: 0, intrinsic, span: SPAN }),
            );
            let inferred = infer_parametric_summary(2, ALL.nominal, Complete(&uses));
            assert_eq!(inferred.parametric.to_raw(), 2);
            assert_eq!(inferred.verdict(0), ParametricVerdict::Nominal);
            assert_eq!(inferred.verdict(1), ParametricVerdict::Parametric);
        }
    }

    #[test]
    fn layout_alone_is_parametric() {
        use LayoutIntrinsicKind::{AlignOf, AlignOfVal, MinAlignOf, NeedsDrop, SizeOf, SizeOfVal};
        for kind in [SizeOf, AlignOf, NeedsDrop, SizeOfVal, AlignOfVal, MinAlignOf] {
            let uses = [Intrinsic { intrinsic: Layout(kind), params: &[1], span: SPAN }];
            let proof = success(check_parametric_body(ALL, Complete(&uses)));
            assert_eq!(proof.layout.to_raw(), 2);
            assert_eq!(proof.parametric.to_raw(), 3);
            assert_eq!(proof.verdict(1), ParametricVerdict::LayoutDependent);
        }
    }

    #[test]
    fn subset_and_nominal_opt_out_do_not_prove_an_observed_key() {
        let uses = [Intrinsic {
            intrinsic: Nominal(NominalIntrinsicKind::TypeName),
            params: &[0],
            span: SPAN,
        }];
        let subset = ParametricDecl { required: ParametricBitMask(2), ..ALL };
        let map = ParametricDecl { nominal: NominalOptOutMask(1), ..ALL };
        for decl in [subset, map] {
            let proof = success(check_parametric_body(decl, Complete(&uses)));
            assert_eq!(proof.parametric.to_raw(), 2);
        }
        assert_eq!(success(check_parametric_body(map, Complete(&[]))).parametric.to_raw(), 2);
        assert_eq!(success(check_parametric_body(subset, Complete(&[]))).parametric.to_raw(), 3);
    }

    #[test]
    fn direct_call_requires_a_proof_for_the_actual_callee_slot() {
        let name = Name::of("observe");
        let uses = [Call {
            callee: ParametricCalleeSummary::from_head(name, ParametricBitMask(1)),
            callee_param_index: 1,
            params: &[0],
            span: SPAN,
        }];
        assert_eq!(check_parametric_body(ALL, Complete(&uses)), Err(ParametricViolation::NonParametricCallee {
            param_index: 0, callee_param_index: 1, callee_name: name, span: SPAN,
        }));
        assert_eq!(infer_parametric_summary(2, ALL.nominal, Complete(&uses)).parametric.to_raw(), 2);
    }

    #[test]
    fn nested_argument_checks_the_callee_slot_and_propagates_layout() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = crate::PortableTys::new_in(alloc);
        let k = success(tys.intern(PNode::Param(0)));
        let v = success(tys.intern(PNode::Param(2)));
        let slice = success(tys.intern(PNode::Slice(v)));
        let fields = success(tys.intern_list(&[k, slice, slice]));
        let arg = success(tys.intern(PNode::Tuple(fields)));
        let consts = [(1, k)];
        assert_eq!(type_index(1, &consts), None);
        assert_eq!(type_index(2, &consts), Some(1));
        let params = success(argument_params(tys.view(), arg, &consts, alloc));
        assert_eq!(params.len(), 2);
        let name = Name::of("observe");
        let callee = ParametricCalleeSummary::from_head(name, ParametricBitMask(4));
        let call = |callee_param_index| Call { callee, callee_param_index, params: &params, span: SPAN };
        let proof = success(check_parametric_body(ALL, Complete(&[call(2)])));
        assert_eq!(proof.layout.to_raw(), 3);
        assert_eq!(proof.parametric.to_raw(), 3);
        let subset = ParametricDecl { required: ParametricBitMask(1), ..ALL };
        for index in [0, 1, 64, usize::MAX] {
            let uses = [call(index)];
            assert_eq!(
                check_parametric_body(subset, Complete(&uses)),
                Err(ParametricViolation::NonParametricCallee {
                    param_index: 0, callee_param_index: index, callee_name: name, span: SPAN,
                }),
            );
            assert_eq!(infer_parametric_summary(2, ALL.nominal, Complete(&uses)).parametric.to_raw(), 0);
        }
    }

    #[test]
    fn only_complete_well_formed_evidence_can_prove_a_slot() {
        assert_eq!(check_parametric_body(ALL, Incomplete), Err(ParametricViolation::IncompleteEvidence));
        assert_eq!(infer_parametric_summary(2, ALL.nominal, Incomplete), ParametricProof::default());
        let uses = [Intrinsic { intrinsic: Layout(LayoutIntrinsicKind::SizeOf), params: &[2], span: SPAN }];
        let invalid = ParametricDecl { required: ParametricBitMask(4), ..ALL };
        let error = Err(ParametricViolation::ParamIndexOutOfRange { param_index: 2 });
        assert_eq!(check_parametric_body(invalid, Complete(&[])), error);
        assert_eq!(check_parametric_body(ALL, Complete(&uses)), error);
        assert_eq!(infer_parametric_summary(2, ALL.nominal, Complete(&uses)), ParametricProof::default());
    }

    #[test]
    fn overflow_never_wraps_to_a_proved_position() {
        assert_eq!(core::mem::size_of::<ParametricBitMask>(), 8);
        assert_eq!(ParametricBitMask::all_for_arity(0).to_raw(), 0);
        assert_eq!(ParametricBitMask::all_for_arity(64).to_raw(), u64::MAX);
        let mut flags = ParametricBitMask::default();
        assert!(flags.set_parametric(63));
        assert!(!flags.set_parametric(64));
        assert!(!flags.set_parametric(usize::MAX));
        assert_eq!(flags.to_raw(), 1 << 63);
        let uses = [Intrinsic {
            intrinsic: Nominal(NominalIntrinsicKind::TypeIdOf),
            params: &[64],
            span: SPAN,
        }];
        let proof = infer_parametric_summary(65, ALL.nominal, Complete(&uses));
        assert!(proof.parametric.is_parametric(0));
        assert!(proof.parametric.is_parametric(63));
        assert!(!proof.parametric.is_parametric(64));
    }
}
