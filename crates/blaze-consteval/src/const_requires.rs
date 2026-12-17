//! Evaluate a resolved precondition with the concrete bindings collected by typeck.
//! Unknown arguments never reach the evaluator. Unknown predicates keep their checks.

use blaze_air::const_eval_seam::{
    RequiresArgBinding, RequiresConstEvaluator, RequiresEvalOutcome, RequiresFailureWitness,
    compute_requires_proof_digest,
};
pub use blaze_typeck::const_requires::BuiltinRequiresOp as BuiltinPredicate;
use blaze_typeck::const_requires::{BuiltinRequiresEvaluator, BuiltinRequiresRegistry, MAX_CONTRACT_VARS};
use blaze_typeck::{ExprId, ItemKey};

use crate::{ConstWorld, PtrBytes, TargetLayout};

/// A resolved function with one parameter per binding, in binding order.
/// The caller provides scratch storage and the target for this evaluation.
pub struct RequiresPredicate<'a> {
    pub item: ItemKey,
    pub alloc: blaze_own::Alloc<'a>,
    pub ptr_bytes: u8,
    pub arch: blaze_build::layout::LayoutArch,
}

impl RequiresPredicate<'_> {
    /// Unsupported predicate widths have no target layout.
    pub fn target_layout(&self) -> Option<TargetLayout> {
        PtrBytes::from_bytes(self.ptr_bytes).map(TargetLayout::new)
    }

    /// Select a pointer width without changing the target architecture.
    pub fn with_target_layout(mut self, layout: TargetLayout) -> Self {
        self.ptr_bytes = match layout.ptr_bytes {
            PtrBytes::B4 => 4,
            PtrBytes::B8 => 8,
        };
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegistrationError {
    Conflict,
    Full,
}

pub struct ConstevalRequiresEvaluator<'w, W: ConstWorld> {
    world: &'w W,
    builtins: [Option<(ItemKey, ExprId, BuiltinPredicate)>; MAX_CONTRACT_VARS],
}

impl<'w, W: ConstWorld> ConstevalRequiresEvaluator<'w, W> {
    pub fn new(world: &'w W) -> Self {
        Self { world, builtins: [None; MAX_CONTRACT_VARS] }
    }

    /// Register only after resolving the operation and its operand order.
    pub fn register_builtin(
        &mut self,
        callee_key: u128,
        pred_expr: u32,
        op: BuiltinPredicate,
    ) -> Result<(), RegistrationError> {
        let id = (ItemKey(callee_key), ExprId(pred_expr));
        for slot in &mut self.builtins {
            let Some((key, expr, old)) = slot else {
                *slot = Some((id.0, id.1, op));
                return Ok(());
            };
            if (*key, *expr) == id {
                return if *old == op { Ok(()) } else { Err(RegistrationError::Conflict) };
            }
        }
        Err(RegistrationError::Full)
    }
}

impl<W: ConstWorld> RequiresConstEvaluator for ConstevalRequiresEvaluator<'_, W> {
    fn eval_requires_predicate(
        &mut self,
        callee_key: u128,
        pred_expr: u32,
        pred_name: &str,
        call_expr: u32,
        args: &[RequiresArgBinding<'_>],
    ) -> RequiresEvalOutcome {
        use RequiresEvalOutcome::{DischargedTrue, FailedFalse, RuntimeFallback};

        let callee = ItemKey(callee_key);
        if let Some(rule) = self.world.requires_predicate(callee, ExprId(pred_expr)) {
            if !crate::comptime_types::is_comptime_evaluator(self.world, callee, rule.item) {
                return RuntimeFallback;
            }
            return match crate::machine::eval_predicate(self.world, rule, args) {
                Some(true) => DischargedTrue {
                    proof_digest: compute_requires_proof_digest(callee_key, pred_expr, args),
                },
                Some(false) => FailedFalse(RequiresFailureWitness::from_parts(call_expr, pred_expr, pred_name, args)),
                None => RuntimeFallback,
            };
        }

        let Some(entry) = self.builtins.iter().flatten()
            .find(|&&(key, expr, _)| (key, expr) == (callee, ExprId(pred_expr)))
        else { return RuntimeFallback };
        let registry = BuiltinRequiresRegistry::new(core::slice::from_ref(entry));
        BuiltinRequiresEvaluator::new(registry).eval_requires_predicate(
            callee_key, pred_expr, pred_name, call_expr, args,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::{BuiltinPredicate, ConstevalRequiresEvaluator, MAX_CONTRACT_VARS, RegistrationError};
    use crate::FnKind;
    use crate::fixture::World;
    use blaze_air::const_eval_seam::{
        RequiresArgBinding, RequiresConstEvaluator, RequiresConstVal, RequiresEvalOutcome,
        RequiresFailureWitness, compute_requires_proof_digest,
    };
    use blaze_typeck::{ExprId, ItemKey};

    #[test]
    fn builtin_registration_is_bounded_and_cannot_change_identity() {
        let world = World::new();
        let mut evaluator = ConstevalRequiresEvaluator::new(&world);
        for key in (0..u128::MAX).take(MAX_CONTRACT_VARS) {
            assert_eq!(evaluator.register_builtin(key, 0, BuiltinPredicate::Lt), Ok(()));
        }
        assert_eq!(evaluator.register_builtin(0, 0, BuiltinPredicate::Lt), Ok(()));
        assert_eq!(evaluator.register_builtin(0, 0, BuiltinPredicate::Gt), Err(RegistrationError::Conflict));
        assert_eq!(evaluator.register_builtin(0, 1, BuiltinPredicate::Lt), Err(RegistrationError::Full));
    }

    #[test]
    fn builtin_comparison_preserves_integer_width_and_signedness() {
        let world = World::new();
        let mut evaluator = ConstevalRequiresEvaluator::new(&world);
        assert_eq!(evaluator.register_builtin(4, 2, BuiltinPredicate::Lt), Ok(()));
        let mut args = [
            RequiresArgBinding { param_name: "low", value: RequiresConstVal::Uint(0) },
            RequiresArgBinding { param_name: "high", value: RequiresConstVal::Uint(u128::MAX) },
        ];
        assert_eq!(
            evaluator.eval_requires_predicate(4, 2, "<", 9, &args),
            RequiresEvalOutcome::DischargedTrue { proof_digest: compute_requires_proof_digest(4, 2, &args) },
        );
        let [low, _] = &mut args;
        low.value = RequiresConstVal::Int(-1);
        assert_eq!(
            evaluator.eval_requires_predicate(4, 2, "<", 9, &args),
            RequiresEvalOutcome::RuntimeFallback,
        );
    }

    #[test]
    fn registered_predicate_requires_an_eligible_call_and_concrete_inputs() {
        use RequiresEvalOutcome::{DischargedTrue, FailedFalse, RuntimeFallback};

        let mut world = World::new();
        let item = world.const_fn("positive", &[("x", "i128")], "bool", "{ x > 0 }");
        let callee = ItemKey(93);
        world.requires = Some((callee, ExprId(7), item));
        world.assert_build();
        let check = |w: &World, args: &[RequiresArgBinding<'_>]| {
            ConstevalRequiresEvaluator::new(w).eval_requires_predicate(callee.0, 7, "positive", 8, args)
        };
        let good = [RequiresArgBinding { param_name: "x", value: RequiresConstVal::Int(1) }];
        let bad = [RequiresArgBinding { param_name: "x", value: RequiresConstVal::Int(-1) }];
        assert_eq!(check(&world, &good), DischargedTrue {
            proof_digest: compute_requires_proof_digest(callee.0, 7, &good),
        });
        assert_eq!(check(&world, &bad), FailedFalse(RequiresFailureWitness::from_parts(8, 7, "positive", &bad)));
        assert_eq!(check(&world, &[]), RuntimeFallback);
        world.set_kind("positive", FnKind::NotConst);
        assert_eq!(check(&world, &good), RuntimeFallback);
        world.set_kind("positive", FnKind::Const);
        world.set_const_unstable(item, "positive_feature", None);
        assert_eq!(check(&world, &good), RuntimeFallback);
    }
}
