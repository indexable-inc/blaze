//! Evaluate one callee precondition against the arguments it actually reads.
//! The caller keeps its original obligation until an evaluator supplies a proof.

use blaze_air::const_eval_seam::{
    RequiresArgBinding, RequiresConstEvaluator, RequiresConstVal, RequiresEvalOutcome,
    RequiresFailureWitness, compute_requires_proof_digest,
};

use crate::body::{BodyView, Expr, IntSuffix, Lit, UnOp};
use crate::ids::{ExprId, ItemKey};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstRequiresProof {
    pub callee: ItemKey,
    pub call_expr: ExprId,
    pub pred_expr: ExprId,
    pub proof_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum ConstRequiresCheckOutcome {
    Discharged(ConstRequiresProof),
    Violated(RequiresFailureWitness),
    RuntimeFallback,
}

/// `BodyView` retains only the kind of character and string literals. Their decoded
/// contents come from the same lookup as named constants and inline const blocks.
/// The lookup uses this view's expression ids, like `BodyView::call_arg_ints`.
pub fn extract_const_arg_value<'b>(
    body: &'b BodyView<'b>,
    mut expr: ExprId,
    const_lookup: &impl Fn(ExprId) -> Option<RequiresConstVal<'b>>,
) -> Option<RequiresConstVal<'b>> {
    use RequiresConstVal as Value;

    // A valid chain visits each expression at most once, even with nested parentheses.
    let mut negative = false;
    for _ in 0..body.exprs.len() {
        let Ok(node) = body.expr(expr) else { return None };
        match node {
            Expr::Paren(inner) => expr = inner,
            Expr::Unary { op: UnOp::Neg, operand } => {
                // Folding two negations could hide overflow of the inner expression.
                if negative {
                    return None;
                }
                negative = true;
                expr = operand;
            }
            Expr::Lit(Lit::Int(suffix)) => {
                let Some(n) = body.call_arg_int(expr) else {
                    let value = const_lookup(expr)?;
                    if matches!(suffix, Some(IntSuffix::Uint(_))) {
                        return (!negative && matches!(value, Value::Uint(_))).then_some(value);
                    }
                    if let Value::Int(i) = value {
                        return Some(Value::Int(if negative { i.checked_neg()? } else { i }));
                    }
                    return (suffix.is_none() && !negative && matches!(value, Value::Uint(_))).then_some(value);
                };
                if matches!(suffix, Some(IntSuffix::Uint(_))) {
                    return (!negative).then_some(Value::Uint(n));
                }
                if negative && n == i128::MIN.unsigned_abs() {
                    return Some(Value::Int(i128::MIN));
                }
                let Ok(i) = i128::try_from(n) else { return None };
                return Some(Value::Int(if negative { i.checked_neg()? } else { i }));
            }
            Expr::Lit(Lit::Bool(b)) => return (!negative).then_some(Value::Bool(b)),
            Expr::Lit(lit @ (Lit::Char | Lit::Str | Lit::ByteStr(_))) => {
                let value = const_lookup(expr)?;
                let valid = matches!((lit, value), (Lit::Char, Value::Char(_)) | (Lit::Str, Value::Str(_)))
                    || matches!((lit, value), (Lit::ByteStr(n), Value::Bytes(b)) if u64::try_from(b.len()) == Ok(n));
                return (!negative && valid).then_some(value);
            }
            Expr::Tuple { elems } => {
                return (!negative && body.expr_list(elems).is_ok_and(<[ExprId]>::is_empty))
                    .then_some(Value::Unit);
            }
            Expr::Path(_) | Expr::ConstBlock { .. } => {
                if negative { return None }
                return const_lookup(expr);
            }
            Expr::Missing | Expr::Lit(Lit::CStr | Lit::Float(_)) | Expr::Local(_)
            | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
            | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
            | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. }
            | Expr::TupleField { .. } | Expr::Unary { op: UnOp::Not | UnOp::Deref, .. }
            | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
            | Expr::Cast { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. }
            | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
            | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::AsyncBlock { .. } | Expr::Underscore
            | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::Asm { .. } => return None,
        }
    }
    None
}

/// The same bounded parameter domain as the optional contract checker.
pub const MAX_CONTRACT_VARS: usize = 64;

/// Bind operands in predicate order. Duplicate or invalid references leave the
/// obligation with the caller instead of changing the predicate's arity.
pub fn check_call_requires_const<'b>(
    body: &'b BodyView<'b>,
    callee: ItemKey,
    call_expr: ExprId,
    pred_expr: ExprId,
    pred_name: &str,
    referenced_param_indices: &[usize],
    param_names: &[&str],
    args: &[ExprId],
    const_lookup: &impl Fn(ExprId) -> Option<RequiresConstVal<'b>>,
    evaluator: &mut impl RequiresConstEvaluator,
) -> ConstRequiresCheckOutcome {
    use ConstRequiresCheckOutcome::{Discharged, RuntimeFallback, Violated};

    let mut scratch = [RequiresArgBinding { param_name: "", value: RequiresConstVal::Unit }; MAX_CONTRACT_VARS];
    let Some(bindings) = scratch.get_mut(..referenced_param_indices.len()) else { return RuntimeFallback };
    for (position, (&i, binding)) in referenced_param_indices.iter().zip(bindings.iter_mut()).enumerate() {
        if referenced_param_indices.get(..position).is_none_or(|prior| prior.contains(&i)) {
            return RuntimeFallback;
        }
        let (Some(&param_name), Some(&arg)) = (param_names.get(i), args.get(i)) else { return RuntimeFallback };
        let Some(value) = extract_const_arg_value(body, arg, const_lookup) else { return RuntimeFallback };
        *binding = RequiresArgBinding { param_name, value };
    }
    match evaluator.eval_requires_predicate(callee.0, pred_expr.0, pred_name, call_expr.0, bindings) {
        RequiresEvalOutcome::DischargedTrue { proof_digest } => {
            Discharged(ConstRequiresProof { callee, call_expr, pred_expr, proof_digest })
        }
        RequiresEvalOutcome::FailedFalse(witness) => Violated(witness),
        RequiresEvalOutcome::RuntimeFallback => RuntimeFallback,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinRequiresOp {
    RelPathValid,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    NonEmpty,
}

impl BuiltinRequiresOp {
    fn evaluate(self, args: &[RequiresArgBinding<'_>]) -> Option<bool> {
        use RequiresConstVal as Value;

        let string = || {
            let [arg] = args else { return None };
            let Value::Str(s) = arg.value else { return None };
            Some(s)
        };
        let compare = || {
            let [left, right] = args else { return None };
            let pair = (left.value, right.value);
            if let (Value::Int(a), Value::Int(b)) = pair {
                Some(a.cmp(&b))
            } else if let (Value::Uint(a), Value::Uint(b)) = pair {
                Some(a.cmp(&b))
            } else if let (Value::Str(a), Value::Str(b)) = pair {
                Some(a.cmp(b))
            } else {
                None
            }
        };
        Some(match self {
            Self::RelPathValid => valid_relative_path(string()?),
            Self::NonEmpty => !string()?.is_empty(),
            Self::Eq => compare()?.is_eq(),
            Self::Ne => compare()?.is_ne(),
            Self::Lt => compare()?.is_lt(),
            Self::Le => compare()?.is_le(),
            Self::Gt => compare()?.is_gt(),
            Self::Ge => compare()?.is_ge(),
        })
    }
}

/// Trusted resolutions for the current world. Expression ids are local to a callee.
#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinRequiresRegistry<'a> {
    entries: &'a [(ItemKey, ExprId, BuiltinRequiresOp)],
}

impl<'a> BuiltinRequiresRegistry<'a> {
    pub const fn new(entries: &'a [(ItemKey, ExprId, BuiltinRequiresOp)]) -> Self {
        Self { entries }
    }

    fn resolve(self, callee: ItemKey, pred: ExprId) -> Option<BuiltinRequiresOp> {
        let mut matches = self.entries.iter().filter(|&&(k, id, _)| (k, id) == (callee, pred));
        let &(_, _, op) = matches.next()?;
        matches.next().is_none().then_some(op)
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinRequiresEvaluator<'a> {
    pub registry: BuiltinRequiresRegistry<'a>,
}

impl<'a> BuiltinRequiresEvaluator<'a> {
    pub const fn new(registry: BuiltinRequiresRegistry<'a>) -> Self {
        Self { registry }
    }
}

/// A caller without resolved metadata has no authority to discharge a predicate.
pub const NO_BUILTINS: BuiltinRequiresEvaluator<'static> =
    BuiltinRequiresEvaluator::new(BuiltinRequiresRegistry::new(&[]));
pub use self::NO_BUILTINS as BuiltinRequiresEvaluator;

impl RequiresConstEvaluator for BuiltinRequiresEvaluator<'_> {
    fn eval_requires_predicate(
        &mut self,
        callee_key: u128,
        pred_expr: u32,
        pred_name: &str,
        call_expr: u32,
        args: &[RequiresArgBinding<'_>],
    ) -> RequiresEvalOutcome {
        use RequiresEvalOutcome::{DischargedTrue, FailedFalse, RuntimeFallback};

        let Some(op) = self.registry.resolve(ItemKey(callee_key), ExprId(pred_expr)) else {
            return RuntimeFallback;
        };
        let Some(holds) = op.evaluate(args) else { return RuntimeFallback };
        if holds {
            DischargedTrue { proof_digest: compute_requires_proof_digest(callee_key, pred_expr, args) }
        } else {
            FailedFalse(RequiresFailureWitness::from_parts(call_expr, pred_expr, pred_name, args))
        }
    }
}

// Portable RelPath rules (blaze-std/src/path.rs). The compiler cannot link the target library.
fn valid_relative_path(path: &str) -> bool {
    path.split('/').all(|part| {
        if part.is_empty() || part.ends_with(['.', ' '])
            || part.chars().any(|c| c.is_control() || matches!(c, '\\' | ':'))
        {
            return false;
        }
        let stem = part.split_once('.').map_or(part, |(stem, _)| stem).trim_end_matches(' ');
        if ["CON", "PRN", "AUX", "NUL", "CONIN$", "CONOUT$"].iter().any(|s| stem.eq_ignore_ascii_case(s)) {
            return false;
        }
        let Some((prefix, digit)) = stem.split_at_checked(3) else { return true };
        !(prefix.eq_ignore_ascii_case("COM") || prefix.eq_ignore_ascii_case("LPT"))
            || !matches!(digit.as_bytes(), [b'1'..=b'9'] | [0xc2, 0xb9 | 0xb2 | 0xb3])
    })
}

#[cfg(test)]
mod tests {
    use super::{
        BuiltinRequiresEvaluator, BuiltinRequiresOp, BuiltinRequiresRegistry, ConstRequiresCheckOutcome,
        ConstRequiresProof, check_call_requires_const, extract_const_arg_value,
    };
    use blaze_air::const_eval_seam::{
        RequiresArgBinding, RequiresConstEvaluator, RequiresConstVal as Value, RequiresEvalOutcome,
        RequiresFailureWitness, compute_requires_proof_digest,
    };
    use crate::body::{Expr, IntSuffix, Lit, UnOp};
    use crate::fixture::Bb;
    use crate::ids::{ExprId, ItemKey, List, ScopeId, UintTy};

    #[test]
    fn relpath_constructor_proves_or_reports_the_concrete_argument() {
        let mut b = Bb::new();
        let p = b.param("arg");
        let runtime = b.local(p);
        let literal = b.e(Expr::Lit(Lit::Str));
        let new = b.path(&["RelPath", "new"]);
        let call = b.call(new, &[literal]);
        let body = b.view(ItemKey(1), call);
        let callee = ItemKey(2);
        let pred = ExprId(7);
        let name = "RelPath::is_valid";
        let entries = [(callee, pred, BuiltinRequiresOp::RelPathValid)];
        let registry = BuiltinRequiresRegistry::new(&entries);
        let check = |arg, text: &'static str| {
            check_call_requires_const(
                &body, callee, call, pred, name, &[0], &["path"], &[arg],
                &|_| Some(Value::Str(text)), &mut BuiltinRequiresEvaluator::new(registry),
            )
        };
        let binding = |s: &'static str| RequiresArgBinding { param_name: "path", value: Value::Str(s) };
        let proof = ConstRequiresProof {
            callee, call_expr: call, pred_expr: pred,
            proof_digest: compute_requires_proof_digest(callee.0, pred.0, &[binding("a/b")]),
        };
        let good = check(literal, "a/b");
        assert_eq!(good, ConstRequiresCheckOutcome::Discharged(proof));
        assert_eq!(good, check(literal, "a/b"));
        let witness = RequiresFailureWitness::from_parts(call.0, pred.0, name, &[binding("../bad")]);
        let bad = check(literal, "../bad");
        assert_eq!(bad, ConstRequiresCheckOutcome::Violated(witness));
        assert_eq!(witness.predicate_str(), name);
        assert_eq!(witness.args_str(), r#"path = "../bad""#);
        let unknown = check(runtime, "a/b");
        assert_eq!(unknown, ConstRequiresCheckOutcome::RuntimeFallback);
    }

    #[test]
    fn extract_values_with_only_the_payloads_missing_from_the_view_supplied() {
        let mut b = Bb::new();
        let yes = b.e(Expr::Lit(Lit::Bool(true)));
        let unit = b.tuple(&[]);
        let byte_string = b.e(Expr::Lit(Lit::ByteStr(2)));
        let ch = b.e(Expr::Lit(Lit::Char));
        let unsigned = b.int_valued(Some(IntSuffix::Uint(UintTy::U128)), u128::MAX);
        let signed = b.int_valued(None, i128::MIN.unsigned_abs());
        let inner = b.e(Expr::Paren(signed));
        let neg = b.e(Expr::Unary { op: UnOp::Neg, operand: inner });
        let path = b.path(&["K"]);
        let block = b.e(Expr::ConstBlock { stmts: List::EMPTY, tail: Some(path), scope: ScopeId(0) });
        let call = b.call(path, &[]);
        let body = b.view(ItemKey(3), call);
        let lookup = |id| {
            if id == ch {
                Some(Value::Char('é'))
            } else if id == byte_string {
                Some(Value::Bytes(b"ab"))
            } else {
                Some(Value::Int(4))
            }
        };
        let get = |id| extract_const_arg_value(&body, id, &lookup);
        assert_eq!(get(yes), Some(Value::Bool(true)));
        assert_eq!(get(unit), Some(Value::Unit));
        assert_eq!(get(ch), Some(Value::Char('é')));
        assert_eq!(get(byte_string), Some(Value::Bytes(b"ab")));
        assert_eq!(get(unsigned), Some(Value::Uint(u128::MAX)));
        assert_eq!(get(neg), Some(Value::Int(i128::MIN)));
        assert_eq!(get(path), Some(Value::Int(4)));
        assert_eq!(get(block), Some(Value::Int(4)));
        assert_eq!(get(call), None);
    }

    #[test]
    fn builtin_spelling_does_not_authorize_an_unregistered_predicate() {
        let entries = [(ItemKey(2), ExprId(7), BuiltinRequiresOp::RelPathValid)];
        let mut evaluator = BuiltinRequiresEvaluator::new(BuiltinRequiresRegistry::new(&entries));
        let path = [RequiresArgBinding { param_name: "path", value: Value::Str("a/b") }];
        for (callee, pred) in [(3, 7), (2, 8)] {
            assert_eq!(
                evaluator.eval_requires_predicate(callee, pred, "RelPath::is_valid", 1, &path),
                RequiresEvalOutcome::RuntimeFallback,
            );
        }
    }

    #[test]
    fn requires_b_lt_a_binds_operands_in_predicate_order() {
        let mut body = Bb::new();
        let ten = body.int_valued(None, 10);
        let three = body.int_valued(None, 3);
        let callee = ItemKey(12);
        let pred = ExprId(8);
        let f = body.path(&["f"]);
        let call = body.call(f, &[ten, three]);
        let view = body.view(ItemKey(11), call);
        let entries = [(callee, pred, BuiltinRequiresOp::Lt)];
        let registry = BuiltinRequiresRegistry::new(&entries);
        let check = |a, b| {
            check_call_requires_const(
                &view, callee, call, pred, "b < a", &[1, 0], &["a", "b"], &[a, b],
                &|_| None, &mut BuiltinRequiresEvaluator::new(registry),
            )
        };
        let bindings = |b, a| [
            RequiresArgBinding { param_name: "b", value: Value::Int(b) },
            RequiresArgBinding { param_name: "a", value: Value::Int(a) },
        ];
        let proof = ConstRequiresProof {
            callee, call_expr: call, pred_expr: pred,
            proof_digest: compute_requires_proof_digest(callee.0, pred.0, &bindings(3, 10)),
        };
        assert_eq!(check(ten, three), ConstRequiresCheckOutcome::Discharged(proof));
        let witness = RequiresFailureWitness::from_parts(call.0, pred.0, "b < a", &bindings(10, 3));
        assert_eq!(check(three, ten), ConstRequiresCheckOutcome::Violated(witness));
    }

    #[test]
    fn compare_only_referenced_arguments_and_reject_invalid_metadata() {
        let mut b = Bb::new();
        let p = b.param("unknown");
        let unknown = b.local(p);
        let a = b.int_valued(None, 1);
        let b_arg = b.int_valued(None, 2);
        let s = b.e(Expr::Lit(Lit::Str));
        let t = b.e(Expr::Lit(Lit::Str));
        let body = b.view(ItemKey(11), a);
        let entries = [(ItemKey(12), ExprId(8), BuiltinRequiresOp::Lt)];
        let registry = BuiltinRequiresRegistry::new(&entries);
        let check = |args: &[ExprId], refs: &[usize]| {
            check_call_requires_const(
                &body, ItemKey(12), ExprId(5), ExprId(8), "<", refs, &["x", "ignored", "y"], args,
                &|id| Some(Value::Str(if id == s { "a" } else { "b" })),
                &mut BuiltinRequiresEvaluator::new(registry),
            )
        };
        for args in [[a, unknown, b_arg], [s, unknown, t]] {
            assert!(matches!(check(&args, &[0, 2]), ConstRequiresCheckOutcome::Discharged(_)));
            assert!(matches!(check(&args, &[2, 0]), ConstRequiresCheckOutcome::Violated(_)));
            for refs in [[0, 1], [0, 3], [2, 2]] {
                assert_eq!(check(&args, &refs), ConstRequiresCheckOutcome::RuntimeFallback);
            }
            assert_eq!(check(&args, &[2, 0, 2]), ConstRequiresCheckOutcome::RuntimeFallback);
        }
    }
}
