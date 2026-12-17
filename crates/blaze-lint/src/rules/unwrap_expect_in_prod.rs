//! Fallible extraction methods that panic on one variant.

use super::{Kind, Module, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UnwrapExpectInProd,
    template: Template::UnwrapExpectInProd,
    name: "unwrap-expect-in-prod",
    lint: "unwrap_expect_in_prod",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "unwrap-expect-in-prod",
        message: "This method can panic in production. Propagate the error with `?` or handle both variants explicitly.",
    }],
};

/// The caller has already established the single dot before the method.
pub(super) fn is_call(view: &View<'_, '_>, i: usize) -> bool {
    view.punct(i + 1, b'(')
        && matches!(view.path_ident(i), Some("unwrap" | "expect" | "unwrap_err" | "expect_err"))
}
