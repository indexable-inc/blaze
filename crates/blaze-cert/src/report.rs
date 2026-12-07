use blaze_own::{AString, Alloc, format_into};

use crate::bv_lrat::BvCounterexample;

pub(crate) fn format_counterexample<'a>(
    counterexample: &BvCounterexample<'_>,
    alloc: Alloc<'a>,
) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    for (name, width, value) in counterexample.bv_values.as_slice() {
        if !out.is_empty() {
            out.push_str(", ");
        }
        format_into!(&mut out, "{}:u{}={}", name.as_str(), width, value);
    }
    for (name, value) in counterexample.bool_values.as_slice() {
        if !out.is_empty() {
            out.push_str(", ");
        }
        format_into!(&mut out, "{}:bool={}", name.as_str(), value);
    }
    if out.is_empty() {
        out.push_str("<empty counterexample>");
    }
    out
}
