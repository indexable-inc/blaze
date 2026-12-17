//! Counter conversions shared by the timing reports.

use blaze_own::Int;

/// Each half and the power-of-two scaling are exact. Only the sum rounds.
pub(crate) fn count_f64(n: u64) -> f64 {
    let high = (n >> 32).truncate_to::<u32>();
    f64::from(high) * 4_294_967_296.0 + f64::from(n.truncate_to::<u32>())
}

pub(crate) fn len_f64(n: usize) -> f64 {
    count_f64(n.widen_to())
}
