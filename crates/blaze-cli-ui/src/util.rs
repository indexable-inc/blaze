/// Both halves and the power-of-two scale are exact in binary64. Only the final
/// sum rounds, to the nearest representable value with ties to even.
#[blaze::pure]
pub fn metric(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let low = u32::from_le_bytes([a, b, c, d]);
    let high = u32::from_le_bytes([e, f, g, h]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// Maximal nonempty runs whose adjacent pairs satisfy `same`.
pub fn adjacent_runs<'a, T>(
    mut rest: &'a [T],
    mut same: impl FnMut(&T, &T) -> bool + 'a,
) -> impl Iterator<Item = &'a [T]> + 'a {
    core::iter::from_fn(move || {
        rest.first()?;
        let end = rest.windows(2).position(|pair| {
            let [a, b] = pair else { return false };
            !same(a, b)
        }).map_or(rest.len(), |i| i + 1);
        let run = rest.get(..end)?;
        rest = rest.get(end..)?;
        Some(run)
    })
}
